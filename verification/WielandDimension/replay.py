#!/usr/bin/env python3
"""Relocatable single-thread replay for the HTT Warning 7.2.2.31 cohomological-dimension supplement.

Targets personal fork head f5f3c8b7d8ef43ff40c6778298b02bf0d1a59cca without duplicating any
existing fork or orbit-site sources. Anchored directly on public Book main
`216d3e0c7a702096b411429ecd0a5c5a79e688af` (with its exact locked `lake-manifest.json` pins:
`lean-formalizations@47b7eaff35cff1cfbdd199064181d5cf44f5fbb3`,
`mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean `v4.36.0`), plus ONE public open-PR
provider file fetched from Git:
  - Open Book PR #2433 (`b2468841e5dc2a4f19bf18495f6ffe1e8c4e2614`):
    `HigherToposTheory/Chapter7/ToposClassicalCohomologyComparison.lean`.

Upstream Clause 1 (`WielandOriginalSpaceSheafEquivalence.isLocalic_wielandInfinitySheaves` and
`internalOrbitSheavesEquivContinuousZpSet`) is consumed directly from Book main `216d3e0c7`.

Supports two clean verification modes:
1. Native Book `main@216d3e0c7` mode (default): overlays tracked modules directly from a built
   Book `main@216d3e0c7` checkout and compiles only `ToposClassicalCohomologyComparison.lean` and
   `WielandCohomologicalDimension.lean`.
2. `--pr2445-cache` compatibility mode: overlays tracked modules from a built Book PR `#2445`
   (`1f55f727094b2c10a0e7e1d434c695c6996ac0a0`) checkout, compiles the exact 16 unmodified Book
   `main@216d3e0c7` modules needed for `WielandOriginalSpaceSheafEquivalence` and
   `CohomologicalDimensionComparison` from `--book-git`, and then compiles
   `ToposClassicalCohomologyComparison.lean` and `WielandCohomologicalDimension.lean`.

Runs with one Lean thread and warnings fatal (`-j1 -DwarningAsError=true`, `LEAN_NUM_THREADS=1`),
and audits all 17 exported declarations for standard axioms only. Makes zero modifications to any
input checkout or prebuilt cache.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"Classical.choice", "propext", "Quot.sound"}

PR2445_COMMIT = "1f55f727094b2c10a0e7e1d434c695c6996ac0a0"
PR2445_TREE = "610005c811e7a79a805b7b9a08960e03a2033c63"
SHARED_1177_REV = "7f93e240f06e3ad2e648cc2f813b50bb5a2bf00c"

# Exact 16 unmodified Book main@216d3e0c7 modules (in topological order) required when
# replaying over a prebuilt Book PR #2445 (1f55f727) cache.
MAIN_BACKPORT_MODULES = [
    "HigherToposTheory.Chapter4.UndercategoryVertexChange",
    "HigherToposTheory.Chapter4.RelativeColimits",
    "HigherToposTheory.Chapter4.PushoutPasting",
    "HigherToposTheory.Chapter4.WeaklyContractibleColimits",
    "HigherToposTheory.Chapter4.LeftKanExtensionAtObject",
    "HigherToposTheory.Chapter6.ConnectivityUniverseLift",
    "HigherToposTheory.Chapter6.SheafPlusCounitMate",
    "HigherToposTheory.Chapter7.WielandOrbitCharts",
    "HigherToposTheory.Chapter7.WielandSieveFactorizationLimits",
    "HigherToposTheory.Chapter7.WielandSieveRightKanIndex",
    "HigherToposTheory.Chapter7.WielandFiniteSheafRightExtensionUnit",
    "HigherToposTheory.Chapter7.WielandNativeRightKanSheafDescent",
    "HigherToposTheory.Chapter7.WielandOrbitRestrictionSheaves",
    "HigherToposTheory.Chapter7.WielandRightExtensionCounit",
    "HigherToposTheory.Chapter7.WielandOriginalSpaceSheafEquivalence",
    "HigherToposTheory.Chapter7.CohomologicalDimensionComparison",
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_out(repo: Path, *args: str) -> bytes:
    res = subprocess.run(
        ["git", "-C", str(repo), *args],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if res.returncode != 0:
        raise SystemExit(
            f"git -C {repo} {' '.join(args)} failed ({res.returncode}):\n"
            f"{res.stderr.decode(errors='replace')}"
        )
    return res.stdout


def tracked_modules(repo: Path, rev: str, namespace: str) -> set[tuple[str, ...]]:
    raw = git_out(repo, "ls-tree", "-r", "--name-only", rev, namespace).decode()
    mods: set[tuple[str, ...]] = set()
    for line in raw.splitlines():
        if line.endswith(".lean"):
            mods.add(tuple(Path(line).with_suffix("").parts))
    return mods


def fill_filtered_overlay(
    src_lib: Path,
    dst_lib: Path,
    allowed_mods: set[tuple[str, ...]],
    rebuilt_mods: set[tuple[str, ...]],
    prefix: tuple[str, ...],
) -> int:
    count = 0
    if not src_lib.is_dir():
        raise SystemExit(f"Missing prebuilt library directory: {src_lib}")
    for entry in sorted(src_lib.iterdir()):
        if entry.is_dir():
            sub_prefix = prefix + (entry.name,)
            if any(m[: len(sub_prefix)] == sub_prefix for m in allowed_mods):
                count += fill_filtered_overlay(
                    entry, dst_lib / entry.name, allowed_mods, rebuilt_mods, sub_prefix
                )
        elif entry.is_file():
            stem = entry.name.split(".", 1)[0]
            mod = prefix + (stem,)
            if mod in allowed_mods and mod not in rebuilt_mods:
                dst_lib.mkdir(parents=True, exist_ok=True)
                target = dst_lib / entry.name
                if not target.exists():
                    target.symlink_to(entry.resolve())
                count += 1
    return count


def verify_pins(
    manifest: dict,
    book_git: Path,
    book_build_dir: Path,
    packages_dir: Path,
    allow_parent_main: bool,
    pr2445_cache: bool,
) -> tuple[str, str]:
    anchor = manifest["book_anchor"]
    expected_main = anchor["commit"]
    expected_tree = anchor["tree"]

    actual_tree = git_out(book_git, "rev-parse", f"{expected_main}^{{tree}}").decode().strip()
    if actual_tree != expected_tree:
        raise SystemExit(
            f"Book anchor tree mismatch at {expected_main}: expected {expected_tree}, got {actual_tree}"
        )

    if pr2445_cache:
        build_tree = git_out(book_build_dir, "rev-parse", "HEAD^{tree}").decode().strip()
        if build_tree != PR2445_TREE:
            raise SystemExit(
                f"--pr2445-cache expects tree {PR2445_TREE}, got {build_tree} in {book_build_dir}"
            )
        shared_dir = packages_dir / "lean-formalizations"
        actual_shared = git_out(shared_dir, "rev-parse", "HEAD").decode().strip()
        if actual_shared != SHARED_1177_REV:
            raise SystemExit(
                f"Expected lean-formalizations@{SHARED_1177_REV} in {shared_dir}, got {actual_shared}"
            )
        mathlib_dir = packages_dir / "mathlib"
        actual_mathlib = git_out(mathlib_dir, "rev-parse", "HEAD").decode().strip()
        expected_mathlib = anchor["pinned_packages"]["mathlib"]["rev"]
        if actual_mathlib != expected_mathlib:
            raise SystemExit(f"Expected mathlib@{expected_mathlib}, got {actual_mathlib}")
        print(
            f"PIN pr2445-cache tree={build_tree} (main={expected_main} backported for 16 tracked modules; "
            f"lean-formalizations={actual_shared}, mathlib={actual_mathlib})",
            flush=True,
        )
        return PR2445_COMMIT, SHARED_1177_REV

    build_head = git_out(book_build_dir, "rev-parse", "HEAD").decode().strip()
    if build_head == expected_main:
        print(f"PIN book_build_dir={build_head} (exact Book main)", flush=True)
    elif allow_parent_main:
        parent = git_out(book_build_dir, "rev-parse", "HEAD^").decode().strip()
        if parent != expected_main:
            raise SystemExit(
                f"book_build_dir HEAD={build_head} and HEAD^={parent} != expected main {expected_main}"
            )
        print(
            f"PIN book_build_dir={build_head} (parent={parent} == Book main; filtered strictly to main tracked modules)",
            flush=True,
        )
    else:
        raise SystemExit(
            f"book_build_dir HEAD={build_head} != expected Book main {expected_main} "
            f"(pass --allow-parent-main or --pr2445-cache)"
        )

    raw_lock = git_out(book_git, "show", f"{expected_main}:lake-manifest.json")
    lock = json.loads(raw_lock)
    expected_pkgs = anchor["pinned_packages"]
    for item in lock["packages"]:
        name = item["name"].strip("«»")
        rev = item["rev"]
        if name in expected_pkgs and expected_pkgs[name]["rev"] != rev:
            raise SystemExit(
                f"Manifest pin mismatch for {name}: manifest={expected_pkgs[name]['rev']} vs lock={rev}"
            )
        pkg_dir = packages_dir / name
        if not pkg_dir.is_dir():
            raise SystemExit(f"Missing locked package checkout: {pkg_dir}")
        actual_rev = git_out(pkg_dir, "rev-parse", "HEAD").decode().strip()
        if actual_rev != rev:
            raise SystemExit(
                f"Package {name} rev mismatch in {pkg_dir}: expected {rev}, got {actual_rev}"
            )
    shared_rev = expected_pkgs["lean-formalizations"]["rev"]
    print(
        f"PIN lake-manifest packages verified ({len(lock['packages'])} packages, "
        f"lean-formalizations={shared_rev}, mathlib={expected_pkgs['mathlib']['rev']})",
        flush=True,
    )
    return expected_main, shared_rev


def run_replay(args: argparse.Namespace) -> None:
    manifest_path = HERE / "manifest.json"
    manifest = json.loads(manifest_path.read_text())

    book_build_dir = args.book_dir.resolve()
    book_git = (args.book_git or book_build_dir).resolve()
    book_build_lib = (args.book_build_lib or (book_build_dir / ".lake/build/lib/lean")).resolve()
    packages_dir = (args.packages_dir or (book_build_dir / ".lake/packages")).resolve()
    lean_bin = str(args.lean.resolve()) if args.lean else shutil.which("lean")
    if not lean_bin:
        raise SystemExit("Lean binary not found; run under `lake env` or pass --lean")

    overlay_book_rev, overlay_shared_rev = verify_pins(
        manifest, book_git, book_build_dir, packages_dir, args.allow_parent_main, args.pr2445_cache
    )

    ver_res = subprocess.run([lean_bin, "--version"], stdout=subprocess.PIPE, text=True, check=True)
    print(f"LEAN {ver_res.stdout.strip()}", flush=True)

    anchor = manifest["book_anchor"]
    expected_main = anchor["commit"]
    modules_to_build: list[tuple[str, str, bytes, str]] = []
    rebuilt_mods: set[tuple[str, ...]] = set()

    if args.pr2445_cache:
        for mod in MAIN_BACKPORT_MODULES:
            rel_path = mod.replace(".", "/") + ".lean"
            data = git_out(book_git, "show", f"{expected_main}:{rel_path}")
            rebuilt_mods.add(tuple(mod.split(".")))
            modules_to_build.append((mod, rel_path, data, f"main:{expected_main[:12]}:{rel_path}"))

    for entry in manifest["modules"]:
        mod = entry["module"]
        kind = entry["source_kind"]
        expected_sha = entry["sha256"]
        if kind == "public_book_pr_git":
            rel_path = entry["git_path"]
            data = git_out(book_git, "show", f"{entry['commit']}:{rel_path}")
            src_label = f"git:{entry['commit'][:12]}:{rel_path}"
        elif kind == "included_source":
            rel_path = entry["local_path"]
            p = HERE / rel_path
            if not p.is_file():
                raise SystemExit(f"Missing included source: {p}")
            data = p.read_bytes()
            src_label = f"included:{rel_path}"
        else:
            raise SystemExit(f"Unsupported source_kind {kind} for {mod}")

        actual_sha = sha256_bytes(data)
        if actual_sha != expected_sha:
            raise SystemExit(
                f"SHA-256 mismatch for {mod} ({src_label}): expected {expected_sha}, got {actual_sha}"
            )
        rebuilt_mods.add(tuple(mod.split(".")))
        modules_to_build.append((mod, rel_path, data, src_label))
        print(f"VERIFIED {mod} [{src_label}] bytes={len(data)} sha256={actual_sha}", flush=True)

    def execute_in_overlay(overlay_root: Path) -> None:
        t_all = time.monotonic()
        src_root = overlay_root / "src"
        lib_root = overlay_root / "lib"
        src_root.mkdir(parents=True, exist_ok=True)
        lib_root.mkdir(parents=True, exist_ok=True)

        htt_tracked = tracked_modules(book_git, overlay_book_rev, "HigherToposTheory")
        lf_tracked = tracked_modules(
            packages_dir / "lean-formalizations", overlay_shared_rev, "LeanFormalizations"
        )
        n_htt = fill_filtered_overlay(
            book_build_lib / "HigherToposTheory",
            lib_root / "HigherToposTheory",
            htt_tracked,
            rebuilt_mods,
            ("HigherToposTheory",),
        )
        n_lf = fill_filtered_overlay(
            packages_dir / "lean-formalizations/.lake/build/lib/lean/LeanFormalizations",
            lib_root / "LeanFormalizations",
            lf_tracked,
            rebuilt_mods,
            ("LeanFormalizations",),
        )
        print(
            f"OVERLAY filtered tracked artifacts: HigherToposTheory={n_htt} files "
            f"(tracked={len(htt_tracked)}), LeanFormalizations={n_lf} files (tracked={len(lf_tracked)})",
            flush=True,
        )

        pkg_libs = [
            p / ".lake/build/lib/lean"
            for p in sorted(packages_dir.iterdir())
            if p.name != "lean-formalizations" and (p / ".lake/build/lib/lean").is_dir()
        ]
        lean_path = os.pathsep.join(map(str, [lib_root, *pkg_libs]))
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=lean_path)
        flags = [lean_bin, "-j1", f"-M{args.mem_mb}", "-DwarningAsError=true"]

        for mod, rel_path, data, src_label in modules_to_build:
            sf = src_root / rel_path
            sf.parent.mkdir(parents=True, exist_ok=True)
            sf.write_bytes(data)
            of = lib_root / Path(rel_path).with_suffix(".olean")
            of.parent.mkdir(parents=True, exist_ok=True)

            t0 = time.monotonic()
            res = subprocess.run(
                [*flags, "-R", str(src_root), "-o", str(of), str(sf)],
                env=env,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            dt = time.monotonic() - t0
            if res.stdout:
                print(res.stdout.rstrip(), flush=True)
            if res.returncode != 0:
                raise SystemExit(f"FAILED ({res.returncode}): {mod}")
            print(
                f"PASS {mod} [{src_label}] sha256={sha256_bytes(data)} ({dt:.1f}s)",
                flush=True,
            )

        audited = manifest["audited_declarations"]
        audit_src = "import WielandCohomologicalDimension\n" + "".join(
            f"#print axioms {name}\n" for name in audited
        )
        audit_res = subprocess.run(
            [*flags, "--stdin"],
            input=audit_src,
            text=True,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if audit_res.stdout:
            print(audit_res.stdout.rstrip(), flush=True)
        if audit_res.returncode != 0:
            raise SystemExit(f"FAILED axiom audit ({audit_res.returncode})")

        verdicts = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit_res.stdout)
        verdicts_none = re.findall(r"'([^']+)' does not depend on any axioms", audit_res.stdout)
        found = {name for name, _ in verdicts} | set(verdicts_none)
        if found != set(audited):
            raise SystemExit(f"Axiom audit declaration mismatch: {set(audited) ^ found}")
        for name, ax in verdicts:
            used = {s.strip() for s in ax.split(",") if s.strip()}
            if not used <= ALLOWED_AXIOMS:
                raise SystemExit(f"Non-standard axiom in {name}: {used - ALLOWED_AXIOMS}")
        dt_all = time.monotonic() - t_all
        print(
            f"PASS WielandCohomologicalDimension axiom audit ({len(audited)} declarations, "
            f"standard axioms only; total {dt_all:.1f}s)",
            flush=True,
        )

    if args.overlay_dir is not None:
        overlay = args.overlay_dir.resolve()
        if overlay.exists():
            if args.clean:
                shutil.rmtree(overlay)
            elif any(overlay.iterdir()):
                raise SystemExit(
                    f"Overlay directory {overlay} is not empty; pass an empty directory or --clean"
                )
        overlay.mkdir(parents=True, exist_ok=True)
        execute_in_overlay(overlay)
    else:
        with TemporaryDirectory(prefix="wieland-dimension-replay-") as tmp:
            execute_in_overlay(Path(tmp))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--book-dir",
        type=Path,
        default=Path.cwd(),
        help="Built Book checkout at public main 216d3e0c7 (or #2445 with --pr2445-cache)",
    )
    parser.add_argument(
        "--book-git",
        type=Path,
        help="Git repo containing main 216d3e0c7 and PR #2433 b2468841 (default: --book-dir)",
    )
    parser.add_argument(
        "--book-build-lib",
        type=Path,
        help="Read-only prebuilt Book lib/lean directory (default: <book-dir>/.lake/build/lib/lean)",
    )
    parser.add_argument(
        "--packages-dir",
        type=Path,
        help="Read-only Lake packages directory (default: <book-dir>/.lake/packages)",
    )
    parser.add_argument(
        "--allow-parent-main",
        action="store_true",
        help="Allow --book-dir HEAD^ to equal Book main (overlay filters strictly to main tracked modules)",
    )
    parser.add_argument(
        "--pr2445-cache",
        action="store_true",
        help="Replay over a built Book PR #2445 (1f55f727) cache by compiling the 16 unmodified main@216d3e0c7 modules first",
    )
    parser.add_argument(
        "--overlay-dir",
        type=Path,
        help="Empty directory for the replay overlay (default: fresh temporary directory)",
    )
    parser.add_argument(
        "--clean",
        action="store_true",
        help="Remove an existing --overlay-dir before staging",
    )
    parser.add_argument(
        "--lean",
        type=Path,
        help="Path to Lean 4.36.0 executable (default: lean on PATH)",
    )
    parser.add_argument(
        "--mem-mb",
        type=int,
        default=6900,
        help="Lean memory limit in MB (default: 6900)",
    )
    run_replay(parser.parse_args())


if __name__ == "__main__":
    main()
