#!/usr/bin/env python3
"""Relocatable single-thread replay for the HTT Warning 7.2.2.31 all-degree torsion supplement.

Anchored on public Book PR #2445 (1f55f727094b2c10a0e7e1d434c695c6996ac0a0) and its locked
Shared PR #1177 (7f93e240f06e3ad2e648cc2f813b50bb5a2bf00c) and Mathlib
(fc4f59e577feb1a4956671bc04ac18aaaf8cd842) dependencies.

Compiles all 44 modules listed in manifest.json from verified source bytes into a fresh empty
overlay directory with Lean 4.36.0 (`-j1 -DwarningAsError=true`, `LEAN_NUM_THREADS=1`),
filtering prebuilt dependency overlays strictly to Git-tracked modules of the pinned anchor
(excluding all rebuilt modules and any untracked local artifacts), and runs a standard-axiom
audit on all 16 exported declarations of TorsionBatchAssembly.

Makes zero modifications to any input checkout or prebuilt cache.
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
MANIFEST_PATH = HERE / "manifest.json"


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *args])


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def tracked_modules(repo: Path, rev: str, namespace: str) -> set[tuple[str, ...]]:
    """Return every Lean module path tracked under `<namespace>/` at `<rev>`."""
    out = git(repo, "ls-tree", "-r", "--name-only", rev, "--", namespace).decode()
    mods: set[tuple[str, ...]] = set()
    for line in out.splitlines():
        if line.endswith(".lean"):
            mods.add(tuple(line[:-5].split("/")))
    return mods


def fill_filtered_overlay(
    source_root: Path,
    dest_root: Path,
    allowed_modules: set[tuple[str, ...]],
    rebuilt_modules: set[tuple[str, ...]],
    prefix: tuple[str, ...],
) -> None:
    """Symlink only tracked, non-rebuilt prebuilt modules into the private overlay lib tree."""
    dest_root.mkdir(parents=True, exist_ok=True)
    if not source_root.is_dir():
        raise SystemExit(f"Missing prebuilt namespace directory: {source_root}")
    for child in sorted(source_root.iterdir()):
        if child.is_dir():
            sub_prefix = (*prefix, child.name)
            has_allowed_desc = any(
                m[: len(sub_prefix)] == sub_prefix and m not in rebuilt_modules
                for m in allowed_modules
            )
            if has_allowed_desc:
                fill_filtered_overlay(
                    child,
                    dest_root / child.name,
                    allowed_modules,
                    rebuilt_modules,
                    sub_prefix,
                )
        else:
            stem = child.name.split(".", 1)[0]
            mod = (*prefix, stem)
            if mod in allowed_modules and mod not in rebuilt_modules:
                target = dest_root / child.name
                if not target.exists() and not target.is_symlink():
                    target.symlink_to(child)


def resolve_fork_file(
    rel_in_coeff: str,
    expected_sha: str,
    coeff_dir: Path | None,
    fork_git: Path,
    fork_commit: str,
) -> tuple[bytes, str]:
    """Read a file already shipped in fork commit a6497dbe under verification/WielandCoefficient/."""
    if coeff_dir is not None and (coeff_dir / rel_in_coeff).is_file():
        path = coeff_dir / rel_in_coeff
        data = path.read_bytes()
        got = sha256_bytes(data)
        if got != expected_sha:
            raise SystemExit(
                f"SHA-256 mismatch for {path}: expected {expected_sha}, got {got}"
            )
        return data, f"sibling:{rel_in_coeff}"
    git_path = f"verification/WielandCoefficient/{rel_in_coeff}"
    data = git(fork_git, "show", f"{fork_commit}:{git_path}")
    got = sha256_bytes(data)
    if got != expected_sha:
        raise SystemExit(
            f"SHA-256 mismatch for {fork_commit}:{git_path}: expected {expected_sha}, got {got}"
        )
    return data, f"git:{fork_commit[:8]}:{git_path}"


def run_replay(args: argparse.Namespace) -> None:
    manifest = json.loads(MANIFEST_PATH.read_text())
    anchor = manifest["book_anchor"]
    fork = manifest["target_fork"]

    book_dir = args.book_dir.resolve()
    book_build_lib = (args.book_build_lib or (book_dir / ".lake/build/lib/lean")).resolve()
    packages_dir = (args.packages_dir or (book_dir / ".lake/packages")).resolve()
    shared_pin_repo = (packages_dir / "lean-formalizations").resolve()
    shared_git = (args.shared_git or shared_pin_repo).resolve()
    fork_git = (args.fork_git or book_dir).resolve()

    default_coeff = HERE.parent / "WielandCoefficient"
    coeff_dir: Path | None = None
    if args.coefficient_dir is not None:
        coeff_dir = args.coefficient_dir.resolve()
    elif default_coeff.is_dir():
        coeff_dir = default_coeff.resolve()

    # 1. Verify exact Book anchor commit and tree
    actual_book_head = git(book_dir, "rev-parse", "HEAD").decode().strip()
    if actual_book_head != anchor["commit"]:
        raise SystemExit(
            f"Unexpected Book HEAD at {book_dir}: expected {anchor['commit']}, got {actual_book_head}"
        )
    actual_book_tree = git(book_dir, "rev-parse", "HEAD^{tree}").decode().strip()
    if actual_book_tree != anchor["tree"]:
        raise SystemExit(
            f"Unexpected Book tree at {book_dir}: expected {anchor['tree']}, got {actual_book_tree}"
        )
    print(f"PIN book {actual_book_head} tree={actual_book_tree}", flush=True)

    # 2. Verify all locked lake-manifest.json packages
    for pkg_name, pkg_info in anchor["pinned_packages"].items():
        pkg_path = packages_dir / pkg_name
        if not pkg_path.is_dir():
            raise SystemExit(f"Missing locked Lake package {pkg_name} at {pkg_path}")
        actual_rev = git(pkg_path, "rev-parse", "HEAD").decode().strip()
        if actual_rev != pkg_info["rev"]:
            raise SystemExit(
                f"Unexpected {pkg_name} HEAD: expected {pkg_info['rev']}, got {actual_rev}"
            )
        print(f"PIN pkg {pkg_name} {actual_rev}", flush=True)

    # 3. Verify Lean 4.36.0 toolchain
    lean_bin = str(args.lean.resolve()) if args.lean else shutil.which("lean")
    if not lean_bin:
        raise SystemExit("Lean binary not found; run under `lake env` or pass --lean")
    lean_ver = subprocess.check_output([lean_bin, "--version"], text=True).strip()
    if "version 4.36.0" not in lean_ver:
        raise SystemExit(f"Expected Lean 4.36.0 toolchain, got: {lean_ver}")
    print(f"LEAN {lean_ver}", flush=True)

    # 4. Cross-check already-shipped public-providers.json from fork a6497dbe
    pp_meta = fork["shipped_siblings"]["public_providers_json"]
    pp_bytes, pp_src = resolve_fork_file(
        "public-providers.json", pp_meta["sha256"], coeff_dir, fork_git, fork["commit"]
    )
    pp_by_mod = {item["module"]: item for item in json.loads(pp_bytes)}
    print(f"VERIFIED public-providers.json ({len(pp_by_mod)} entries, {pp_src})", flush=True)

    # 5. Resolve and hash-verify every module source before compilation
    resolved: list[tuple[str, bytes, str]] = []
    for entry in manifest["modules"]:
        mod = entry["module"]
        kind = entry["source_kind"]
        expected_sha = entry["sha256"]

        if kind == "book_anchor_git":
            data = git(book_dir, "show", f"{entry['commit']}:{entry['git_path']}")
            tag = f"book-2445-{entry['commit'][:8]}"
        elif kind == "shared_pin_git":
            data = git(shared_pin_repo, "show", f"{entry['commit']}:{entry['git_path']}")
            tag = f"shared-1177-{entry['commit'][:8]}"
        elif kind == "public_shared_git":
            data = git(shared_git, "show", f"{entry['commit']}:{entry['git_path']}")
            tag = f"shared-4749-{entry['commit'][:8]}"
        elif kind == "public_book_git":
            data = git(book_dir, "show", f"{entry['commit']}:{entry['git_path']}")
            tag = f"book-{entry['commit'][:8]}"
        elif kind == "public_provider_json":
            pp_item = pp_by_mod.get(mod)
            if pp_item is None:
                raise SystemExit(f"Module {mod} missing from public-providers.json")
            if pp_item["commit"] != entry["commit"] or pp_item["blob"] != entry["blob"]:
                raise SystemExit(f"Provider mismatch for {mod} against public-providers.json")
            blob = git(book_dir, "rev-parse", f"{entry['commit']}:{entry['git_path']}").decode().strip()
            if blob != entry["blob"]:
                raise SystemExit(
                    f"Git blob mismatch for {mod}: expected {entry['blob']}, got {blob}"
                )
            data = git(book_dir, "show", f"{entry['commit']}:{entry['git_path']}")
            tag = f"book-pr{pp_item['pr']}-{entry['commit'][:8]}"
        elif kind == "fork_shipped":
            data, src_label = resolve_fork_file(
                "Integration.lean", expected_sha, coeff_dir, fork_git, fork["commit"]
            )
            tag = f"fork-a6497dbe ({src_label})"
        elif kind == "included_source":
            local_file = HERE / entry["local_path"]
            if not local_file.is_file():
                raise SystemExit(f"Missing included Lean source: {local_file}")
            data = local_file.read_bytes()
            if len(data) != entry["bytes"]:
                raise SystemExit(
                    f"Byte-length mismatch for {local_file}: expected {entry['bytes']}, got {len(data)}"
                )
            tag = f"included:{entry['local_path']}"
        else:
            raise SystemExit(f"Unknown source_kind {kind!r} for {mod}")

        got_sha = sha256_bytes(data)
        if got_sha != expected_sha:
            raise SystemExit(
                f"SHA-256 mismatch for {mod} ({kind}): expected {expected_sha}, got {got_sha}"
            )
        resolved.append((mod, data, tag))

    print(f"VERIFIED all {len(resolved)} module sources (exact SHA-256 match)", flush=True)

    # 6. Prepare a guaranteed-empty overlay directory
    def execute_in_overlay(overlay_root: Path) -> None:
        src_root = overlay_root / "src"
        lib_root = overlay_root / "lib"
        src_root.mkdir(parents=True, exist_ok=True)
        lib_root.mkdir(parents=True, exist_ok=True)

        rebuilt_mods = {tuple(m.split(".")) for m, _, _ in resolved if "." in m}

        book_tracked = tracked_modules(book_dir, anchor["commit"], "HigherToposTheory")
        shared_tracked = tracked_modules(
            shared_pin_repo,
            anchor["pinned_packages"]["lean-formalizations"]["rev"],
            "LeanFormalizations",
        )
        fill_filtered_overlay(
            book_build_lib / "HigherToposTheory",
            lib_root / "HigherToposTheory",
            book_tracked,
            {m for m in rebuilt_mods if m[0] == "HigherToposTheory"},
            ("HigherToposTheory",),
        )
        fill_filtered_overlay(
            shared_pin_repo / ".lake/build/lib/lean/LeanFormalizations",
            lib_root / "LeanFormalizations",
            shared_tracked,
            {m for m in rebuilt_mods if m[0] == "LeanFormalizations"},
            ("LeanFormalizations",),
        )

        pkg_libs = [
            p / ".lake/build/lib/lean"
            for p in sorted(packages_dir.iterdir())
            if p.name != "lean-formalizations" and (p / ".lake/build/lib/lean").is_dir()
        ]
        # Note: lib_root comes first and shadows both HigherToposTheory and LeanFormalizations
        # completely via tracked-only filtered directories; neither raw book_build_lib nor
        # raw lean-formalizations lib is added to LEAN_PATH.
        lean_path = os.pathsep.join(map(str, [lib_root, *pkg_libs]))
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=lean_path)
        flags = [lean_bin, "-j1", f"-M{args.mem_mb}", "-DwarningAsError=true"]

        t_all = time.monotonic()
        for mod, data, tag in resolved:
            stem = Path(*mod.split("."))
            sf = (src_root / stem).with_suffix(".lean")
            of = (lib_root / stem).with_suffix(".olean")
            sf.parent.mkdir(parents=True, exist_ok=True)
            of.parent.mkdir(parents=True, exist_ok=True)
            sf.write_bytes(data)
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
            print(f"PASS {mod} [{tag}] sha256={sha256_bytes(data)} ({dt:.1f}s)", flush=True)

        # 7. Standard-axiom audit on all exported declarations
        audited = manifest["audited_declarations"]
        allowed = set(manifest["allowed_axioms"])
        audit_src = "import TorsionBatchAssembly\n" + "".join(
            f"#print axioms {name}\n" for name in audited
        )
        res = subprocess.run(
            [*flags, "--stdin"],
            input=audit_src,
            text=True,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if res.stdout:
            print(res.stdout.rstrip(), flush=True)
        if res.returncode != 0:
            raise SystemExit(f"FAILED axiom audit ({res.returncode})")

        verdicts = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", res.stdout)
        verdicts_none = re.findall(r"'([^']+)' does not depend on any axioms", res.stdout)
        found = {name for name, _ in verdicts} | set(verdicts_none)
        if found != set(audited):
            raise SystemExit(f"Axiom audit declaration mismatch: {set(audited) ^ found}")
        for name, ax in verdicts:
            used = {s.strip() for s in ax.split(",") if s.strip()}
            if not used <= allowed:
                raise SystemExit(f"Non-standard axiom in {name}: {used - allowed}")
        dt_all = time.monotonic() - t_all
        print(
            f"PASS axiom audit ({len(audited)} declarations, standard axioms only; total {dt_all:.1f}s)",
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
        with TemporaryDirectory(prefix="wieland-torsion-replay-") as tmp:
            execute_in_overlay(Path(tmp))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--book-dir",
        type=Path,
        default=Path.cwd(),
        help="Built Book checkout at public #2445 commit 1f55f727094b2c10a0e7e1d434c695c6996ac0a0 (default: cwd)",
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
        "--shared-git",
        type=Path,
        help="Shared Git checkout containing commit 363e7f7b0b52d7128c22b93b1d5aedd327d2d382 (default: <packages-dir>/lean-formalizations)",
    )
    parser.add_argument(
        "--coefficient-dir",
        type=Path,
        help="Path to sibling verification/WielandCoefficient directory from fork a6497dbe",
    )
    parser.add_argument(
        "--fork-git",
        type=Path,
        help="Git repo containing fork commit a6497dbe if --coefficient-dir is absent (default: --book-dir)",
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
        default=6700,
        help="Lean memory limit in MB (default: 6700)",
    )
    run_replay(parser.parse_args())


if __name__ == "__main__":
    main()
