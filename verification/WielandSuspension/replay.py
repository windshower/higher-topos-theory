#!/usr/bin/env python3
"""Relocatable single-thread replay for the HTT Warning 7.2.2.31 Sullivan suspension bridge.

Targets personal fork commit 6b878ef20e07740f17ec92f57393fc5573a2fe3d by reusing the sibling
`verification/WielandTorsion` (`manifest.json` and `replay.py`) in place on the same public
Book PR #2445 (1f55f727094b2c10a0e7e1d434c695c6996ac0a0), Shared PR #1177
(7f93e240f06e3ad2e648cc2f813b50bb5a2bf00c), and Mathlib
(fc4f59e577feb1a4956671bc04ac18aaaf8cd842) pins.

First invokes `../WielandTorsion/replay.py` into a fresh empty overlay directory so every
anchor pin, locked Lake package, filtered tracked-only namespace overlay, and upstream/torsion
module is verified and compiled from source. Then compiles `SullivanSuspensionBridge.lean`
inside that same overlay with Lean 4.36.0 (`-j1 -DwarningAsError=true`, `LEAN_NUM_THREADS=1`)
and runs a standard-axiom audit on all 40 exported declarations.

Makes zero modifications to any input checkout, sibling supplement, or prebuilt cache.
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
TARGET_FORK_COMMIT = "6b878ef20e07740f17ec92f57393fc5573a2fe3d"
EXPECTED_BOOK_COMMIT = "1f55f727094b2c10a0e7e1d434c695c6996ac0a0"
EXPECTED_BOOK_TREE = "610005c811e7a79a805b7b9a08960e03a2033c63"
EXPECTED_SHARED_REV = "7f93e240f06e3ad2e648cc2f813b50bb5a2bf00c"
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_TORSION_ASSEMBLY_SHA256 = (
    "48c585616ad4145e6017eeb0798ee16ba4e33715e54fd29689103f26386c88df"
)
EXPECTED_SOURCE_BYTES = 143953
EXPECTED_SOURCE_SHA256 = (
    "3dddde88b05bff669e24a0b7fb04715d13e27eb79fb8d12d32c0cadbe03b4254"
)

DIRECT_BOOK_CHAPTER1_IMPORTS = [
    "CubeBoundarySphere",
    "DiskBoundaryQuotient",
    "HomotopyGroupBasepointPaths",
    "CompactlyGeneratedProducts",
    "RealizationCompactlyGenerated",
]

ALLOWED_AXIOMS = {"Classical.choice", "propext", "Quot.sound"}

AUDITED_DECLS = [
    "SullivanSuspensionBridge.uCompactlyGeneratedSpace_prod_of_compactHausdorff",
    "SullivanSuspensionBridge.compactOpenAdjEquiv",
    "SullivanSuspensionBridge.basedMapsAdjEquiv",
    "SullivanSuspensionBridge.basedMapsRelAdjEquiv",
    "SullivanSuspensionBridge.basedMapsHomotopyRelEquiv",
    "SullivanSuspensionBridge.basedMapsPathEquiv",
    "SullivanSuspensionBridge.basedMaps_joined_iff",
    "SullivanSuspensionBridge.cgBasedMapsToBasedMaps_singular_isIso",
    "SullivanSuspensionBridge.cgBasedMapsCGToBasedMaps_singular_isIso",
    "SullivanSuspensionBridge.cgBasedMapsToBasedMaps_isWeakHomotopyEquivalence",
    "SullivanSuspensionBridge.cgBasedMapsCGToBasedMaps_isWeakHomotopyEquivalence",
    "SullivanSuspensionBridge.cgBasedMaps_weakContractible_iff_basedMaps",
    "SullivanSuspensionBridge.cgBasedMapsCG_weakContractible_iff_basedMaps",
    "SullivanSuspensionBridge.collapseMapEquiv",
    "SullivanSuspensionBridge.collapseHomotopyRelEquiv",
    "SullivanSuspensionBridge.iteratedReducedSuspHomeoCubeSmash",
    "SullivanSuspensionBridge.cubeSmashHomeoSphereSmash",
    "SullivanSuspensionBridge.iteratedReducedSuspHomeoSphereSmash",
    "SullivanSuspensionBridge.basedMaps_zerothHomotopy_bijective_iff",
    "SullivanSuspensionBridge.piBasedMapsConstEquivCubeSmash",
    "SullivanSuspensionBridge.piBasedMapsConstEquivIteratedReducedSusp",
    "SullivanSuspensionBridge.piBasedMapsConstEquivSphereSmash",
    "SullivanSuspensionBridge.subsingleton_pi_basedMaps_iff_const_of_basedNullhomotopic",
    "SullivanSuspensionBridge.basedMaps_weakContractible_iff_iteratedReducedSusp",
    "SullivanSuspensionBridge.basedMaps_weakContractible_iff_sphereSmash",
    "SullivanSuspensionBridge.basedMaps_weakContractible_iff_cubeRelative",
    "SullivanSuspensionBridge.pointedMappingFiber_weaklyContractible_tfae",
    "SullivanSuspensionBridge.hS_iff_iteratedReducedSusp_nullity",
    "SullivanSuspensionBridge.hS_iff_sphereSmash_nullity",
    "SullivanSuspensionBridge.constantDeckDiagonals_iff_iteratedReducedSusp_nullity",
    "SullivanSuspensionBridge.obstruction_of_iteratedReducedSusp_nullity",
    "SullivanSuspensionBridge.obstruction_of_sphereSmash_nullity",
    "SullivanSuspensionBridge.obstruction_two_of_iteratedReducedSusp_nullity",
    "SullivanSuspensionBridge.basedNullhomotopic_postcomp",
    "SullivanSuspensionBridge.basedNullhomotopicAll_of_retract",
    "SullivanSuspensionBridge.consumer_positive_classifying_to_euclidean3",
    "SullivanSuspensionBridge.consumer_higher_degrees_necessary_on_coefficient",
    "SullivanSuspensionBridge.consumer_unbased_compactOpen_not_weaklyContractible",
    "SullivanSuspensionBridge.not_nonempty_homotopy_carryCocycleMap",
    "SullivanSuspensionBridge.consumer_classifying_two_to_K2_not_basedNullhomotopic",
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def verify_torsion_manifest(torsion_dir: Path) -> None:
    manifest_path = torsion_dir / "manifest.json"
    replay_path = torsion_dir / "replay.py"
    if not manifest_path.is_file():
        raise SystemExit(f"Missing sibling torsion manifest: {manifest_path}")
    if not replay_path.is_file():
        raise SystemExit(f"Missing sibling torsion replay: {replay_path}")

    manifest_bytes = manifest_path.read_bytes()
    replay_bytes = replay_path.read_bytes()
    manifest = json.loads(manifest_bytes)

    anchor = manifest.get("book_anchor", {})
    if anchor.get("commit") != EXPECTED_BOOK_COMMIT or anchor.get("tree") != EXPECTED_BOOK_TREE:
        raise SystemExit(
            f"Unexpected book_anchor in {manifest_path}: "
            f"commit={anchor.get('commit')} tree={anchor.get('tree')}"
        )
    pkgs = anchor.get("pinned_packages", {})
    if pkgs.get("lean-formalizations", {}).get("rev") != EXPECTED_SHARED_REV:
        raise SystemExit(f"Unexpected lean-formalizations rev in {manifest_path}")
    if pkgs.get("mathlib", {}).get("rev") != EXPECTED_MATHLIB_REV:
        raise SystemExit(f"Unexpected mathlib rev in {manifest_path}")

    mods = {m["module"]: m for m in manifest.get("modules", [])}
    tba = mods.get("TorsionBatchAssembly")
    if tba is None or tba.get("sha256") != EXPECTED_TORSION_ASSEMBLY_SHA256:
        raise SystemExit(f"Unexpected TorsionBatchAssembly entry in {manifest_path}")

    print(
        f"SIBLING WielandTorsion target_fork={TARGET_FORK_COMMIT} "
        f"manifest_sha256={sha256_bytes(manifest_bytes)} "
        f"replay_sha256={sha256_bytes(replay_bytes)}",
        flush=True,
    )


def run_replay(args: argparse.Namespace) -> None:
    torsion_dir = (args.torsion_dir or (HERE.parent / "WielandTorsion")).resolve()
    verify_torsion_manifest(torsion_dir)

    src_path = HERE / "SullivanSuspensionBridge.lean"
    if not src_path.is_file():
        raise SystemExit(f"Missing bridge source: {src_path}")
    src_bytes = src_path.read_bytes()
    if len(src_bytes) != EXPECTED_SOURCE_BYTES:
        raise SystemExit(
            f"Byte-length mismatch for {src_path}: expected {EXPECTED_SOURCE_BYTES}, got {len(src_bytes)}"
        )
    src_sha = sha256_bytes(src_bytes)
    if src_sha != EXPECTED_SOURCE_SHA256:
        raise SystemExit(
            f"SHA-256 mismatch for {src_path}: expected {EXPECTED_SOURCE_SHA256}, got {src_sha}"
        )
    print(
        f"VERIFIED SullivanSuspensionBridge.lean bytes={len(src_bytes)} sha256={src_sha}",
        flush=True,
    )

    book_dir = args.book_dir.resolve()
    packages_dir = (args.packages_dir or (book_dir / ".lake/packages")).resolve()
    lean_bin = str(args.lean.resolve()) if args.lean else shutil.which("lean")
    if not lean_bin:
        raise SystemExit("Lean binary not found; run under `lake env` or pass --lean")

    def execute_in_overlay(overlay_root: Path) -> None:
        t_all = time.monotonic()

        # 1. Reuse sibling WielandTorsion/replay.py in place into the empty overlay.
        torsion_cmd = [
            sys.executable,
            str(torsion_dir / "replay.py"),
            "--book-dir",
            str(book_dir),
            "--overlay-dir",
            str(overlay_root),
            "--mem-mb",
            str(args.mem_mb),
        ]
        if args.book_build_lib is not None:
            torsion_cmd += ["--book-build-lib", str(args.book_build_lib.resolve())]
        if args.packages_dir is not None:
            torsion_cmd += ["--packages-dir", str(packages_dir)]
        if args.shared_git is not None:
            torsion_cmd += ["--shared-git", str(args.shared_git.resolve())]
        if args.coefficient_dir is not None:
            torsion_cmd += ["--coefficient-dir", str(args.coefficient_dir.resolve())]
        if args.fork_git is not None:
            torsion_cmd += ["--fork-git", str(args.fork_git.resolve())]
        if args.lean is not None:
            torsion_cmd += ["--lean", str(args.lean.resolve())]

        print("BEGIN sibling WielandTorsion/replay.py", flush=True)
        res = subprocess.run(torsion_cmd)
        if res.returncode != 0:
            raise SystemExit(f"FAILED sibling WielandTorsion/replay.py ({res.returncode})")
        print("END sibling WielandTorsion/replay.py", flush=True)

        # 2. Verify tracked Book Chapter 1 imports and TorsionBatchAssembly exist in the filtered overlay.
        src_root = overlay_root / "src"
        lib_root = overlay_root / "lib"
        if not (lib_root / "TorsionBatchAssembly.olean").is_file():
            raise SystemExit(f"Missing compiled TorsionBatchAssembly.olean in {lib_root}")
        for mod in DIRECT_BOOK_CHAPTER1_IMPORTS:
            olean = lib_root / "HigherToposTheory" / "Chapter1" / f"{mod}.olean"
            if not olean.exists():
                raise SystemExit(f"Missing tracked Book Chapter 1 olean in filtered overlay: {olean}")
        print(
            f"VERIFIED filtered overlay imports (TorsionBatchAssembly + {len(DIRECT_BOOK_CHAPTER1_IMPORTS)} Book Chapter 1 modules)",
            flush=True,
        )

        # 3. Compile SullivanSuspensionBridge.lean in the same filtered overlay.
        pkg_libs = [
            p / ".lake/build/lib/lean"
            for p in sorted(packages_dir.iterdir())
            if p.name != "lean-formalizations" and (p / ".lake/build/lib/lean").is_dir()
        ]
        lean_path = os.pathsep.join(map(str, [lib_root, *pkg_libs]))
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=lean_path)
        flags = [lean_bin, "-j1", f"-M{args.mem_mb}", "-DwarningAsError=true"]

        sf = src_root / "SullivanSuspensionBridge.lean"
        of = lib_root / "SullivanSuspensionBridge.olean"
        sf.write_bytes(src_bytes)

        t0 = time.monotonic()
        build_res = subprocess.run(
            [*flags, "-R", str(src_root), "-o", str(of), str(sf)],
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        dt = time.monotonic() - t0
        if build_res.stdout:
            print(build_res.stdout.rstrip(), flush=True)
        if build_res.returncode != 0:
            raise SystemExit(f"FAILED ({build_res.returncode}): SullivanSuspensionBridge")
        print(
            f"PASS SullivanSuspensionBridge [included:SullivanSuspensionBridge.lean] "
            f"sha256={src_sha} ({dt:.1f}s)",
            flush=True,
        )

        # 4. Run standard-axiom audit on all 40 exported declarations.
        audit_src = "import SullivanSuspensionBridge\n" + "".join(
            f"#print axioms {name}\n" for name in AUDITED_DECLS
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
        if found != set(AUDITED_DECLS):
            raise SystemExit(f"Axiom audit declaration mismatch: {set(AUDITED_DECLS) ^ found}")
        for name, ax in verdicts:
            used = {s.strip() for s in ax.split(",") if s.strip()}
            if not used <= ALLOWED_AXIOMS:
                raise SystemExit(f"Non-standard axiom in {name}: {used - ALLOWED_AXIOMS}")
        dt_all = time.monotonic() - t_all
        print(
            f"PASS SullivanSuspensionBridge axiom audit ({len(AUDITED_DECLS)} declarations, "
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
        with TemporaryDirectory(prefix="wieland-suspension-replay-") as tmp:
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
        help="Shared Git checkout containing commit 363e7f7b0b52d7128c22b93b1d5aedd327d2d382",
    )
    parser.add_argument(
        "--torsion-dir",
        type=Path,
        help="Path to sibling verification/WielandTorsion directory from fork 6b878ef2 (default: ../WielandTorsion)",
    )
    parser.add_argument(
        "--coefficient-dir",
        type=Path,
        help="Path to sibling verification/WielandCoefficient directory from fork a6497dbe",
    )
    parser.add_argument(
        "--fork-git",
        type=Path,
        help="Git repo containing fork commit a6497dbe if --coefficient-dir is absent",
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
