"""Replay the combined consumer in the Lake environment of the indicated Book base."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

BASE = "36c6b0a9c1919b6f95c89b6ee4eea07977246dda"
SHARED_PIN = "47b7eaff35cff1cfbdd199064181d5cf44f5fbb3"
MATHLIB_PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TEST_HASH = "81613dfd2ef53aed89a0eead249717628dffd66e3976114edf12ce4d2073d576"
GROUPS = [
    ("book-shared", SHARED_PIN, ["LeanFormalizations.Topology.PathCoverCompression"]),
    ("shared", "363e7f7b0b52d7128c22b93b1d5aedd327d2d382", [
        "LeanFormalizations.Topology.OpenCoverSimplyConnected",
        "LeanFormalizations.Topology.TwoSphereSimplyConnected"]),
    ("book", "5d0b9636a3fd05eeca7e652ec6e28791bc36a6d9", [
        "HigherToposTheory.Chapter1.EuclideanSpherePower",
        "HigherToposTheory.Chapter1.SphereClassExtension",
        "HigherToposTheory.Chapter7.WielandPowerAttachment"]),
    ("book", "34de170ff8ad397afbea06c41c5b6d7b1be97a66", [
        "HigherToposTheory.Chapter7.WielandAttachmentTopology"]),
    ("book", "6337b51b466e8322ed1aa1085c5976ca19f792c1", [
        "HigherToposTheory.Chapter7.WielandAttachmentCW"]),
    ("book", "65a8a17680979c07b536f62d6ab483c5b947b377", [
        "HigherToposTheory.Chapter7.WielandAttachmentCollar"]),
]

def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])

def fill_import_directory(source, dest, overlay_modules, prefix=()):
    # Lean resolves a module namespace in the first matching import directory.
    # Forward untouched modules there while giving every rebuilt module private outputs.
    dest.mkdir(parents=True, exist_ok=True)
    for child in source.iterdir():
        name = (*prefix, child.name)
        if child.is_dir() and any(m[:len(name)] == name for m in overlay_modules):
            fill_import_directory(child, dest / child.name, overlay_modules, name)
        elif not any(m[:-1] == prefix and child.name.startswith(m[-1] + ".")
                     for m in overlay_modules):
            (dest / child.name).symlink_to(child)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shared", type=Path, required=True,
                        help="Shared Git checkout containing the candidate commit")
    shared = parser.parse_args().shared.resolve()
    book = Path.cwd()
    repos = {"book": book, "shared": shared, "book-shared": book / ".lake/packages/lean-formalizations"}
    for path, rev in [(book, BASE), (book / ".lake/packages/mathlib", MATHLIB_PIN),
                      (book / ".lake/packages/lean-formalizations", SHARED_PIN)]:
        if git(path, "rev-parse", "HEAD").decode().strip() != rev:
            raise SystemExit(f"Unexpected revision in {path}. Expected {rev}")
    test = Path(__file__).with_name("Interaction.lean")
    if hashlib.sha256(test.read_bytes()).hexdigest() != TEST_HASH:
        raise SystemExit("Consumer source changed")
    lean = shutil.which("lean")
    if not lean or "version 4.36.0" not in subprocess.check_output([lean,"--version"],text=True):
        raise SystemExit("Run under the Book Lean 4.36.0 toolchain")
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    modules = {tuple(n.split(".")) for _, _, names in GROUPS for n in names}
    with TemporaryDirectory(prefix="htt-cw-replay-") as temp:
        src, lib = Path(temp) / "src", Path(temp) / "lib"
        for ns in sorted({m[0] for m in modules}):
            origin = next((p/ns for p in paths if (p/ns).is_dir()), None)
            if origin is None:
                raise SystemExit(f"Build {ns} before replay")
            fill_import_directory(origin, lib / ns, modules, (ns,))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, *paths])),
                   LEAN_NUM_THREADS="1")
        flags = [lean, "-j1", "-M5500", "-DwarningAsError=true"]
        for owner, rev, names in GROUPS:
            for name in names:
                stem = Path(*name.split("."))
                source, obj = (src/stem).with_suffix(".lean"), (lib/stem).with_suffix(".olean")
                source.parent.mkdir(parents=True, exist_ok=True)
                obj.parent.mkdir(parents=True, exist_ok=True)
                source.write_bytes(git(repos[owner], "show", f"{rev}:{stem.as_posix()}.lean"))
                subprocess.run([*flags, "-R", src, "-o", obj, source], env=env, check=True)
                print(f"Checked {name} at {rev[:12]}", flush=True)
        subprocess.run([*flags, "--stdin"], input=test.read_bytes(), env=env, check=True)
        print("Combined consumer passed", flush=True)

if __name__ == "__main__":
    main()
