"""Compile the compatibility proofs in a clean temporary directory under lake env."""
import json, os, pathlib, re, subprocess, sys, tempfile

bundle = pathlib.Path(__file__).resolve().parent
inputs = json.loads((bundle / "providers.json").read_text())
sources = bundle / "proofs"
units = ("Applied", "WielandConstantLoopStalk", "WielandEvaluation", "WielandConclusion",
         "PointedWitness", "LevelZero", "GlobalDimension", "GlobalWitness", "BasepointTorsion", "WielandResult", "Check")
allowed = {"Classical.choice", "propext", "Quot.sound"}

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def validate():
    if git("rev-parse", "HEAD") != inputs["base"]:
        sys.exit("The checkout is at a different Book revision.")
    if git("write-tree") != inputs["tree_with_provider_sources"]:
        sys.exit("The index does not match the nine documented source patches.")
    if set(git("diff", "--name-only").splitlines()) - {"HigherToposTheory.lean"}:
        sys.exit("There are other local edits in the checkout.")
    subprocess.run([sys.executable, "-B", "tools/generate_root.py", "--check"], check=True)

def main():
    validate()
    if not os.environ.get("LEAN_PATH"):
        sys.exit("Run via lake env python3 with the required Book modules already built.")
    print("Book", inputs["base"])
    print("Combined source tree", inputs["tree_with_provider_sources"])
    print(subprocess.check_output(["lean", "--version"], text=True).strip())
    with tempfile.TemporaryDirectory(prefix="wieland-") as build:
        env = dict(os.environ, LEAN_PATH=build + os.pathsep + os.environ["LEAN_PATH"])
        for unit in units:
            opts = ["lean", "-j1", "-M6700", "-DwarningAsError=true", "-R", str(sources),
                    "-o", str(pathlib.Path(build) / (unit + ".olean")), str(sources / (unit + ".lean"))]
            result = subprocess.run(opts, text=True, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.stdout:
                print(result.stdout.rstrip())
            if result.returncode:
                sys.exit(result.returncode)
            print("PASS", unit, flush=True)
        names = set(re.findall(r"^#print axioms (\S+)", (sources / "Check.lean").read_text(), re.M))
        verdicts = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
        found = {name for name, _ in verdicts}
        if names != found or len(names) != 30:
            sys.exit("Unexpected axiom report " + repr(names ^ found))
        for name, axioms in verdicts:
            if not {s.strip() for s in axioms.split(",")} <= allowed:
                sys.exit("Unexpected axiom in " + name)
        print("PASS", len(names), "named declarations with only standard axioms")

if __name__ == "__main__":
    main()
