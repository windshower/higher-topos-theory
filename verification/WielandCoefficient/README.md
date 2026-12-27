# The Wieland obstruction for the concrete coefficient

For each prime `p`, this check specializes `WielandResult.obstruction` to the space obtained by attaching a three-cell to the two-sphere by the sphere power map. The specialization fixes the basepoint at the image of the pole and supplies the class of the bottom sphere in degree two. It checks simple connectivity, the finite cell structure, exact order `p` of the bottom class, and the resulting nonidentity witness. It also checks the specialization at `p = 2`. [Lean statements](Integration.lean)

The consumer uses the packaged public bottom-class declarations from the [#4776 candidate](https://github.com/windshower/higher-topos-theory/commit/32171d4aecdd77c0ef8e44a66fe60b150e6cbb4c).

Two assumptions remain in the obstruction theorem for this coefficient.

- The pointed mapping space from the classifying space of the cyclic group of order `p` to the coefficient is weakly contractible.
- Every element in each homotopy group of degree at least two, at the chosen basepoint, is killed by some power of `p`.

## Replay

Keep this directory beside `WielandPowerAttachment` from the same verification commit. Start in a built Book checkout at `36c6b0a9c1919b6f95c89b6ee4eea07977246dda`. Set `evidence_dir` to the path of this `WielandCoefficient` directory. The script reads exact Git objects, uses the Book's pinned dependencies, and rebuilds the additional proof modules in a fresh temporary directory. [Replay script](replay.py) · [Provider commits and blobs](public-providers.json)

Fetch the Book and Shared sources without changing the checked-out branches.

```sh
git fetch --no-tags https://github.com/windshower/higher-topos-theory.git \
  32171d4aecdd77c0ef8e44a66fe60b150e6cbb4c \
  1ecccd10c7a1e0cb238d7e990de4c6376080ccbc \
  5d0b9636a3fd05eeca7e652ec6e28791bc36a6d9 \
  34de170ff8ad397afbea06c41c5b6d7b1be97a66 \
  6337b51b466e8322ed1aa1085c5976ca19f792c1 \
  65a8a17680979c07b536f62d6ab483c5b947b377 \
  f6596507f35e8057e3dc3954e67e226d2c91edaf
python3 - "$evidence_dir/public-providers.json" <<'PY'
import json, subprocess, sys
from pathlib import Path
commits = sorted({item["commit"] for item in json.loads(Path(sys.argv[1]).read_text())})
subprocess.run(["git", "fetch", "--no-tags",
                "https://github.com/higher-category-formalization/higher-topos-theory.git",
                *commits], check=True)
PY
git -C .lake/packages/lean-formalizations fetch --no-tags \
  https://github.com/windshower/lean-formalizations.git \
  363e7f7b0b52d7128c22b93b1d5aedd327d2d382
lake env python3 "$evidence_dir/replay.py"
```

The replay checks the exact source of each overlaid provider, compiles the combined theorem with warnings fatal and prints its axiom dependencies. [Verification log](replay.log)
