# All-degree elementwise `p`-primary torsion for the concrete Wieland coefficient

For each prime `p`, this verification supplement discharges the remaining homotopy-torsion assumption `hx_ge2` of `WielandCoefficientIntegration.obstruction` (and `obstruction_two`) on the concrete small CGWH space `coefficient p` (`S² ∪_{powerMap pole p} D³`) at its canonical basepoint `basepoint p`. [Assembly statements](TorsionBatchAssembly.lean) · [Machine-readable manifest](manifest.json)

## Scope and exact hypothesis accounting

| Stage | Supplement | Discharged unconditionally | Remaining open premises |
| --- | --- | --- | --- |
| Abstract conditional obstruction | `verification/Wieland` (`1ecccd10`) | Reduction of HTT Warning 7.2.2.31 to a path-connected coefficient with `hS`, `hx`, and a nontrivial class `a ≠ 1` | Existence of concrete coefficient `K`, `a ≠ 1`, `hx` (all degrees `≥ 1`), `hS` |
| Concrete topology & CW | `verification/WielandPowerAttachment` (`595358d8`) | Simple connectivity and finite 3-cell CW structure (cells in dimensions 0, 2, 3) of `WielandPowerAttachment.space k` | `bottomClass p ≠ 1`, `hx_ge2` (degrees `≥ 2`), `hS` |
| Concrete coefficient & bottom class | `verification/WielandCoefficient` (`a6497dbe`) | Concrete small CGWH `coefficient p`, `π₁ = 1` (degree-1 torsion), `bottomClass p ≠ 1`, `orderOf (bottomClass p) = p`, finite simplicial model | `hx_ge2` (degrees `≥ 2`), `hS` |
| **All-degree elementwise torsion (this supplement)** | **`verification/WielandTorsion`** | **Full `hx_ge2` (`wieland_hx_ge2`, `wieland_hx_ge2_two`), all-degree topological `p`-primary torsion (`wieland_allDegrees_top_pPowerTorsion`), `MulEquiv` simplicial-to-topological comparison in degrees `≥ 2`, literal `ℤ[1/p]`-augmentation including `H₀`, localized `K(A, m + 1)` acyclicity, and non-vacuity witnesses** | **`hS` only** |

Important mathematical boundaries:

- **Elementwise torsion only.** The proved statement `wieland_hx_ge2` is `∀ j : ℕ, ∀ γ : π_ (j + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p), ∃ k : ℕ, γ ^ (p ^ k) = 1`. The exponent `k` depends on both the degree `j` and the element `γ`; this supplement does **not** prove or imply a uniform exponent across elements or degrees.
- **Pointed Sullivan weak contractibility is NOT settled.** Zero new mathematical hypotheses are added to `obstruction_of_sullivan` / `obstruction_two_of_sullivan` beyond `WielandCoefficientIntegration.obstruction`, and the single remaining open hypothesis is `hS`:
  `IsWeakHomotopyEquivalence (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (B p) (b p)) (basepoint p)) (Y := TopCat.of PUnit.{1}) PUnit.unit).hom`.
- **Standard axioms only.** Every exported theorem audited by [replay.py](replay.py) depends only on `[propext, Classical.choice, Quot.sound]`.

The Sullivan premise is the remaining assumption of the coefficient obstruction theorem. Applying the full Warning also requires identifying the same ∞-topos as 1-localic and establishing the stated cohomological-dimension property for that presentation. Those comparisons are separate formalization tasks.

## Anchor, inherited sources, and newly included Lean files

- **Book anchor:** public [Book PR #2445](https://github.com/higher-category-formalization/higher-topos-theory/pull/2445) commit `1f55f727094b2c10a0e7e1d434c695c6996ac0a0` (Git tree `610005c811e7a79a805b7b9a08960e03a2033c63`, Lean `v4.36.0`), which pins:
  - **Shared PR #1177:** `lean-formalizations` at `7f93e240f06e3ad2e648cc2f813b50bb5a2bf00c` (`https://github.com/higher-category-formalization/lean-formalizations.git`)
  - **Mathlib:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`https://github.com/leanprover-community/mathlib4`)
  - Plus the eight transitive Lake packages locked in `1f55f727:lake-manifest.json`.
- **Public Book and Shared providers fetched from Git:**
  - `HigherToposTheory.Chapter7.AcyclicFiberHomology` from Book PR #2445 (`1f55f727094b2c10a0e7e1d434c695c6996ac0a0`).
  - `LeanFormalizations.Topology.PathCoverCompression` from Shared PR #1177 (`7f93e240f06e3ad2e648cc2f813b50bb5a2bf00c`).
  - `OpenCoverSimplyConnected`, `TwoSphereSimplyConnected` from Shared Hub #4749 (`363e7f7b0b52d7128c22b93b1d5aedd327d2d382`).
  - Seven `#4776` modules (`EuclideanSpherePower`, `SphereClassExtension`, `WielandPowerAttachment`, `SingularPointedHomotopyComparison`, `SingularHomotopyGroupComparison`, `KanRealizationHomotopyGroupComparison`, `WielandPowerAttachmentOrder`) from public Book PR #2444 (`32171d4aecdd77c0ef8e44a66fe60b150e6cbb4c`).
  - `WielandAttachmentTopology` (`34de170ff8ad397afbea06c41c5b6d7b1be97a66`, Book PR #2350), `WielandAttachmentCW` (`6337b51b466e8322ed1aa1085c5976ca19f792c1`, Book PR #2365), and `WielandAttachmentCollar` (`65a8a17680979c07b536f62d6ab483c5b947b377`, Book PR #2427 / Hub #4750).
  - Ten public Wieland providers from Book PRs #2166, #2183, and #2187 (exact commits and blobs listed in the already-shipped sibling `../WielandCoefficient/public-providers.json`).
  - Ten `WielandResult` proof units from `1ecccd10c7a1e0cb238d7e990de4c6376080ccbc:verification/Wieland/proofs/*.lean`.
- **Already shipped in fork commit `a6497dbea01cb43a3def00db237a35cd36653f4e`:**
  - `../WielandCoefficient/Integration.lean` and `../WielandCoefficient/public-providers.json` (read from the sibling directory when placed under `verification/`, or from Git commit `a6497dbe` via `--fork-git`).
- **Newly included Lean sources (exact verified bytes; SHA-256 recorded in [manifest.json](manifest.json)):**
  - [proofs/FiniteStage.lean](proofs/FiniteStage.lean) — simplicial transfer and localized acyclicity of finite `p`-group classifying nerves
  - [proofs/EMLocalized.lean](proofs/EMLocalized.lean) — all-degree `ℤ[1/p]`-acyclicity of `K(A, m + 1)` for elementwise `p`-primary abelian groups `A`
  - [proofs/FirstStage.lean](proofs/FirstStage.lean) — first-nonvanishing simplicial Hurewicz `p`-primary torsion extraction and connected-cover interface
  - [proofs/WhiteheadTower.lean](proofs/WhiteheadTower.lean) — all-degree simplicial Whitehead tower induction
  - [proofs/AttachmentHomology.lean](proofs/AttachmentHomology.lean) — singular homology and `ℤ[1/p]`-acyclicity of `WielandPowerAttachment.space p`
  - [proofs/LocalizedAugmentation.lean](proofs/LocalizedAugmentation.lean) — literal `ℤ[1/p]`-augmentation quasi-isomorphism including `H₀`
  - [proofs/PowerCompatibility.lean](proofs/PowerCompatibility.lean) — `MulEquiv` comparison between `SimplicialHomotopyGroup` and Mathlib's topological `π_(n + 2)` in all degrees `≥ 2`
  - [proofs/JointTorsionConsumer.lean](proofs/JointTorsionConsumer.lean) — interoperability bridge connecting the attachment space, augmentation, and Whitehead stages
  - [TorsionBatchAssembly.lean](TorsionBatchAssembly.lean) — final assembly discharging `hx_ge2` and exposing `obstruction_of_sullivan` / `obstruction_two_of_sullivan`

The final module documentation records the public Book commit and identifies the scope of the Sullivan premise. Its theorem statements and proof terms are byte-identical to the independently audited assembly. The manifest records the SHA-256 of each shipped source.

## Replay

Keep this directory beside `WielandCoefficient` from fork commit `a6497dbea01cb43a3def00db237a35cd36653f4e` (or pass `--coefficient-dir` / `--fork-git`). Start in a built Book checkout at public PR #2445 commit `1f55f727094b2c10a0e7e1d434c695c6996ac0a0` with its locked `lake-manifest.json` dependencies (`lean-formalizations@7f93e240f06e3ad2e648cc2f813b50bb5a2bf00c` and `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) initialized and built.

Set `evidence_dir` to the path of this `WielandTorsion` directory. Fetch the public provider commits without changing any checked-out branch:

```sh
git fetch --no-tags https://github.com/windshower/higher-topos-theory.git \
  32171d4aecdd77c0ef8e44a66fe60b150e6cbb4c \
  1ecccd10c7a1e0cb238d7e990de4c6376080ccbc \
  34de170ff8ad397afbea06c41c5b6d7b1be97a66 \
  6337b51b466e8322ed1aa1085c5976ca19f792c1 \
  65a8a17680979c07b536f62d6ab483c5b947b377
git fetch --no-tags https://github.com/higher-category-formalization/higher-topos-theory.git \
  91772b57c72cfa69065a80922b05af9d88e36986 \
  82c17531362e53d2edd098806bfbf6593c5dea1e \
  a2dda486674606a45244b6e3ccd0395ca7488170
git -C .lake/packages/lean-formalizations fetch --no-tags \
  https://github.com/windshower/lean-formalizations.git \
  363e7f7b0b52d7128c22b93b1d5aedd327d2d382
lake env python3 "$evidence_dir/replay.py"
```

If using a separate read-only Book build cache, Lake packages directory, or Shared checkout holding `363e7f7b`, pass `--book-dir`, `--book-build-lib`, `--packages-dir`, `--shared-git`, and optionally `--overlay-dir <empty-dir>`.

The replay verifies every pin and source SHA-256, filters prebuilt namespace overlays strictly to Git-tracked modules of the pinned anchor, compiles all 44 modules fresh from source in an empty overlay with one Lean thread and warnings fatal, and audits all 16 exported declarations of `TorsionBatchAssembly` for standard axioms only. [Verification log](replay.log)
