# Exact Cohomological Dimension 2 and Unconditional Topos Clauses for HTT Warning 7.2.2.31

Targeting fork head `f5f3c8b7d8ef43ff40c6778298b02bf0d1a59cca` (`https://github.com/windshower/higher-topos-theory.git`) without duplicating any existing fork or orbit-site sources, this supplement proves **exact cohomological dimension 2** (`≤ 2` and `¬ ≤ 1`) and the **all-degree natural continuous-cohomology comparison** on the literal original Wieland orbit-site ∞-topos `wielandInfinitySheaves p` (HTT Warning 7.2.2.31), and assembles them unconditionally with the upstream 1-localicity and `Bℤ_p` 0-truncation clauses now merged on Book `main`. [Lean statements](WielandCohomologicalDimension.lean) · [Manifest](manifest.json) · [Replay script](replay.py) · [Verification log](replay.log)

## Merged Upstream vs. Open PR vs. Remaining Open Premise

- **Merged on Book `main` (`216d3e0c7a702096b411429ecd0a5c5a79e688af`):**
  - `HigherToposTheory/Chapter7/WielandOriginalSpaceSheafEquivalence.lean`: `finiteSheafOrbitRestriction`, `categoricalEquivalences_finiteSheafOrbitRestriction`, and `isLocalic_wielandInfinitySheaves : IsLocalic.{0, 1} 1 (wielandInfinitySheaves p)`. Consumed directly from Book `main`; no duplicate orbit-site comparison is packaged.
  - `HigherToposTheory/Chapter7/WielandFiniteSiteSheaves.lean`: `internalOrbitSheavesEquiv` and `internalOrbitSheavesEquivContinuousZpSet` (`h τ_{≤ 0} Shv(N(C_p)) ≌ Sheaf (wielandTopology p) (Type 0) ≌ ContinuousZpSet.{0} p`).
  - `HigherToposTheory/Chapter7/WielandOrdinaryCohomologicalDimension.lean` and `WielandNaturalCohomology.lean`: sharp ordinary abelian sheaf cohomological dimension 2 (`wielandOrdinarySheafCohomologicalDimensionTwo`) and all-degree natural continuous cohomology comparison (`wielandSheafContinuousCohomologyNatIso`).
  - `HigherToposTheory/Chapter7/AbelianSheafCohomology.lean` and `CohomologicalDimensionComparison.lean`: `HasAbelianCohomologicalDimensionLE ↔ HasCohomologicalDimensionLE` and `HasEilenbergMacLaneCohomologicalDimLE`.
- **Open Book PR `#2433` (`b2468841e5dc2a4f19bf18495f6ffe1e8c4e2614`, not yet merged into Book `main`):**
  - Single public Git provider file: `HigherToposTheory/Chapter7/ToposClassicalCohomologyComparison.lean` (external review: PASS for local correctness and scoped PASS for the all-site cohomology comparison).
  - Specializes directly with zero missing mathematical premises to `(WielandObj p, wielandTopology p)` (`wielandInfinitySheaves_eq_siteSheafTopos : rfl`).
- **Remaining open premise for full HTT Warning 7.2.2.31 (NOT proved here):**
  - Pointed Sullivan mapping-space weak contractibility `hS` for the concrete finite `p`-torsion CW coefficient `WielandPowerAttachment.space p` (yielding non-hypercompleteness and failure of finite homotopy dimension). That premise remains separate and is handled via the sibling `WielandTorsion` / `WielandSuspension` supplements.

## Discriminating Tests Included

- `originalOrbitSite_distinguished_from_finiteSite`: proves positive-level orbits in the literal original site `WielandObj p` have no binary products (`not_hasBinaryProduct_orbits`), whereas the comparison site `FiniteSite p` has all finite limits (`finiteSite_hasFiniteLimits`), while `finiteSheafOrbitRestriction p` transfers `IsLocalic.{0, 1} 1` to the literal original receiver `wielandInfinitySheaves p`.
- `wielandInfinitySheaves_nontrivial_H2_witness` and `punctualComparisonTopos_hasCohomologicalDimensionLE_zero`: exhibits an explicit nontrivial `H²` abelian sheaf witness on `wielandInfinitySheaves p` (ruling out `≤ 1` and `≤ 0`), contrasted directly with the punctual comparison topos `siteSheafTopos (⊥ : GrothendieckTopology (Discrete PUnit.{1}))` which has cohomological dimension `≤ 0`.
- `nonSheafWielandPresheaf_not_isSheaf`: exhibits an explicit presheaf on `WielandObj p` failing `Presieve.IsSheaf (wielandTopology p)`, separating sheaves from raw presheaves.
- `warning_7_2_2_31_topos_clauses_primes_2_3_5`: unconditional concrete instantiations at `p = 2, 3, 5`.

## Anchor and Pins

- **Book anchor:** `https://github.com/higher-category-formalization/higher-topos-theory.git` at `main` commit `216d3e0c7a702096b411429ecd0a5c5a79e688af` (tree `55ca13fda7019930ff34deda942989c590cf73eb`, Lean `v4.36.0`).
- **Locked packages (`216d3e0c7:lake-manifest.json`):**
  - `lean-formalizations`: `47b7eaff35cff1cfbdd199064181d5cf44f5fbb3`
  - `mathlib`: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  - plus the 8 transitive packages recorded in `manifest.json`.
- **Single public open-PR provider:** Book PR `#2433` commit `b2468841e5dc2a4f19bf18495f6ffe1e8c4e2614` (`HigherToposTheory/Chapter7/ToposClassicalCohomologyComparison.lean`).
- **Private dependencies:** None. **Duplicated fork files:** None.

## Replay

Start in a built Book checkout at `main` commit `216d3e0c7a702096b411429ecd0a5c5a79e688af` with its locked `lake-manifest.json` packages built, and fetch open Book PR `#2433` without changing checked-out branches:

```sh
git fetch --no-tags https://github.com/higher-category-formalization/higher-topos-theory.git \
  b2468841e5dc2a4f19bf18495f6ffe1e8c4e2614
lake env python3 "$evidence_dir/replay.py"
```

The replay verifies all pins and SHA-256 hashes, constructs a clean tracked-only filtered overlay, compiles `ToposClassicalCohomologyComparison.lean` and `WielandCohomologicalDimension.lean` with one Lean thread and warnings fatal (`-j1 -DwarningAsError=true`, `LEAN_NUM_THREADS=1`), and audits all 17 exported declarations for standard axioms `[propext, Classical.choice, Quot.sound]` only. [Verification log](replay.log)
