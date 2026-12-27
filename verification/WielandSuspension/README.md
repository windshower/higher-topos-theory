# Pointed suspension and sphere-smash bridge for the concrete Wieland Sullivan premise

Targeting fork commit `6b878ef20e07740f17ec92f57393fc5573a2fe3d`, this supplement bridges the literal remaining weak-contractibility premise `hS` of `TorsionBatchAssembly.obstruction_of_sullivan` (and `WielandCoefficientIntegration.obstruction`) on the actual based compact-open mapping space `basedMaps (PointedCompactOpen.realizedVertex (B p) (b p)) (basepoint p)` to ordinary based nullhomotopy tests on all iterated reduced suspensions `Σ^m |B(ℤ/p)|`, all Euclidean sphere smashes `(S^m, o m) ∧ |B(ℤ/p)|`, and relative cube-boundary families (`m = 0, 1, 2, …`). [Bridge source](SullivanSuspensionBridge.lean) · [Replay script](replay.py) · [Verification log](replay.log)

## Scope and exact mathematical boundaries

- **Exact equivalence (`↔`) and conditional plug-in only — NOT a proof of universal nullity.** This supplement proves the exact bidirectional equivalences `hS_iff_iteratedReducedSusp_nullity`, `hS_iff_sphereSmash_nullity`, `constantDeckDiagonals_iff_iteratedReducedSusp_nullity`, and `pointedMappingFiber_weaklyContractible_tfae`, and plugs them directly into `TorsionBatchAssembly.obstruction_of_sullivan` (`obstruction_of_iteratedReducedSusp_nullity`, `obstruction_of_sphereSmash_nullity`, `obstruction_two_of_iteratedReducedSusp_nullity`). It does **not** prove `∀ m : ℕ, BasedNullhomotopicAll (iteratedReducedSusp m (classifyingPointed p)) (coefficientPointed p)` (nor `m = 0` nullity) for `coefficient p`.
- **Higher homotopy groups and arbitrary mapping-space basepoints removed from the testing condition.** The reduced criteria ask solely for based nullhomotopy (`BasedNullhomotopicAll`, i.e., triviality of `[P, Q]_*`) on ordinary continuous maps `Σ^m |B(ℤ/p)| →* coefficient p` (or `(S^m, o m) ∧ |B(ℤ/p)| →* coefficient p`) for all `m : ℕ` (including `m = 0`), with no mention of compact-open mapping topologies, `GenLoop`, `π_{n+1}`, or arbitrary basepoints `f : basedMaps ...`. Basepoint transport from arbitrary `f` to `constBased` is discharged from the `m = 0` nullity case via `basedMaps_joined_iff` and `homotopyGroupEquivOfPath`.
- **Ordinary vs. compactly generated topologies.** Works directly on the ordinary compact-open topology `basedMaps` and ordinary product `K × X` (requiring only `UCompactlyGeneratedSpace X`, satisfied by `|B(ℤ/p)|`, without local compactness), and proves singular-complex isomorphisms and weak homotopy equivalences comparing `cgBasedMaps`, `cgBasedMapsCG`, and `basedMaps`.
- **Discriminating consumers included.** Verifies an unconditional positive test on actual `|B(ℤ/p)|` into `(ℝ³, 0)` (`consumer_positive_classifying_to_euclidean3`), strict necessity of higher degrees `m ≥ 1` on `S¹ →* coefficient p` (`consumer_higher_degrees_necessary_on_coefficient`), strict necessity of the basepoint constraint on unbased `C(|B(ℤ/p)|, coefficient p)` (`consumer_unbased_compactOpen_not_weaklyContractible`), and unconditional falsifiability of the `m = 0` test on actual `|B(ℤ/2)| →* |K(ℤ/2, 2)|` via the carry 2-cocycle (`consumer_classifying_two_to_K2_not_basedNullhomotopic`).
- **Broader HTT Warning 7.2.2.31 caveat.** Even once universal based nullity on `Σ^m |B(ℤ/p)| →* coefficient p` is proved, applying the full Warning 7.2.2.31 still separately requires identifying `wielandInfinitySheaves p` as 1-localic and establishing the stated cohomological-dimension bound for that presentation.
- **Reviewed source.** The statements and proofs match the independently checked source. The documentation incorporates the review findings about declaration names, the Euclidean test and the scope of the obstruction theorem. The replay checks the shipped file against SHA-256 `3dddde88b05bff669e24a0b7fb04715d13e27eb79fb8d12d32c0cadbe03b4254` and audits 40 declarations.

## Anchor, sibling reuse, and dependencies

- **Target fork commit:** `6b878ef20e07740f17ec92f57393fc5573a2fe3d` (`https://github.com/windshower/higher-topos-theory.git`).
- **Reused in place (zero inherited Lean files copied):**
  - Sibling `../WielandTorsion` (`manifest.json` and `replay.py` from `6b878ef2`, building all 44 upstream and torsion modules including `TorsionBatchAssembly`).
  - Sibling `../WielandCoefficient` (`public-providers.json` and `Integration.lean` from `a6497dbe`, consumed via `../WielandTorsion/replay.py`).
- **Public Book, Shared, and Mathlib pins (identical to `../WielandTorsion/manifest.json`):**
  - Book PR #2445: `1f55f727094b2c10a0e7e1d434c695c6996ac0a0` (tree `610005c811e7a79a805b7b9a08960e03a2033c63`, Lean `v4.36.0`), directly providing `HigherToposTheory.Chapter1.{CubeBoundarySphere,DiskBoundaryQuotient,HomotopyGroupBasepointPaths,CompactlyGeneratedProducts,RealizationCompactlyGenerated}`.
  - Shared PR #1177: `7f93e240f06e3ad2e648cc2f813b50bb5a2bf00c`.
  - Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, directly providing `Mathlib.Topology.Maps.Proper.Basic` and `Mathlib.Analysis.Convex.Contractible`.
- **Private dependencies:** None.

## Replay

Place this `WielandSuspension` directory beside `WielandTorsion` and `WielandCoefficient` under `verification/` (from fork commit `6b878ef20e07740f17ec92f57393fc5573a2fe3d`), or pass `--torsion-dir` / `--coefficient-dir`. Start in a built Book checkout at public PR #2445 commit `1f55f727094b2c10a0e7e1d434c695c6996ac0a0` with its locked `lake-manifest.json` dependencies built and the public provider commits fetched as documented in `../WielandTorsion/README.md`:

```sh
lake env python3 "$evidence_dir/replay.py"
```

When using a separate read-only Book build cache, Lake packages directory, or Shared checkout holding `363e7f7b`, pass `--book-dir`, `--book-build-lib`, `--packages-dir`, `--shared-git`, and optionally `--overlay-dir <empty-dir>` and `--lean <path-to-lean-4.36.0>`.

The replay invokes `../WielandTorsion/replay.py` in a fresh temporary overlay (verifying all pins, tracked-only namespace filtering, all 44 upstream/torsion modules, and the 16 `TorsionBatchAssembly` axiom audits), then compiles `SullivanSuspensionBridge.lean` with one Lean thread and warnings fatal (`-j1 -DwarningAsError=true`, `LEAN_NUM_THREADS=1`) and audits all 40 exported declarations for standard axioms only. [Verification log](replay.log)
