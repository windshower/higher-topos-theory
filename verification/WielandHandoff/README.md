# Contributor handoff for HTT Warning 7.2.2.31

A contributor can finish the conditional theorem in [UnifiedWarningIntegration.lean](UnifiedWarningIntegration.lean) by supplying the following hypothesis at the single prime 2.

```lean
∀ m : ℕ, BasedNullhomotopicAll
  (iteratedReducedSusp m (classifyingPointed 2)) (coefficientPointed 2)
```

The declaration to apply is `UnifiedWarningIntegration.warning_7_2_2_31_two_of_iteratedReducedSusp_nullity`. Its receiver is the original space-valued Wieland sheaf topos. The alternative entry point `warning_7_2_2_31_of_sullivan` takes pointed Sullivan weak contractibility directly. Either route must use the specified coefficient. Vanishing of ordinary cohomology operations alone does not discharge the hypothesis.

## Reuse and verification

- The original orbit-site equivalence and 1-localicity are already on [Book main](https://github.com/higher-category-formalization/higher-topos-theory/blob/216d3e0c7a702096b411429ecd0a5c5a79e688af/HigherToposTheory/Chapter7/WielandOriginalSpaceSheafEquivalence.lean).
- The [compact consumer](checked/WielandCohomologicalDimensionConsumer.lean) specializes Dharmavati213's all-site comparison in [Book PR #2433](https://github.com/higher-category-formalization/higher-topos-theory/pull/2433) to prove exact cohomological dimension two for every prime. Its independent replay used the PR base, its locked dependencies, and the newer Book dimension-comparison module. The [input hashes](checked/compat-inputs.json) and [nine-declaration audit](checked/compat.log) identify precisely what passed.
- The [packaged dimension replay](../WielandDimension/README.md) adds examples and checks. The included 17-declaration log is the worker's compatibility-mode run. The submitter stopped local verification before the additional newer-Book replay began. A contributor can run the packaged replay to check that pin.
- The [suspension bridge](../WielandSuspension/) and [all-degree torsion supplement](../WielandTorsion/) are available in this tree. The [integration source](UnifiedWarningIntegration.lean) imports the built dimension and suspension modules. Its [worker log](replay.log) records the four declarations audited. The last three declarations explicitly take a Sullivan or nullity hypothesis.
- The [exploratory directory](exploratory/) preserves the worker's mod-2 Steenrod calculations as an optional starting point. The worker reported compiling `SimplicialSteenrodSquares.lean` with SHA-256 `99a754a318da5a1b8dbefd14cc2b84eb7e0ca750b3edbf30c04023c3f3b58dc5` using Lean 4.36.0. `ClassifyingSteenrodAction.lean` is an unfinished snapshot. Neither file is imported by the conditional theorem or the dimension proof.

Before developing more foundations, search the current Book, Shared, mathlib and open PRs for a Sullivan result applicable to the exact source and target. A successful completion should compile the final specialization without a Sullivan or nullity hypothesis and record its transitive axiom audit. Please coordinate ownership on [Hub #3905](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3905).
