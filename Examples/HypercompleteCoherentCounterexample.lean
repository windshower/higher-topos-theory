module

import HigherToposTheory.Chapter6.HypercompleteCoherentCounterexample
import HigherToposTheory.Chapter7.CoherentGlobalSections

/-!
# Hypercomplete sheaves on a coherent space: contrast with `Shv(X)` (HTT 6.5.4.5, 6.5.4.7)

Let `X = CoherentSpaceU.{u}` be the coherent space `ULift.{u, 0} (ℕ → ThreePt)` constructed in
`HigherToposTheory.Chapter6.HypercompleteCoherentCounterexample`.

* On the non-hypercomplete ∞-topos `Shv(ULift X)`, the global sections functor
  `Γ : Shv(ULift X) → 𝒮` **does** preserve small filtered colimits, by
  HTT Corollary 7.3.5.4 (`isSmallKappaContinuous_sheafGlobalSections_ulift`).
* On the hypercompletion `Shv(ULift X)^`, by contrast, the filtered sequence
  `counterexampleHyperSeq` (`F₀ → F₁ → ⋯`) of hypercomplete sheaves with empty global sections has
  a final object as its colimit (`exists_colimitDiagram_counterexampleHyperSeq_isFinal`), so
  `Γ : Shv(ULift X)^ → 𝒮` does **not** preserve small filtered colimits
  (`not_isSmallKappaContinuous_hypercompletion_sheafGlobalSections`) and no final object of
  `Shv(ULift X)^` is compact (`not_isCompactObject_isFinal_hypercompletion_sheavesOfSpace`),
  establishing HTT Counterexample 6.5.4.5.
* Consequently `Shv(ULift X)` is **not** hypercomplete
  (`hypercompletion_sheavesOfSpace_coherentSpace_ne_top`) and does **not** have enough points
  (`not_enoughPoints_sheavesOfSpace_coherentSpace`,
  `not_forall_isStalkEquivalence_isIso_sheavesOfSpace_coherentSpace`), establishing
  HTT Remark 6.5.4.7.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory HigherToposTheory.HypercompleteCoherentCounterexample
open scoped Simplicial

namespace HigherToposTheory.Examples.HypercompleteCoherentCounterexample

universe u v

/-! ### Contrast: `Γ` preserves filtered colimits on `Shv(X)` but not on `Shv(X)^` -/

/-- On the non-hypercomplete ∞-topos `Shv(ULift CoherentSpaceU)`, global sections preserve all
small filtered colimits (HTT Corollary 7.3.5.4). -/
example :
    IsSmallKappaContinuous.{u + 1, v, u}
      (sheafGlobalSections (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) Cardinal.aleph0 := by
  let : CompactSpace CoherentSpaceU.{u} := compactSpace_coherentSpaceU
  let : QuasiSeparatedSpace CoherentSpaceU.{u} := quasiSeparatedSpace_coherentSpaceU
  let : PrespectralSpace CoherentSpaceU.{u} := prespectralSpace_coherentSpaceU
  exact isSmallKappaContinuous_sheafGlobalSections_ulift CoherentSpaceU.{u}

/-- On the hypercompletion `Shv(ULift CoherentSpaceU)^`, global sections fail to preserve small
filtered colimits (HTT Counterexample 6.5.4.5). -/
example :
    ¬ IsSmallKappaContinuous.{u + 1, v, u}
      (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) ≫
        sheafGlobalSections (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})
      Cardinal.aleph0 :=
  not_isSmallKappaContinuous_hypercompletion_sheafGlobalSections

/-- No final object of `Shv(ULift CoherentSpaceU)^` is compact (HTT Counterexample 6.5.4.5). -/
example
    {t : (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) :
      SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) :
    ¬ IsCompactObject.{u + 1, u} t :=
  not_isCompactObject_isFinal_hypercompletion_sheavesOfSpace ht

/-! ### Stage-0 sanity check: hypercomplete yet with empty global sections -/

/-- The initial term `F₀` of the sequence is hypercomplete and has no global sections. -/
example :
    stageSheaf.{u} 0 ∈
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})).obj
          (op ⦋0⦌) ∧
      IsEmpty (((stageStrictPresheaf.{u} 0).obj (op ⊤)) _⦋0⦌) :=
  ⟨mem_hypercompletion_stageSheaf 0, isEmpty_stageStrictPresheaf_top 0⟩

/-- In `Shv(ULift CoherentSpaceU)^`, the colimit of `counterexampleHyperSeq` is a final object. -/
example :
    ∃ (c : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) :
          SSet.{u + 1})),
      simplicialRightConeDiagram.app _ ≫ c = counterexampleHyperSeq.{u} ∧
      IsColimitDiagram c ∧
      IsFinal _ ((simplicialRightConePoint.app _ ≫ c).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
  exists_colimitDiagram_counterexampleHyperSeq_isFinal

/-! ### Failure of hypercompleteness and Deligne's theorem on `Shv(X)` (HTT Remark 6.5.4.7) -/

/-- `Shv(ULift CoherentSpaceU)` is neither hypercomplete nor does it have enough points: there is
an `∞`-connective stalk equivalence that is not an equivalence. -/
example :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) ≠ ⊤ ∧
      ¬ IsIso (hypercompletionInclusion
        (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})) ∧
      ¬ ∀ (F G : (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} :
          SSet.{u + 1}) _⦋0⦌) (f : Edge F G),
        (∀ x : ULift.{u + 1} CoherentSpaceU.{u}, IsStalkEquivalence f x) →
        IsIso (HomotopyCategory.homMk f) :=
  ⟨hypercompletion_sheavesOfSpace_coherentSpace_ne_top,
    not_isIso_hypercompletionInclusion_sheavesOfSpace_coherentSpace,
    not_forall_isStalkEquivalence_isIso_sheavesOfSpace_coherentSpace⟩

end HigherToposTheory.Examples.HypercompleteCoherentCounterexample
