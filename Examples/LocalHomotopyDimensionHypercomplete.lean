module

import Examples.PresheafHomotopyDimension
import all Examples.PresheafHomotopyDimension
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete

/-!
# Presheaf ∞-topoi are hypercomplete

Presheaves on a small ∞-category are locally of homotopy dimension at most `0` (HTT Example
7.2.1.9), so they form a hypercomplete ∞-topos by HTT Corollary 7.2.1.12. We apply this to the
partially ordered set `a ← x → b`. The homotopy dimension of `P(a ← x → b)` is not at most `0`, so
the condition on the generators does not imply the condition on the final object with the
same bound.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheoryExamples.PresheafHomotopyDimension
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheoryExamples.LocalHomotopyDimensionHypercomplete

private theorem adjunction_of_iso {X Y : SSet.{u}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

/-- Presheaves on a small ∞-category are the trivial left exact localization of themselves. -/
private theorem isInfinityTopos_presheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (presheaves C) := by
  let P : SSet.{u + 1} := printedPresheaves C
  change IsInfinityTopos.{u, u + 1} P
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ P := uliftFunctorSelfIso.{u + 1} P
  refine ⟨C, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
      change simplicialRightCone K ⟶ P at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ e.hom at hc
      refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

/-- Presheaves on any small ∞-category form a hypercomplete ∞-topos. -/
private theorem hypercompletion_presheaves_eq_top (C : SSet.{u}) [C.Quasicategory] :
    hypercompletion (presheaves C) = ⊤ :=
  (isLocallyOfHomotopyDimensionLE_zero_presheaves C).hypercompletion_eq_top
    (isInfinityTopos_presheaves C)

/-- Presheaves on `a ← x → b` form a hypercomplete ∞-topos whose homotopy dimension is not at most
`0`. -/
example : hypercompletion (presheaves span) = ⊤ ∧
    ∃ t, IsFinal (presheaves span) t ∧ ¬ HasHomotopyDimensionLE (presheaves span) t 0 :=
  have ⟨t, ht⟩ := exists_isFinal_presheaves span
  ⟨hypercompletion_presheaves_eq_top span, t, ht, not_hasHomotopyDimensionLE_zero_span ht⟩

end HigherToposTheoryExamples.LocalHomotopyDimensionHypercomplete
