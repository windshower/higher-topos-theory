module

public import HigherToposTheory.Chapter5.CocartesianSectionPullback
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# CoCartesian sections over the walking arrow

[HTT Remark 5.4.7.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=472),
printed p. 454. Source evaluation on the full subcategory of coCartesian
sections is a categorical equivalence. A supplied coCartesian transport
determines an inverse with the original endpoint equations.
-/

public section

open CategoryTheory MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {M : SSet.{u}} (p : M ⟶ Δ[1])

/-- The literal source evaluation identifies the coCartesian section
subcategory with the original source fiber. -/
theorem isCategoricalEquivalence_markedCocartesianSectionEvaluation_source
    (hp : IsCocartesianFibration p) :
    SimplicialMap.IsCategoricalEquivalence (markedCocartesianSectionEvaluation p 0) := by
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply SSet.categoricalEquivalence_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact trivialKanFibrations_markedCocartesianSectionEvaluation_source p hp

/-- A choice of coCartesian transport gives a strict section of source
evaluation whose target evaluation is the supplied transport. This choice
is a categorical equivalence in the opposite direction. -/
theorem exists_markedCocartesianSectionEquivalence
    (hp : IsCocartesianFibration p) (F : correspondenceFiber p 0 ⟶ correspondenceFiber p 1)
    (hF : (strictSectionIntervalCorrespondence p).IsAssociatedLeft F) :
    ∃ s : correspondenceFiber p 0 ⟶ markedCocartesianSections p,
      SimplicialMap.IsCategoricalEquivalence s ∧
        s ≫ markedCocartesianSectionEvaluation p 0 = 𝟙 _ ∧
        s ≫ markedCocartesianSectionEvaluation p 1 = F := by
  obtain ⟨s, hs, ht⟩ := exists_markedCocartesianSectionChoice p F hF
  refine ⟨s, (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 ?_, hs, ht⟩
  exact SSet.categoricalEquivalences.of_postcomp s _
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      (isCategoricalEquivalence_markedCocartesianSectionEvaluation_source p hp))
    (hs.symm ▸ SSet.categoricalEquivalences.id_mem _)

end HigherToposTheory
