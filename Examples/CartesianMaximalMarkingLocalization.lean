module

import HigherToposTheory.Chapter3.CartesianMaximalMarkingLocalization
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

open CategoryTheory HomotopicalAlgebra Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace HigherToposTheory.Examples.CartesianMaximalMarkingLocalization

private abbrev S : SSet.{0} := Δ[2]
private abbrev H : SSet.{0} := Λ[2, 1]

private def innerHornOverTriangle :
    MarkedSSetOver.mk (flat.obj H) (horn 2 1).ι ⟶
      MarkedSSetOver.mk (flat.obj S) (𝟙 S) :=
  Over.homMk (flat.map (horn 2 1).ι) (MarkedSSet.hom_ext (Category.comp_id _))

private theorem horn_not_iso : ¬ IsIso (horn.{0} 2 1).ι := by
  intro h
  have hSurj := (isIso_iff_bijective ((horn.{0} 2 1).ι.app (op ⦋2⦌))).1 inferInstance
  obtain ⟨s, hs⟩ := hSurj.surjective (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hm := s.property
  rw [show s.val = stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) from hs] at hm
  exact objEquiv_symm_notMem_horn_of_isIso 1 (𝟙 ⦋2⦌) hm

-- The horn is sent to the same inclusion of its moving shapes over the triangle.
-- It remains a trivial cofibration when interpreted in the target model.
example :
    ∃ (M₁ M₂ : ModelCategory (MarkedSSetOver S)),
      let I := 𝟭 (MarkedSSetOver S)
      @IsQuillenAdjunction (MarkedSSetOver S) (MarkedSSetOver S) _ _ M₁ M₂ I I Adjunction.id ∧
      (I.map innerHornOverTriangle).left.hom = (horn 2 1).ι ∧
      ¬ IsIso (I.map innerHornOverTriangle).left.hom ∧
      @trivialCofibrations (MarkedSSetOver S) _ M₁.categoryWithCofibrations
        M₁.categoryWithWeakEquivalences _ _ innerHornOverTriangle ∧
      @trivialCofibrations (MarkedSSetOver S) _ M₂.categoryWithCofibrations
        M₂.categoryWithWeakEquivalences _ _ (I.map innerHornOverTriangle) := by
  obtain ⟨M₁, M₂, hC₁, hW₁, _, _, hQuillen⟩ :=
    exists_cartesianMaximalMarkingQuillenAdjunction S
  have hSource : @trivialCofibrations (MarkedSSetOver S) _ M₁.categoryWithCofibrations
      M₁.categoryWithWeakEquivalences _ _ innerHornOverTriangle := by
    rw [trivialCofibrations, hC₁, hW₁]
    refine ⟨(cofibrations_iff _).2 ?_, ?_⟩
    · change Mono (horn.{0} 2 1).ι
      infer_instance
    · exact isCartesianEquivalence_of_markedAnodyne _ (markedAnodyne_flat_map_horn_ι
        (by decide) (by decide))
  exact ⟨M₁, M₂, hQuillen, rfl, horn_not_iso, hSource,
    @IsQuillenAdjunction.map_trivialCofibration _ _ _ _ M₁ M₂ _ _ Adjunction.id
      hQuillen _ _ innerHornOverTriangle hSource⟩

end HigherToposTheory.Examples.CartesianMaximalMarkingLocalization
