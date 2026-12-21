module

import HigherToposTheory

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CartesianSectionMappingSpaces
open LeanFormalizations.Quasicategories (sectionSpace)
open scoped Simplicial

universe u

example {M : SSet.{u}} (p : M ⟶ Δ[1]) (hp : IsCartesianFibration p)
    (x : sectionSpace p (𝟙 (Δ[1] : SSet.{u})) _⦋0⦌) :
    IsReflectiveSubcategory (cartesianSectionProperty p) ∧
      ∃ η : (Δ[1] : SSet.{u}) ⟶ sectionSpace p (𝟙 (Δ[1] : SSet.{u})),
        η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
        η ≫ terminalEvaluation p = SSet.const ((terminalEvaluation p).app (op ⦋0⦌) x) ∧
        IsLocalizationMorphism (cartesianSectionProperty p) η ∧
        ∀ z : sectionSpace p (𝟙 (Δ[1] : SSet.{u})) _⦋0⦌,
          cartesianSectionProperty p (HomotopyCategory.mk z) →
          IsIso (homotopyHomPrecompose (SimplicialMap.homotopyEnrichmentEdge η)
            (SimplicialMap.homotopyEnrichmentVertex _ z)) := by
  obtain ⟨η, h₀, hη, hLoc⟩ := exists_cartesianSectionLocalization p hp x
  exact ⟨isReflectiveSubcategory_cartesianSections p hp, η, h₀, hη, hLoc,
    fun z hz ↦ isIso_precompose_cartesianSection p hp η _ hη z hz⟩
