module

import HigherToposTheory.Chapter5.CompactObjectsInProducts
import all Examples.AdjointCompactObjects

/-! The product of two walking arrows has a compact initial vertex. Its
compactness test preserves the colimit of the moving diagonal diagram. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.CompactObjectsInProducts

noncomputable section

private abbrev walkingArrow : SSet.{0} := Δ[1]
private abbrev factors (_ : Bool) := walkingArrow
private abbrev initialVertex : walkingArrow _⦋0⦌ :=
  AdjointCompactObjects.includeInitial.app (op ⦋0⦌) AdjointCompactObjects.pt

private def productInitial : (∏ᶜ factors) _⦋0⦌ :=
  yonedaEquiv (Pi.lift (fun _ : Bool ↦ SSet.const (X := Δ[0]) initialVertex))

private theorem productInitial_projection (i : Bool) :
    (Pi.π factors i).app (op ⦋0⦌) productInitial = initialVertex := by
  have h := congrArg SSet.yonedaEquiv
    (Pi.lift_comp_π (fun _ : Bool ↦ SSet.const (X := Δ[0]) initialVertex) i)
  simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, productInitial] using h

/-- The actual projected cone is the moving identity colimit in each factor,
and the product corepresentable sends the given cone to a colimit. -/
theorem compactInitialProduct_on_moving_colimit :
    ∃ c : simplicialRightCone walkingArrow ⟶ walkingArrow,
      simplicialRightConeDiagram.app walkingArrow ≫ c = 𝟙 walkingArrow ∧
      (∀ i, Pi.lift (fun _ : Bool ↦ c) ≫ Pi.π factors i = c) ∧
      IsColimitDiagram (Pi.lift (fun _ : Bool ↦ c)) ∧
      IsColimitDiagram (compactTestCone productInitial (Pi.lift (fun _ : Bool ↦ c))) := by
  obtain ⟨c, hc, hcol, _⟩ := AdjointCompactObjects.compactInitialImage_on_moving_colimit
  have hBool : HasCardinalLT Bool Cardinal.aleph0.{0} :=
    (hasCardinalLT_aleph0_iff Bool).2 inferInstance
  have hcompact := isKappaCompactObject_pi_of_projections.{0, 0, 0} Cardinal.isRegular_aleph0 hBool
    (fun _ ↦ AdjointCompactObjects.compactInitialImage.1) productInitial (fun i ↦ by
      rw [productInitial_projection i]
      exact AdjointCompactObjects.compactInitialImage)
  have hπ (i : Bool) := Pi.lift_comp_π (fun _ : Bool ↦ c) i
  have hprod : IsColimitDiagram (Pi.lift (fun _ : Bool ↦ c)) :=
    (isColimitDiagram_pi_iff _).2 (fun i ↦ (congrArg (fun p ↦ IsColimitDiagram p) (hπ i)).mpr hcol)
  let : FunctorToTypes.Small.{0} walkingArrow := fun _ ↦ inferInstance
  have hK : HigherToposTheory.IsKappaFiltered walkingArrow Cardinal.aleph0.{0} :=
    HigherToposTheory.isKappaFiltered_of_isFinal Cardinal.isRegular_aleph0 _ isFinal_stdSimplexOne_one
  exact ⟨c, hc, hπ, hprod, hcompact.2 hK _ hprod⟩

end

end HigherToposTheory.Examples.CompactObjectsInProducts
