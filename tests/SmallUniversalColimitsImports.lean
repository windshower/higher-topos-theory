import HigherToposTheory

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

example : List Lean.Name :=
  [``HasSmallUniversalColimits, ``hasSmallUniversalColimits_tfae]

-- A public caller at bound 0 in ambient universe 1, specializing the right-cone test to a point.
example {X : SSet.{1}} [X.Quasicategory]
    (hPullback : ∀ d : (Λ[2, 2] : SSet.{1}) ⟶ X, ∃ c, IsInfinityLimit d c)
    (hColim : ∀ (K : SSet.{1}) [FunctorToTypes.Small.{0} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c)
    (h : HasSmallUniversalColimits.{1, 0} X)
    (α : simplicialRightCone (Δ[0] : SSet.{1}) ⟶ (ihom Δ[1]).obj X)
    (hα : IsCartesianTransformation α) (ht : IsColimitDiagram (α ≫ arrowEndpoint X 1)) :
    IsColimitDiagram (α ≫ arrowEndpoint X 0) := by
  let : FunctorToTypes.Small.{0} (Δ[0] : SSet.{1}) := fun _ ↦ inferInstance
  have hp := isCartesianFibration_arrowTarget_iff_cospanLimits.mpr hPullback
  have criterion := (hasSmallUniversalColimits_tfae hp hColim).out 1 5
  exact criterion.mp h _ α hα ht
