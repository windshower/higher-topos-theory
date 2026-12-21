module

import HigherToposTheory

/-!
Root-import checks for the edges of functor simplicial sets. Evaluating the
edge of a unit transformation at an object gives the component of the unit
there, the printed `u(C)` of HTT Definition 5.2.2.7.
-/

open CategoryTheory MonoidalClosed HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``functorSimplicialSetEdgeEquiv,
  ``functorSimplicialSetEdgeEquiv_apply_h,
  ``functorSimplicialSetEdgeEquiv_symm_apply_edge,
  ``functorSimplicialSetVertexEquiv_apply,
  ``functorSimplicialSetVertexEquiv_δ,
  ``functorSimplicialSetVertexEquiv_δ_one,
  ``functorSimplicialSetVertexEquiv_δ_zero
]

/-- The edge of `Fun(C, C)` given by a unit transformation evaluates at each
object to the component of the unit at that object. -/
example {C D : SSet.{u}} (f : C ⟶ D) (g : D ⟶ C) (η : AdjunctionUnitTransformation f g)
    (x : C _⦋0⦌) :
    (SSet.yonedaEquiv.symm ((functorSimplicialSetEdgeEquiv (𝟙 C) (f ≫ g)).symm η).edge :
        (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C) ≫ evalAtVertex x C =
      SSet.yonedaEquiv.symm (η.component x).edge := by
  rw [comp_evalAtVertex, η.component_yoneda, functorSimplicialSetEdgeEquiv_symm_apply_edge]
  change _ ≫ uncurry (curry η.h) = _
  rw [uncurry_curry]
