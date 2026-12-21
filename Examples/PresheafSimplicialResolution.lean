module

import HigherToposTheory.Chapter5.PresheafSimplicialResolution
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import HigherToposTheory.Chapter4.CategoryOfSimplices

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.CategoryOfSimplices HigherToposTheory.PresheafSimplicialResolution
open scoped Simplicial

namespace HigherToposTheory.Examples.PresheafSimplicialResolution

noncomputable section

private abbrev K : SSet.{0} := nerve (ULift.{0} (Fin 2))
private abbrev edge : Δ[1] ⟶ K := (stdSimplex.isoNerve.{0} 1).hom
private abbrev face (i : Fin 2) := SimplexCategory.const ⦋0⦌ ⦋1⦌ i

-- Restricting the same edge along its two faces selects distinct actual summands.
example :
    ((degreeFiber K 0).obj ⟨stdSimplex.map (face 0) ≫ edge⟩).left =
      op (CategoryOfSimplices.mk (SSet.const (X := Δ[0]) (nerveVertex (ULift.up (0 : Fin 2))))) ∧
    ((degreeFiber K 0).obj ⟨stdSimplex.map (face 1) ≫ edge⟩).left =
      op (CategoryOfSimplices.mk (SSet.const (X := Δ[0]) (nerveVertex (ULift.up (1 : Fin 2))))) := by
  constructor <;> rw [degreeFiber_obj_left]
  all_goals
    exact congrArg (fun σ : (Δ[0] : SSet.{0}) ⟶ K ↦ op (CategoryOfSimplices.mk σ))
      (SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl))

-- The two different simplex lifts have the original ordinal maps as their projections.
example (i : Fin 2) :
    (oppositeProjection K).map
      (restrictSimplexHom (CategoryOfSimplices.mk edge) (face i)).op =
        AsSmall.up.map (face i).op :=
  oppositeProjection_map_restrictSimplexHom _ _

-- The source theorem resolves the Yoneda presheaf of the initial vertex on
-- the walking arrow. Its augmentation and its degree-one coproduct are literal.
example :
    ∃ R : Resolution K
      ((printedYonedaEmbedding K).app (op ⦋0⦌) (ULift.up (nerveVertex (ULift.up 0)))),
      IsSmallYonedaCoproduct K
        ((simplicialRightConeDiagram.app _ ≫ R.cone).app (op ⦋0⦌) (degreeVertex 1)) ∧
      simplicialRightConePoint.app _ ≫ R.cone =
        SSet.const ((printedYonedaEmbedding K).app (op ⦋0⦌)
          (ULift.up (nerveVertex (ULift.up 0)))) := by
  obtain ⟨R⟩ := exists_printedPresheaf_simplicialResolution K
    ((printedYonedaEmbedding K).app (op ⦋0⦌) (ULift.up (nerveVertex (ULift.up 0))))
  exact ⟨R, R.degreeCoproduct 1, R.apex⟩

end

end HigherToposTheory.Examples.PresheafSimplicialResolution
