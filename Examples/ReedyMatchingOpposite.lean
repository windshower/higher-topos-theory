module

import HigherToposTheory.Chapter1.ReedyMatchingOpposite
import HigherToposTheory.Chapter1.ReedySimplexCategory
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Tactic.FinCases

/-!
# The matching projections of the standard edge

The original two cofaces restrict the identity edge to different vertices.
On the opposite latching side, the same tests use the reversed arrows and the
actual colimit injections.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.ReedyMatchingOpposite

private abbrev R := simplexReedyCategory.op
private abbrev X := (Δ[1] : SSet.{0})
private abbrev j := op ⦋1⦌

private def cofaceIndex (i : Fin 2) : R.MatchingIndex j :=
  ⟨Under.mk (SimplexCategory.δ i).op,
    (simplexReedyCategory_right_iff _).2
      (SimplexCategory.mono_iff_injective.1 (inferInstanceAs (Mono (SimplexCategory.δ i)))),
    fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg (fun a : SimplexCategoryᵒᵖ ↦ a.unop.len) h)⟩

private abbrev edge : X _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private theorem coface_value (i : Fin 2) :
    SSet.stdSimplex.obj₀Equiv
      ((R.matchingMap X j ≫ limit.π (R.matchingDiagram X j) (cofaceIndex i)) edge) = i.rev := by
  erw [R.matchingMap_π]
  fin_cases i <;> rfl

/-- The same two distinct vertices are obtained from the native matching
projections and the two literal opposite latching injections. -/
example (i : Fin 2) :
    SSet.stdSimplex.obj₀Equiv
      ((R.matchingMap X j ≫ limit.π (R.matchingDiagram X j) (cofaceIndex i)) edge) = i.rev ∧
    SSet.stdSimplex.obj₀Equiv
      (((R.op.latchingMap (Functor.op X) (op j)).unop ≫ (colimit.ι (R.oppositeLatchingDiagram X j)
        (R.matchingIndexOp j (cofaceIndex i))).unop) edge) = i.rev := by
  refine ⟨coface_value i, ?_⟩
  erw [← R.matchingMap_comp_matchingIsoOppositeLatching, Category.assoc]
  have h := R.matchingIsoOppositeLatching_inv_π X j (cofaceIndex i)
  erw [← h, Iso.hom_inv_id_assoc]
  exact coface_value i

end HigherToposTheory.Examples.ReedyMatchingOpposite
