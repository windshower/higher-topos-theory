module

import HigherToposTheory.Chapter3.MarkedLimits
import HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import HigherToposTheory.Chapter3.RelativeNerve
import HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs

/-!
Plain-import checks for helpers that callers used to reach through `import all`: the converse
`MarkedSSet.isPullback_of_marked_iff` of `mem_marked_iff_of_isPullback`, the relative-nerve
helpers `Simplex.ext_value`, `prefixInclusion_comp` and `prefixRestriction_comp_inclusion`, and
the vertex helpers used to state and apply `AdjointFunctorCategories.lift_adjoint_pair`. It also
resolves `RelativeNerve.isPullback_of_marked_iff`, the public copy of the lemma under its old
name in `MarkedRelativeNerveAdjunction`.

This file is itself a module, so it sees only what the four imported modules export.
-/

open CategoryTheory SSet HigherToposTheory HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

universe u

/-- The statement of `lift_adjoint_pair` is usable without `import all`: the left endpoint of
the lifted vertex names the left adjoint `f`. -/
example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    ∃ p : (Paired C D) _⦋0⦌,
      functorSimplicialSetVertexEquiv C D (SSet.yonedaEquiv (p.val.left ≫ (FunLeft C D).ι)) = f := by
  obtain ⟨p, hp, _⟩ := lift_adjoint_pair h
  exact ⟨p, by rw [hp, vert_embed]⟩

/-! Resolve the newly public names. -/
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.isPullback_of_marked_iff,
  ``HigherToposTheory.RelativeNerve.isPullback_of_marked_iff,
  ``HigherToposTheory.RelativeNerve.Simplex.ext_value,
  ``HigherToposTheory.RelativeNerve.prefixInclusion_comp,
  ``HigherToposTheory.RelativeNerve.prefixRestriction_comp_inclusion,
  ``HigherToposTheory.AdjointFunctorCategories.opPoint,
  ``HigherToposTheory.AdjointFunctorCategories.δ₀,
  ``HigherToposTheory.AdjointFunctorCategories.vert_decode,
  ``HigherToposTheory.AdjointFunctorCategories.embed,
  ``HigherToposTheory.AdjointFunctorCategories.vert_embed,
  ``HigherToposTheory.AdjointFunctorCategories.rightPointUnop,
  ``HigherToposTheory.AdjointFunctorCategories.rightPointUnop_inclusion,
  ``HigherToposTheory.AdjointFunctorCategories.rightPoint,
  ``HigherToposTheory.AdjointFunctorCategories.rightPoint_vertex]
