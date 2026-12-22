module

import HigherToposTheory.Chapter7.SheafSliceLimits

/-!
Import and exposure check for `HigherToposTheory.Chapter6.LimitsInSlices` and
`HigherToposTheory.Chapter7.SheafSliceLimits`.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``overcategoryJoinDiagram,
  ``iteratedOvercategoryJoinIso,
  ``overcategoryAmbientCone,
  ``overcategoryAmbientCone_eq,
  ``isLimitDiagram_overcategory_iff,
  ``exists_limitDiagram_overcategory,
  ``isLimitDiagram_comp_simplicialOvercategoryChange,
  ``isLimitDiagram_comp_pointSliceMap,
  ``pointSliceMap_projection,
  ``isLimitDiagram_comp_infSheaves,
  ``exists_limitDiagram_overcategory_sheavesOfSpace,
  ``isLimitDiagram_comp_pointSliceMap_infSheaves,
  ``isLimitDiagram_comp_pointSliceMap_sheafEvaluation]

-- The ambient cone of the image of a cone is the image of the ambient cone, seen from the narrow
-- import, and limit cones in the slice are detected in the target.
example {K C D : SSet.{u}} (F : C ⟶ D) (z : C _⦋0⦌)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶
      simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C))
    (h : IsLimitDiagram (overcategoryAmbientCone _ q ≫ F)) :
    IsLimitDiagram (q ≫ simplicialOvercategoryChange _ (𝟙 _) F rfl) := by
  rw [isLimitDiagram_overcategory_iff, overcategoryAmbientCone_change]
  exact h
