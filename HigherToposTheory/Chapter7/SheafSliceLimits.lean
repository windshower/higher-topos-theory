module

public import HigherToposTheory.Chapter6.LimitsInSlices
public import HigherToposTheory.Chapter7.OpenInfSheaves
public import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories

/-!
# Limits in slices of the ∞-topos of sheaves of spaces

Let `X` be a topological space and `G` a sheaf of spaces on `X`. Limits of sheaves of spaces are
computed on sections, so both the sections over an open subset `V` and the functor `F ↦ F(- ∩ V)`
([HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781)) preserve them.
A limit of a diagram in the slice over `G` is a limit in `Shv(X)` of the diagram extended by the
base object `G` (`Chapter6/LimitsInSlices`). Hence the maps which these functors induce on the slice
over `G` preserve limits too. In particular they preserve cotensors in `Shv(X)_{/G}`.

## Main results

- `isLimitDiagram_comp_infSheaves`: `F ↦ F(- ∩ V)` preserves small limits.
- `exists_limitDiagram_overcategory_sheavesOfSpace`: slices of `Shv(X)` have small limits.
- `isLimitDiagram_comp_pointSliceMap_infSheaves`: the map which `F ↦ F(- ∩ V)` induces on slices
  preserves small limits.
- `isLimitDiagram_comp_pointSliceMap_sheafEvaluation`: the same for sections over `V`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type (u + 1)} [TopologicalSpace X] {K : SSet.{u + 1}}

/-- The functor `F ↦ F(- ∩ V)` on sheaves of spaces preserves small limits. -/
theorem isLimitDiagram_comp_infSheaves [FunctorToTypes.Small.{u} K] (V : Opens X)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ infSheaves V spaces.{u}) := by
  refine (isLimitDiagram_sheavesOfSpace_spaces_iff _).2 fun U ↦ ?_
  have h : infSheaves V spaces.{u} ≫ sheafEvaluation spaces.{u} U =
      sheafEvaluation spaces.{u} (U ⊓ V) := by
    change (sheavesOfSpace X spaces.{u}).ι ≫ infPre V spaces.{u} ≫ evalAtVertex _ _ = _
    rw [pre_app_comp_evalAtVertex]
    rfl
  rw [Category.assoc, h]
  exact (isLimitDiagram_sheavesOfSpace_spaces_iff q).1 hq (U ⊓ V)

private theorem small_join_point [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (simplicialJoin K (Δ[0] : SSet.{u + 1})) := by
  exact smallJoin hK (smallStdSimplex 0)

/-- Every small diagram in the slice over a sheaf of spaces `G` has a limit cone. -/
theorem exists_limitDiagram_overcategory_sheavesOfSpace [FunctorToTypes.Small.{u} K]
    (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (k : K ⟶ simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ _)) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶
        simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ _),
      simplicialJoinInr _ _ ≫ q = k ∧ IsLimitDiagram q := by
  have := small_join_point (K := K)
  obtain ⟨r, hr, hlim, -⟩ := exists_limitDiagram_sheavesOfSpace_spaces
    (K := simplicialJoin K Δ[0]) (overcategoryJoinDiagram _ k)
  obtain ⟨q, hq, -, hq'⟩ := exists_limitDiagram_overcategory _ k hr hlim
  exact ⟨q, hq, hq'⟩

/-- The functor `F ↦ F(- ∩ V)` preserves small limits in the slice over a sheaf of spaces `G`. -/
theorem isLimitDiagram_comp_pointSliceMap_infSheaves [FunctorToTypes.Small.{u} K] (V : Opens X)
    (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶
      simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ _)}
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ pointSliceMap (infSheaves V spaces.{u}) G) := by
  have := small_join_point (K := K)
  exact isLimitDiagram_comp_pointSliceMap _ G hq fun r hr ↦
    isLimitDiagram_comp_infSheaves (K := simplicialJoin K Δ[0]) V hr

/-- Sections over `V` preserve small limits in the slice over a sheaf of spaces `G`. -/
theorem isLimitDiagram_comp_pointSliceMap_sheafEvaluation [FunctorToTypes.Small.{u} K]
    (V : Opens X) (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶
      simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ _)}
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ pointSliceMap (sheafEvaluation spaces.{u} V) G) := by
  have := small_join_point (K := K)
  exact isLimitDiagram_comp_pointSliceMap _ G hq fun r hr ↦
    (isLimitDiagram_sheavesOfSpace_spaces_iff (K := simplicialJoin K Δ[0]) r).1 hr V

end

end HigherToposTheory
