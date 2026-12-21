module

public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import HigherToposTheory.Chapter4.RepresentableRightFibrations
public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction

/-!
# Representability of diagram overcategories

[HTT Remark 4.4.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=319)
identifies limits of a diagram with representability of its original
overcategory projection. For a specified cone vertex, the comparison
keeps the original point inclusion over the original base.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u

/-- A specified cone vertex is limiting exactly when its point inclusion
in the original overcategory is a contravariant equivalence over the base. -/
theorem isInfinityLimit_iff_contravariantHEquivalences_pointInclusion
    {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ contravariantHEquivalences C
      (rightFibrationPointInclusion (simplicialOvercategoryProjection p) c) :=
  (isInfinityLimit_iff_isHFinal p c).trans
    (isHFinal_iff_contravariantHEquivalences_rightFibrationPointInclusion _
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection p)) c)

/-- **HTT Remark 4.4.4.6.** The actual overcategory projection is
representable if and only if the original diagram admits a limit cone. -/
theorem isRepresentableRightFibration_simplicialOvercategoryProjection_iff
    {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    IsRepresentableRightFibration (simplicialOvercategoryProjection p) ↔
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
        simplicialJoinInr Δ[0] K ≫ q = p ∧ IsLimitDiagram q := by
  let e := simplicialOvercategoryVertexEquiv p
  refine ⟨?_, ?_⟩
  · rintro ⟨_, c, hc⟩
    exact ⟨(e c).val, (e c).property, (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩
  · rintro ⟨q, hq, hLimit⟩
    let c := e.symm ⟨q, hq⟩
    refine ⟨isRightFibration_simplicialOvercategoryProjection p, c,
      (isInfinityLimit_iff_isLimitDiagram p c).2 ?_⟩
    change IsLimitDiagram (e (e.symm ⟨q, hq⟩)).val
    rw [Equiv.apply_symm_apply]
    exact hLimit

end HigherToposTheory
