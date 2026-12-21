module

import HigherToposTheory

open CategoryTheory Opposite SSet
open scoped Simplicial
open HigherToposTheory

namespace HigherToposTheory.Tests

noncomputable section

private abbrev triangle := (Δ[2] : SSet.{0})
private abbrev lastVertex : (Δ[0] : SSet.{0}) ⟶ triangle :=
  SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))

private abbrev triangleSlice := simplicialOvercategory lastVertex
private abbrev forgetTriangle : triangleSlice ⟶ triangle :=
  simplicialOvercategoryProjection lastVertex

private def originalTriangle : (Δ[1] : SSet.{0}) ⟶ triangleSlice :=
  (simplicialOvercategoryHomEquiv lastVertex _).symm
    ⟨(LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom, by
      change LeanFormalizations.Quasicategories.simplicialJoinInr
        (Δ[1] : SSet.{0}) Δ[0] ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom = lastVertex
      rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i
      rfl⟩

private def originalEdge : SSet.Edge
    (triangleSlice.δ 1 (SSet.yonedaEquiv originalTriangle))
    (triangleSlice.δ 0 (SSet.yonedaEquiv originalTriangle)) :=
  SSet.Edge.mk _ rfl rfl

/-- The moving triangle in the slice projects to the actual first edge of the standard triangle. -/
private theorem originalTriangle_projection :
    originalTriangle ≫ forgetTriangle = stdSimplex.δ (2 : Fin 3) := by
  rw [simplicialOvercategoryProjection_homEquiv, originalTriangle, Equiv.apply_symm_apply]
  change LeanFormalizations.Quasicategories.simplicialJoinInl
    (Δ[1] : SSet.{0}) Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- Test the actual iterated-slice map and the vertex represented by the original triangle. -/
example :
    let z := triangleSlice.δ 0 (SSet.yonedaEquiv originalTriangle)
    let comparison := pointSliceMap forgetTriangle z
    trivialKanFibrations comparison ∧
      SSet.yonedaEquiv.symm (originalEdge.map forgetTriangle).edge = stdSimplex.δ (2 : Fin 3) ∧
      comparison.app (op ⦋0⦌) (overcategoryVertex originalEdge) =
        overcategoryVertex (originalEdge.map forgetTriangle) := by
  refine ⟨(isRightFibration_simplicialOvercategoryProjection lastVertex).trivialKanFibrations_pointSliceMap _,
    ?_, pointSliceMap_overcategoryVertex _ _⟩
  change SSet.yonedaEquiv.symm (forgetTriangle.app (op ⦋1⦌) (SSet.yonedaEquiv originalTriangle)) = _
  have h := SSet.yonedaEquiv_symm_comp (SSet.yonedaEquiv originalTriangle) forgetTriangle
  exact h.symm.trans (by rw [Equiv.symm_apply_apply, originalTriangle_projection])

/-- The full connectivity comparison on the nonconstant standard triangle keeps the original edge. -/
example (hColim : ∀ p : (simplexCategoryNerve.{0}).op ⟶ triangle, ∃ c, IsInfinityColimit p c)
    (n : WithBot (WithTop ℕ)) :
    IsNConnective n originalEdge ↔ IsNConnective n (originalEdge.map forgetTriangle) :=
  isNConnective_iff_map_sliceProjection lastVertex hColim originalEdge n

end

end HigherToposTheory.Tests
