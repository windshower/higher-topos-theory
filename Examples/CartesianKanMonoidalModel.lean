module

import HigherToposTheory.Chapter1.CartesianKanMonoidalModel

/-! The boundary of the interval and the inner 2-horn test both orders of the
trivial pushout-product condition. A supplied degree-two simplex is outside
the actual pushout-product image. -/

open CategoryTheory MonoidalCategory HomotopicalAlgebra SSet Opposite
open scoped Simplicial

namespace HigherToposTheory.Examples.CartesianKanMonoidalModel

private abbrev B := boundary.{0} 1
private abbrev H := horn.{0} 2 (1 : Fin 3)

private abbrev intervalSimplex : (Δ[1] : SSet.{0}).obj (op ⦋2⦌) :=
  stdSimplex.objMk (SimplexCategory.σ (0 : Fin 2)).toOrderHom

private abbrev triangleSimplex : (Δ[2] : SSet.{0}).obj (op ⦋2⦌) :=
  stdSimplex.objMk .id

private theorem notSurjective_pushoutProductDegreeTwo :
    ¬ Function.Surjective ((B.unionProd H).ι.app (op ⦋2⦌)) := by
  intro h
  let x : ((Δ[1] : SSet.{0}) ⊗ Δ[2]).obj (op ⦋2⦌) := (intervalSimplex, triangleSimplex)
  obtain ⟨y, hy⟩ := h x
  have hm : x ∈ (B.unionProd H).obj _ := hy ▸ y.property
  rcases (Subcomplex.mem_unionProd_iff B H x).mp hm with hh | hb
  · obtain ⟨j, _, hj⟩ := (mem_horn_iff_notMem_range triangleSimplex 1).mp hh
    exact hj ⟨j, rfl⟩
  · obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range intervalSimplex).mp hb
    have hs := (SimplexCategory.epi_iff_surjective
      (f := SimplexCategory.σ (0 : Fin 2))).mp inferInstance
    exact hj (hs j)

example :
    letI := kanQuillenModelCategory.{0}
    let P := Subcomplex.unionProd.pushoutObjObj B H
    let Q := Subcomplex.unionProd.pushoutObjObj H B
    trivialCofibrations SSet.{0} P.ι ∧ trivialCofibrations SSet.{0} Q.ι ∧
      ¬ Function.Surjective (P.ι.app (op ⦋2⦌)) ∧
      P.inl ≫ P.ι = (Δ[1] : SSet.{0}) ◁ H.ι ∧
      P.inr ≫ P.ι = B.ι ▷ (Δ[2] : SSet.{0}) := by
  let := kanQuillenModelCategory.{0}
  let P := Subcomplex.unionProd.pushoutObjObj B H
  let Q := Subcomplex.unionProd.pushoutObjObj H B
  have hB : Cofibration B.ι := (modelCategoryQuillen.cofibration_iff _).mpr inferInstance
  have hH : Cofibration H.ι := (modelCategoryQuillen.cofibration_iff _).mpr inferInstance
  have hW : WeakEquivalence H.ι := (weakEquivalence_iff _).mpr
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mp
      (anodyneExtensions.horn_ι (1 : Fin 3))).2
  have h := kanQuillen_cartesian_monoidal_model.{0, 0, 0}
  exact ⟨(h.1 P hB hH).2 (.inr hW), (h.1 Q hH hB).2 (.inl hW),
    notSurjective_pushoutProductDegreeTwo, Subcomplex.unionProd.ι₁_ι B H,
    Subcomplex.unionProd.ι₂_ι B H⟩

end HigherToposTheory.Examples.CartesianKanMonoidalModel
