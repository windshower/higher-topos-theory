module

import HigherToposTheory.Chapter5.TruncationEssentialImage
import HigherToposTheory.Chapter2.InitialFinalObjects

/-! The actual `(-2)`-reflection of the standard 2-simplex sends its initial
vertex to the final vertex. Its essential image retains the final vertex
and excludes the original initial vertex. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncationEssentialImage

private abbrev triangle : SSet.{0} := Δ[2]
private abbrev vertex (i : Fin 3) : triangle _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private instance : triangle.Quasicategory := quasicategory_stdSimplex 2

private theorem truncated_eq_hFinal : truncatedObjectProperty (-2) triangle = hFinal triangle := by
  funext c
  exact propext ((isTruncatedObject_neg_two_iff_isFinal _).trans
    (SimplicialMap.isHFinal_iff_isFinal _).symm)

private theorem isFinal_eq_last {v : triangle _⦋0⦌} (hv : IsFinal triangle v) : v = vertex 2 := by
  obtain ⟨e, he₁, he₀⟩ := hv.exists_hom (vertex 2)
  have hs : e 0 = 2 := congrArg (fun x : triangle _⦋0⦌ ↦ x 0) he₁
  have ht : e 1 = v 0 := congrArg (fun x : triangle _⦋0⦌ ↦ x 0) he₀
  have hh : 2 ≤ v 0 := by
    rw [← hs, ← ht]
    exact (stdSimplex.objEquiv e).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  exact le_antisymm (Fin.le_last _) hh

example : ∃ (R : triangle ⟶ (truncatedObjects (-2) triangle : SSet.{0}))
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects (-2) triangle).ι),
    (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ triangle) ≫
        toEssentialImage (R ≫ (truncatedObjects (-2) triangle).ι) ≫ (truncationEssentialImageIso hR).hom =
      stdSimplex.δ (1 : Fin 3) ≫ R ∧
    (R ≫ (truncatedObjects (-2) triangle).ι).app (op ⦋0⦌) (vertex 0) = vertex 2 ∧
    essentialImageProperty (R ≫ (truncatedObjects (-2) triangle).ι) (HomotopyCategory.mk (vertex 2)) ∧
    ¬ essentialImageProperty (R ≫ (truncatedObjects (-2) triangle).ι)
      (HomotopyCategory.mk (vertex 0)) := by
  have h2 : SimplicialMap.IsHFinal (vertex 2) :=
    (SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_stdSimplex_two_two
  have h : IsReflectiveSubcategory (truncatedObjectProperty (-2) triangle) :=
    truncated_eq_hFinal ▸ isReflectiveSubcategory_hFinal_of_exists_isHFinal ⟨vertex 2, h2⟩
  obtain ⟨R, hR⟩ := h
  let y := R.app (op ⦋0⦌) (vertex 0)
  have hy : IsTruncatedObject (-2) y.val :=
    (mem_fullSubcategory_obj_zero (truncatedObjectProperty (-2) triangle) y.val).1 y.property
  refine ⟨R, hR, ?_, isFinal_eq_last ((isTruncatedObject_neg_two_iff_isFinal _).1 hy), ?_, ?_⟩
  · rw [toEssentialImage_truncation hR]
  · rw [essentialImageProperty_truncation hR]
    exact (isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_stdSimplex_two_two
  · rw [essentialImageProperty_truncation hR]
    intro h0
    have he : vertex 0 = vertex 2 := isFinal_eq_last ((isTruncatedObject_neg_two_iff_isFinal _).1 h0)
    exact (by decide : (0 : Fin 3) ≠ 2) (stdSimplex.obj₀Equiv.symm.injective he)

end HigherToposTheory.Examples.TruncationEssentialImage
