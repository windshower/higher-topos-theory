module

import HigherToposTheory.Chapter3.MaximalMarkingCombinatorialModel

open CategoryTheory HomotopicalAlgebra Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace HigherToposTheory.Examples.MaximalMarkingCombinatorialModel

noncomputable section

private abbrev S : SSet.{0} := Δ[2]
private abbrev I : SSet.{0} := Δ[1]
private abbrev edge : I ⟶ S := stdSimplex.δ (1 : Fin 3)

private abbrev A : MarkedSSetOver S := MarkedSSetOver.mk (flat.obj I) edge
private abbrev B : MarkedSSetOver S := MarkedSSetOver.mk (flat.obj S) (𝟙 S)

private def diagonal : A ⟶ B :=
  Over.homMk (flat.map edge) (MarkedSSet.hom_ext (Category.comp_id _))

private abbrev marking := (sharpOverAdjunction S).unit.app A

private theorem marking_not_iso : ¬ IsIso marking := by
  intro h
  have hm := (isIso_sharpOverAdjunction_unit_app_iff S A).1 h (𝟙 I)
  obtain ⟨x, hx⟩ := (mem_flat_marked_iff I (𝟙 I)).1 hm
  have hv : stdSimplex.δ.{0} (0 : Fin 2) = stdSimplex.δ.{0} 1 := by
    simpa only [hx, Category.comp_id] using
      (show stdSimplex.δ.{0} (0 : Fin 2) ≫ SSet.const x =
          stdSimplex.δ.{0} 1 ≫ SSet.const x by rw [SSet.comp_const, SSet.comp_const])
  have hEnds := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ I ↦
    stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) hv
  have h10 : (1 : Fin 2) = 0 := by
    simpa only [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, yonedaEquiv_const,
      Equiv.apply_symm_apply] using hEnds
  exact (by decide : (1 : Fin 2) ≠ 0) h10

-- Mark the moving diagonal of the original triangle by cobase change from its
-- flat edge. The original maps from the triangle and the marked edge form the square.
example :
    diagonal.left.hom = edge ∧ marking.left.hom = 𝟙 I ∧ ¬ IsIso marking ∧
    diagonal ≫ pushout.inl diagonal marking = marking ≫ pushout.inr diagonal marking ∧
    edge ≫ (pushout.inl diagonal marking).left.hom ∈ (pushout diagonal marking).left.marked ∧
    maximalMarkingEquivalences S (pushout.inl diagonal marking) := by
  obtain ⟨M, hProper, _, hC, hW, _, _, _⟩ := exists_leftProperCombinatorialMaximalMarkingModel S
  let := M
  have hi : Cofibration diagonal := (cofibration_iff diagonal).2 (hC.symm ▸
    ((cofibrations_iff diagonal.left).2 (by
      change Mono edge
      infer_instance) : cofibrationsOver S diagonal))
  have hj : WeakEquivalence marking := (weakEquivalence_iff marking).2
    (hW.symm ▸ maximalMarkingEquivalences_sharpOverAdjunction_unit A)
  have hk := (isLeftProper_iff _).1 hProper (IsPushout.of_hasPushout diagonal marking) hi hj
  have hDiagonal : edge ≫ (pushout.inl diagonal marking).left.hom ∈
      (pushout diagonal marking).left.marked := by
    have hSquare := congrArg (fun f ↦ f.left.hom)
      (pushout.condition (f := diagonal) (g := marking))
    change edge ≫ (pushout.inl diagonal marking).left.hom =
      marking.left.hom ≫ (pushout.inr diagonal marking).left.hom at hSquare
    let r : I ⟶ (pushout diagonal marking).left.obj :=
      (pushout.inr diagonal marking).left.hom
    have hImage := (pushout.inr diagonal marking).left.map_mem (mem_sharp_marked I (𝟙 I))
    change (𝟙 I) ≫ r ∈ _ at hImage
    rw [Category.id_comp] at hImage
    have hLeg : edge ≫ (pushout.inl diagonal marking).left.hom = r := calc
      _ = marking.left.hom ≫ r := hSquare
      _ = 𝟙 I ≫ r := congrArg (fun f : I ⟶ I ↦ f ≫ r) (sharpOverAdjunction_unit_hom S A)
      _ = r := Category.id_comp r
    exact hLeg.symm ▸ hImage
  exact ⟨rfl, sharpOverAdjunction_unit_hom S A, marking_not_iso, pushout.condition,
    hDiagonal, hW ▸ (weakEquivalence_iff _).1 hk⟩

end
end HigherToposTheory.Examples.MaximalMarkingCombinatorialModel
