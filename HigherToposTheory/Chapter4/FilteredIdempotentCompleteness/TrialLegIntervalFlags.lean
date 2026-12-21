module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import Mathlib.Tactic.FinCases

public section

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {P : Type u} [PartialOrder P]

private def boundInterval (p : P) : ULift.{u} (Fin 2) →o WithTop P where
  toFun i := if i.down = 0 then ↑p else ⊤
  monotone' := by
    intro i j h
    rcases i with ⟨i⟩
    rcases j with ⟨j⟩
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact le_top
    · exact ((show ¬ (1 : Fin 2) ≤ 0 by decide) h).elim
    · exact le_rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every flag in the two-object interval maps to the same endpoint flag.
This identifies the bound leg independently of the choice of a
realization comparison for the standard interval. -/
private theorem boundInterval_flag (p : P) {n : SimplexCategoryᵒᵖ}
    (f : (nerve (EndpointChain (ULift.up.{u} (0 : Fin 2)) (ULift.up 1))).obj n) :
    (SimplicialPresheafDiagram.mapH (oppositeFlagMap (boundInterval p))
      (x := op ⟨ULift.up (1 : Fin 2)⟩) (y := op ⟨ULift.up 0⟩) f :
        (nerve (EndpointChain (p : WithTop P) ⊤)).obj n) =
      (CategoryTheory.Functor.const _).obj (edge le_top) := by
  apply nerve.ext_of_isThin
  funext k
  change (f.obj k).map (boundInterval p) = edge le_top
  ext z
  rw [mem_map, mem_edge]
  constructor
  · rintro ⟨⟨i⟩, _, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨ULift.up 0, (f.obj k).left, rfl⟩
    · exact ⟨ULift.up 1, (f.obj k).right, rfl⟩


private def oppositeBoundIntervalSimplex :
    (Δ[1] : SSet.{u}) ⟶ (nerve (ULift.{u} (Fin 2))).op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.isoNerve 1).hom

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial edge in the opposite nerve is determined by its two
vertices, including the reversal of the ordinary source and target. -/
private theorem oppositePosetEdge_ext
    (f g : (Δ[1] : SSet.{u}) ⟶ (nerve P).op)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g)
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g) : f = g := by
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  apply nerve.ext_of_isThin
  funext i
  have h₀' := congrArg SSet.yonedaEquiv h₀
  have h₁' := congrArg SSet.yonedaEquiv h₁
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h₀' h₁'
  have H (j : Fin 2) (h : (nerve P).op.δ j (SSet.yonedaEquiv f) =
        (nerve P).op.δ j (SSet.yonedaEquiv g)) :
      (SSet.opObjEquiv (SSet.yonedaEquiv f)).obj (j.rev.succAbove (0 : Fin 1)) =
        (SSet.opObjEquiv (SSet.yonedaEquiv g)).obj (j.rev.succAbove (0 : Fin 1)) := by
    have hh := congrArg (fun s : (nerve P).op _⦋0⦌ ↦ (SSet.opObjEquiv s).obj 0) h
    simpa only [SSet.op_δ, Equiv.apply_symm_apply, nerve.δ_obj] using hh
  fin_cases i
  · exact H 0 h₀'
  · exact H 1 h₁'



set_option backward.isDefEq.respectTransparency false in
private theorem topFlagLeftConeChart_apex (P : Type u) [PartialOrder P] :
    simplicialLeftConePoint.app (nerve P).op ≫ (topFlagLeftConeChart P).hom =
      const (SSet.opObjEquiv.symm (ComposableArrows.mk₀ (⊤ : WithTop P))) := by
  have h : simplicialLeftConePoint.app (nerve P).op ≫ (oppositeUnderJoinSimplexIso (nerve P) ⦋0⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialRightConePoint.app (nerve P)) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    change simplicialJoinInl Δ[0] (nerve P).op =
      (stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (simplicialJoinInr (nerve P) ((SSet.stdSimplex.{u}).obj ⦋0⦌)) ≫
          (oppositeUnderJoinSimplexIso (nerve P) ⦋0⦌).hom
    exact ((congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·)
      (oppositeUnderJoinSimplexIso_free (nerve P) ⦋0⦌)).trans (Iso.inv_hom_id_assoc _ _)).symm
  simp only [topFlagLeftConeChart, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, topFlagRightConeChart_apex]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

private abbrev chartLeg (p : P) : (Δ[1] : SSet.{u}) ⟶ (nerve (WithTop P)).op :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (ComposableArrows.mk₀ p))) ≫
        (topFlagLeftConeChart P).hom

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem chartLeg_boundInterval (p : P) :
    chartLeg p = oppositeBoundIntervalSimplex ≫
      SSet.opFunctor.map (nerveMap (boundInterval p).monotone.functor) := by
  let K := (nerve P).op
  let e := (simplicialJoinStdIso.{u} 0 0).inv
  let b : (Δ[0] : SSet.{u}) ⟶ K :=
    SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (ComposableArrows.mk₀ p))
  let k := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ b)
  let h := (topFlagLeftConeChart P).hom
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ e = simplicialJoinInr Δ[0] Δ[0] :=
    leftConeIntervalChart_point 0
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ e = simplicialJoinInl Δ[0] Δ[0] :=
    leftConeIntervalChart_point 1
  have hkr : simplicialJoinInr Δ[0] Δ[0] ≫ k = b ≫ simplicialLeftConeDiagram.app K := by
    dsimp only [k]
    rw [simplicialJoinInr_naturality]
    rfl
  have hkl : simplicialJoinInl Δ[0] Δ[0] ≫ k = simplicialLeftConePoint.app K := by
    dsimp only [k]
    rw [simplicialJoinInl_naturality, Category.id_comp]
    rfl
  apply oppositePosetEdge_ext
  · change stdSimplex.δ (0 : Fin 2) ≫ e ≫ k ≫ h = _
    rw [← Category.assoc (stdSimplex.δ _) e, h₀, ← Category.assoc, hkr,
      Category.assoc, topFlagLeftConeChart_base]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have hb : SSet.yonedaEquiv b = SSet.opObjEquiv.symm (ComposableArrows.mk₀ p) :=
      Equiv.apply_symm_apply _ _
    rw [hb]
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  · change stdSimplex.δ (1 : Fin 2) ≫ e ≫ k ≫ h = _
    rw [← Category.assoc (stdSimplex.δ _) e, h₁, ← Category.assoc, hkl,
      topFlagLeftConeChart_apex]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl

end

end HigherToposTheory.EndpointChain
