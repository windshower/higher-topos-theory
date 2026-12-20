module

import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]
private abbrev F : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (stdSimplex.δ (1 : Fin 2))

private theorem valuesQuasicategory (c : Fin 2) : (F.obj c).Quasicategory := by
  fin_cases c
  · exact quasicategory_stdSimplex 0
  · exact quasicategory_stdSimplex 1

private abbrev baseEdge : I ⟶ nerve (Fin 2) :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

private abbrev x : P ⟶ relativeNerve F := relativeNerveFiberInclusion F 0

set_option backward.isDefEq.respectTransparency false in
private theorem sourceProjection : x ≫ relativeNerveProjection F = stdSimplex.δ 1 ≫ baseEdge := by
  calc
    _ = SSet.const (nerveEquiv.symm (0 : Fin 2)) := by
      have h := (isPullback_relativeNerveFiber F 0).w
      rwa [SSet.comp_const] at h
    _ = _ := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (SSet.const (nerveEquiv.symm (0 : Fin 2)) : P ⟶ _) =
        SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ baseEdge)
      rw [SSet.yonedaEquiv_const, ← SSet.yonedaEquiv_naturality]
      apply nerveEquiv.injective
      rfl

-- The nonidentity indexing arrow sends the point into the non-Kan walking arrow.
example : ∃ e : I ⟶ relativeNerve F,
    stdSimplex.δ 1 ≫ e = x ∧ e ≫ relativeNerveProjection F = baseEdge ∧
      IsCocartesianEdge (relativeNerveProjection F) e ∧ IsEquivalenceInTarget e := by
  have hp := isCocartesianFibration_relativeNerveProjection (F := F) valuesQuasicategory
  obtain ⟨e, h₀, hp, hc⟩ := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).2
    baseEdge x sourceProjection
  exact ⟨e, h₀, hp, hc, (isCocartesianEdge_iff_isEquivalenceInTarget valuesQuasicategory e).1 hc⟩

-- The noninvertible arrow in the target fiber fails the coCartesian test.
set_option backward.isDefEq.respectTransparency false in
example : ¬ IsCocartesianEdge (relativeNerveProjection F) (relativeNerveFiberInclusion F 1) := by
  intro hc
  have h := (isCocartesianEdge_iff_isEquivalenceInTarget valuesQuasicategory _).1 hc
  have h' : IsEquivalenceInTarget ((𝟙 (F.obj (1 : Fin 2))) ≫ relativeNerveFiberInclusion F 1) :=
    (Category.id_comp (relativeNerveFiberInclusion F 1)).symm ▸ h
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (𝟙 I))).InvStruct :=
    (isEquivalenceInTarget_fiberInclusion_iff _ _).1 h'
  obtain ⟨J⟩ := hInv
  have hs : J.inv.edge 0 = 1 := congrArg (fun z : I _⦋0⦌ ↦ z 0) J.inv.src_eq
  have ht : J.inv.edge 1 = 0 := congrArg (fun z : I _⦋0⦌ ↦ z 0) J.inv.tgt_eq
  have hle := stdSimplex.monotone_apply J.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  change J.inv.edge 0 ≤ J.inv.edge 1 at hle
  rw [hs, ht] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle
