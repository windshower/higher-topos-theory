module

import HigherToposTheory.Chapter4.RepresentableLimitOvercategory
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-! For the arrow from 1 to 2 in the three-element order, the cone at 1 gives
the original contravariant point equivalence, and the cone at 0 fails it. -/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

private abbrev K := (Δ[1] : SSet.{0})
private abbrev C := nerve (Fin 3)

private def diagram : K ⟶ C :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (by decide : (1 : Fin 3) ≤ 2)))

private theorem diagram_vertex (x : K _⦋0⦌) :
    posetNerveEval diagram x = (stdSimplex.obj₀Equiv x).succ := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i <;> rfl

private theorem one_le_diagram_vertex (x : K _⦋0⦌) :
    1 ≤ posetNerveEval diagram x := by
  rw [diagram_vertex]
  exact Nat.succ_le_succ (Nat.zero_le _)

private def coneData (a : Fin 3) (ha : a ≤ 1) :
    { pq : ((Δ[0] : SSet.{0}) ⟶ C) × (K ⟶ C) //
      ∀ k l, posetNerveEval pq.1 k ≤ posetNerveEval pq.2 l } :=
  ⟨(SSet.const (nerveVertex a), diagram), fun _ l ↦ ha.trans (one_le_diagram_vertex l)⟩

private noncomputable def cone (a : Fin 3) (ha : a ≤ 1) : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ C :=
  (nervePosetJoinHomEquiv Δ[0] K (Fin 3)).symm (coneData a ha)

private theorem cone_restriction (a : Fin 3) (ha : a ≤ 1) :
    simplicialJoinInr Δ[0] K ≫ cone a ha = diagram :=
  congrArg (Prod.snd ∘ Subtype.val)
    ((nervePosetJoinHomEquiv Δ[0] K (Fin 3)).apply_symm_apply (coneData a ha))

private theorem cone_apex (a : Fin 3) (ha : a ≤ 1) : leftConeApex (cone a ha) = a := by
  have e : simplicialJoinInl Δ[0] K ≫ cone a ha = SSet.const (nerveVertex a) :=
    congrArg (Prod.fst ∘ Subtype.val)
      ((nervePosetJoinHomEquiv Δ[0] K (Fin 3)).apply_symm_apply (coneData a ha))
  change posetNerveEval (simplicialJoinInl Δ[0] K ≫ cone a ha) (stdSimplex.obj₀Equiv.symm 0) = _
  rw [e]
  rfl

private noncomputable abbrev limitCone := cone 1 le_rfl
private noncomputable abbrev lowerCone := cone 0 (by decide)
private noncomputable abbrev limitVertex :=
  (simplicialOvercategoryVertexEquiv diagram).symm ⟨limitCone, cone_restriction 1 le_rfl⟩
private noncomputable abbrev lowerVertex :=
  (simplicialOvercategoryVertexEquiv diagram).symm ⟨lowerCone, cone_restriction 0 (by decide)⟩

private theorem limitCone_isLimit : IsLimitDiagram limitCone := by
  rw [isLimitDiagram_nerve_iff, cone_restriction, cone_apex]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact one_le_diagram_vertex x
  · intro a ha
    exact ha ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩

example :
    IsRepresentableRightFibration (simplicialOvercategoryProjection diagram) :=
  (isRepresentableRightFibration_simplicialOvercategoryProjection_iff diagram).2
    ⟨limitCone, cone_restriction 1 le_rfl, limitCone_isLimit⟩

example :
    contravariantHEquivalences C
      (rightFibrationPointInclusion (simplicialOvercategoryProjection diagram) limitVertex) := by
  apply (isInfinityLimit_iff_contravariantHEquivalences_pointInclusion diagram _).1
  apply (isInfinityLimit_iff_isLimitDiagram diagram _).2
  change IsLimitDiagram ((simplicialOvercategoryVertexEquiv diagram)
    ((simplicialOvercategoryVertexEquiv diagram).symm ⟨limitCone, cone_restriction 1 le_rfl⟩)).val
  rw [Equiv.apply_symm_apply]
  exact limitCone_isLimit

example :
    ¬ contravariantHEquivalences C
      (rightFibrationPointInclusion (simplicialOvercategoryProjection diagram) lowerVertex) := by
  intro h
  have h := (isInfinityLimit_iff_contravariantHEquivalences_pointInclusion diagram _).2 h
  have h := (isInfinityLimit_iff_isLimitDiagram diagram _).1 h
  change IsLimitDiagram ((simplicialOvercategoryVertexEquiv diagram)
    ((simplicialOvercategoryVertexEquiv diagram).symm ⟨lowerCone, cone_restriction 0 (by decide)⟩)).val at h
  rw [Equiv.apply_symm_apply, isLimitDiagram_nerve_iff, cone_restriction, cone_apex] at h
  have hle : (1 : Fin 3) ≤ 0 := h.2 (by
    rintro _ ⟨x, rfl⟩
    exact one_le_diagram_vertex x)
  exact (by decide : ¬ (1 : Fin 3) ≤ 0) hle
