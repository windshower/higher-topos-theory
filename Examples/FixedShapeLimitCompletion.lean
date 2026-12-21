module

import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Actual fixed-shape limit completion
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.FixedShapeLimitCompletionExamples

noncomputable section

private abbrev K : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := simplicialJoin (Δ[0] : SSet.{0}) K
private abbrev U := Set (Fin 2)
private abbrev C : SSet.{0} := nerve U

private def chosen : U := {0}

private def moving : K ⟶ C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (Set.subset_univ chosen)))

private def cone (f : K ⟶ C) (a : U) (ha : ∀ x, a ≤ posetNerveEval f x) : J ⟶ C :=
  (nervePosetJoinHomEquiv Δ[0] K U).symm ⟨(SSet.const (nerveEquiv.symm a), f), fun _ x ↦ by
    change nerveEquiv (nerveEquiv.symm a) ≤ posetNerveEval f x
    simpa only [Equiv.apply_symm_apply] using ha x⟩

private theorem cone_base (f : K ⟶ C) (a : U) (ha : ∀ x, a ≤ posetNerveEval f x) :
    simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ cone f a ha = f :=
  nervePosetJoinHomEquiv_symm_inr _

private theorem cone_apex (f : K ⟶ C) (a : U) (ha : ∀ x, a ≤ posetNerveEval f x) :
    leftConeApex (cone f a ha) = a := by
  change posetNerveEval (simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ cone f a ha)
    (stdSimplex.obj₀Equiv.symm 0) = a
  rw [cone, nervePosetJoinHomEquiv_symm_inl]
  exact Equiv.apply_symm_apply _ _

private theorem allLimits (f : K ⟶ C) :
    ∃ c : J ⟶ C, simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ c = f ∧ IsLimitDiagram c := by
  let a := sInf (Set.range (posetNerveEval f))
  have ha (x : K _⦋0⦌) : a ≤ posetNerveEval f x := sInf_le ⟨x, rfl⟩
  refine ⟨cone f a ha, cone_base _ _ _, (isLimitDiagram_nerve_iff _).2 ?_⟩
  rw [cone_base, cone_apex]
  exact isGLB_sInf _

private def original : J ⟶ C :=
  cone moving ∅ (fun _ ↦ Set.empty_subset _)

private theorem isGLB_moving : IsGLB (Set.range (posetNerveEval moving)) chosen := by
  have h₀ : posetNerveEval moving (stdSimplex.obj₀Equiv.symm 0) = chosen := rfl
  have h₁ : posetNerveEval moving (stdSimplex.obj₀Equiv.symm 1) = Set.univ := rfl
  refine ⟨?_, fun b hb ↦ h₀ ▸ hb ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩
  rintro b ⟨v, rfl⟩
  obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective v
  fin_cases j
  · exact h₀.symm ▸ le_rfl
  · exact h₁.symm ▸ Set.subset_univ _

private theorem original_not_limit : ¬ IsLimitDiagram original := by
  intro h
  have h₁ := (isLimitDiagram_nerve_iff original).1 h
  rw [show simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ original = moving from cone_base _ _ _,
    show leftConeApex original = ∅ from cone_apex _ _ _] at h₁
  have h₂ : chosen = ∅ := isGLB_moving.unique h₁
  have : (0 : Fin 2) ∈ (∅ : U) := h₂ ▸ Set.mem_singleton _
  exact Set.notMem_empty _ this

private abbrev X := (ihom J).obj C
private abbrev Y := (ihom K).obj C
private abbrev P := limitConeObjects K C
private abbrev r : X ⟶ Y := (pre (simplicialJoinInr (Δ[0] : SSet.{0}) K)).app C
private abbrev i : (fullSubcategory X P : SSet.{0}) ⟶ X := (fullSubcategory X P).ι

private def reflectedCone (L : X ⟶ (fullSubcategory X P : SSet.{0})) : J ⟶ C :=
  (functionSpaceVertexEquiv J C).symm
    ((L ≫ i).app (op ⦋0⦌) (functionSpaceVertexEquiv J C original))

-- The actual reflection takes the cone of empty apex over `{0} → univ` to a
-- cone over the same arrow, with the new apex `{0}`.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
example :
    ∃ L : X ⟶ (fullSubcategory X P : SSet.{0}),
      IsQuasicategoryLeftAdjoint L i ∧ ¬ IsLimitDiagram original ∧
      simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ reflectedCone L = moving ∧
        leftConeApex (K := K) (U := U) (reflectedCone L) = chosen := by
  have h := exists_fixedShapeLimitCompletion (K := K) (C := C) allLimits
  obtain ⟨s, q, hq, hs, _, _, _, _, himage, hAdj⟩ := h
  let start : X _⦋0⦌ := functionSpaceVertexEquiv J C original
  let v : X _⦋0⦌ := s.app (op ⦋0⦌) (r.app (op ⦋0⦌) start)
  let result : J ⟶ C := (functionSpaceVertexEquiv J C).symm v
  refine ⟨r ≫ q, hAdj, original_not_limit, ?_⟩
  have hResult : reflectedCone (r ≫ q) = result := by
    unfold reflectedCone
    rw [Category.assoc, hq]
    rfl
  rw [hResult]
  have hv : r.app (op ⦋0⦌) v = r.app (op ⦋0⦌) start :=
    congrArg (fun f : Y ⟶ Y ↦ f.app (op ⦋0⦌) (r.app (op ⦋0⦌) start)) hs
  have hbase : simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ result = moving := by
    apply (functionSpaceVertexEquiv K C).injective
    rw [← functionSpaceVertexEquiv_pre (simplicialJoinInr (Δ[0] : SSet.{0}) K) result]
    change r.app (op ⦋0⦌) (functionSpaceVertexEquiv J C result) = functionSpaceVertexEquiv K C moving
    rw [show functionSpaceVertexEquiv J C result = v from Equiv.apply_symm_apply _ _, hv]
    exact (functionSpaceVertexEquiv_pre (simplicialJoinInr (Δ[0] : SSet.{0}) K) original).trans
      (congrArg (functionSpaceVertexEquiv K C) (cone_base _ _ _))
  have hP : limitConeObjects K C (HomotopyCategory.mk v) := by
    rw [← himage]
    exact ⟨HomotopyCategory.mk (r.app (op ⦋0⦌) start), ⟨Iso.refl _⟩⟩
  have hGLB := (isLimitDiagram_nerve_iff result).1 hP
  rw [hbase] at hGLB
  exact ⟨hbase, hGLB.unique isGLB_moving⟩

end

end HigherToposTheory.FixedShapeLimitCompletionExamples
