module

import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import HigherToposTheory.Chapter2.InitialFinalObjects
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories

/-! The actual undercategory of vertex zero in `Δ[1]` has a moving edge
from the identity to the original arrow `0 → 1`. Its degenerate cocone
has that moving arrow as apex. The empty cocone has the identity as apex. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.LocalEquivalences
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.StronglySaturatedUndercategories

noncomputable section

private abbrev C := (Δ[1] : SSet.{1})
private abbrev P := (Δ[0] : SSet.{1})
private abbrev v (i : Fin 2) : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev p : P ⟶ C := SSet.const (v 0)
private abbrev D := simplicialUndercategory p

private local instance : C.Quasicategory := quasicategory_stdSimplex 1
private local instance : D.Quasicategory := quasicategory_simplicialUndercategory p

local notation "join" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "joinInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "joinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
local notation "joinStd" => LeanFormalizations.Quasicategories.simplicialJoinStdIso

private theorem ambientInitial : HasInitialObject C :=
  ⟨v 0, (SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero⟩

private def moving : C ⟶ D :=
  (simplicialUndercategoryHomEquiv p C).symm ⟨(joinStd 0 1).hom ≫ stdSimplex.σ 0, by
    change joinInl P C ≫ (joinStd 0 1).hom ≫ stdSimplex.σ 0 = p
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases j
    rfl⟩

private def movingCone : simplicialRightCone C ⟶ D :=
  intervalCocone ≫ moving

private theorem movingCone_apex :
    movingCone.app (op ⦋0⦌) (simplicialRightConeVertex C) = moving.app (op ⦋0⦌) (v 1) := by
  have h : LeanFormalizations.Quasicategories.simplicialJoinInr C P ≫ intervalCocone =
      SSet.const (v 1) := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr C P ≫ (joinStd 1 0).hom ≫
      stdSimplex.σ 1 = _
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl
  unfold simplicialRightConeVertex
  rw [← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv
    (LeanFormalizations.Quasicategories.simplicialJoinInr C P ≫ (intervalCocone ≫ moving)) = _
  rw [← Category.assoc, h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem movingCone_base :
    simplicialRightConeDiagram.app C ≫ movingCone = moving := by
  change joinInl C P ≫ ((joinStd 1 0).hom ≫ stdSimplex.σ 1) ≫ moving = _
  rw [← Category.assoc, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  have h : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 C := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases j <;> rfl
  rw [h, Category.id_comp]

private theorem moving_face (i : Fin 2) :
    undercategoryEdge (SSet.yonedaEquiv ((stdSimplex.δ i : P ⟶ C) ≫ moving)) =
      stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) ≫
        SimplexCategory.σ 0) := by
  rw [undercategoryEdge, simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
    simplicialUndercategoryHomEquiv_naturality, moving, Equiv.apply_symm_apply]
  change (joinStd 0 0).inv ≫ joinMap (𝟙 P ×ₘ stdSimplex.map (SimplexCategory.δ i)) ≫
    (joinStd 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ 0) = _
  have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{1}
    (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [CategoryTheory.Functor.map_id] at hn
  rw [← Category.assoc (joinMap _), hn, Category.assoc, Iso.inv_hom_id_assoc,
    ← CategoryTheory.Functor.map_comp]

private theorem moving_first :
    undercategoryEdge (moving.app (op ⦋0⦌) (v 0)) = SSet.const (v 0) := by
  have h : moving.app (op ⦋0⦌) (v 0) = SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2)) ≫ moving) := by
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  rw [h, moving_face]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j <;> rfl

private theorem moving_last :
    undercategoryEdge (moving.app (op ⦋0⦌) (v 1)) = 𝟙 C := by
  have h : moving.app (op ⦋0⦌) (v 1) = SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2)) ≫ moving) := by
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  rw [h, moving_face]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j <;> rfl

/-- The supplied colimit cone has distinct base arrows and apex the original edge `0 → 1`. -/
theorem moving_colimit (S : Set (C ⟶ C)) (hS : IsStronglySaturated.{1, 0} S)
    (hMove : (𝟙 C) ∈ S) :
    IsColimitDiagram movingCone ∧
      undercategoryEdge (movingCone.app (op ⦋0⦌) (simplicialRightConeVertex C)) = 𝟙 C ∧
      undercategoryEdge (moving.app (op ⦋0⦌) (v 0)) ≠ undercategoryEdge (moving.app (op ⦋0⦌) (v 1)) ∧
      undercategoryEdge (movingCone.app (op ⦋0⦌) (simplicialRightConeVertex C)) ∈ S := by
  have hc : IsColimitDiagram movingCone := intervalCocone_isColimit moving
  refine ⟨hc, by rw [movingCone_apex, moving_last], ?_, ?_⟩
  · rw [moving_first, moving_last]
    intro h
    have he := congrArg (fun f : C ⟶ C ↦ f.app (op ⦋0⦌) (v 1)) h
    have hz : (SSet.const (v 0) : C ⟶ C).app (op ⦋0⦌) (v 1) = v 0 := by
      simp [SSet.const]
    rw [hz] at he
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective he)
  · apply hS.undercategory_colimit ambientInitial (smallStdSimplex 1) movingCone hc
    rw [movingCone_base]
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i
    · change undercategoryEdge (moving.app (op ⦋0⦌) (v 0)) ∈ S
      rw [moving_first]
      exact identity_mem hS ambientInitial _
    · change undercategoryEdge (moving.app (op ⦋0⦌) (v 1)) ∈ S
      rwa [moving_last]

private def idVertex : D _⦋0⦌ :=
  LeanFormalizations.Quasicategories.pointUndercategoryIdentity (v 0)

private def emptyCone : simplicialRightCone (⊥_ SSet.{1}) ⟶ D := SSet.const idVertex

/-- The identity of the base vertex is the apex of the colimit of the empty
diagram and belongs to every strongly saturated class, with no vertex hypotheses. -/
theorem empty_colimit (S : Set (C ⟶ C)) (hS : IsStronglySaturated.{1, 0} S) :
    IsColimitDiagram emptyCone ∧ (SSet.const (v 0) : C ⟶ C) ∈ S := by
  have hc : IsColimitDiagram emptyCone := by
    apply (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{1})) _).2
    change LeanFormalizations.Quasicategories.IsInitial D (SSet.yonedaEquiv
      (LeanFormalizations.Quasicategories.simplicialJoinInr (⊥_ SSet.{1}) P ≫
        (SSet.const idVertex : join (⊥_ SSet.{1}) P ⟶ D)))
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
    exact LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity _
  refine ⟨hc, ?_⟩
  have h := hS.undercategory_colimit ambientInitial (K := ⊥_ SSet.{1}) smallInitial emptyCone hc
    (fun x ↦ (emptySimplex x).elim)
  have hv : emptyCone.app (op ⦋0⦌) (simplicialRightConeVertex (⊥_ SSet.{1})) = idVertex := by
    simp [emptyCone, SSet.const]
  rw [hv, undercategoryEdge, simplicialUndercategoryVertexEquiv_apply_val,
    simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply] at h
  change (joinStd 0 0).inv ≫ (LeanFormalizations.Quasicategories.pointUndercategoryIdentity (v 0)).right ∈ S at h
  rw [pointUndercategoryIdentity_right] at h
  change (joinStd 0 0).inv ≫ (SSet.const (v 0) : join P P ⟶ C) ∈ S at h
  simpa only [SSet.comp_const] using h

end

end HigherToposTheory.Examples.StronglySaturatedUndercategories
