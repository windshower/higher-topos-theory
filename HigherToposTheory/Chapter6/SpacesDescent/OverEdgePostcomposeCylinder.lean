module

import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

open HomotopicalAlgebra
open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "I" => (Δ[1] : SSet.{u})
local notation "P" => (Δ[0] : SSet.{u})

private def arrowsOfOverEdge {A C : SSet.{u}} {e : I ⟶ C}
    (k : A ⟶ simplicialOvercategory e) : A ⊗ I ⟶ (ihom I).obj C :=
  curry ((β_ I (A ⊗ I)).hom ≫ fatJoinCylinderComparison A I ≫
    (simplicialOvercategoryHomEquiv e A k).val)

private theorem arrowsOfOverEdge_over {A C : SSet.{u}} {e : I ⟶ C}
    (k : A ⟶ simplicialOvercategory e) :
    arrowsOfOverEdge k ≫ arrowEndpoint C 1 = snd A I ≫ e := by
  rw [arrowsOfOverEdge, curry_arrowEndpoint]
  have h : leftCylinderEndpoint 1 (A ⊗ I) ≫ (β_ I (A ⊗ I)).hom = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, leftCylinderEndpoint, SSet.ι₁, lift_snd, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, leftCylinderEndpoint, SSet.ι₁, lift_fst, lift_snd]
  rw [← Category.assoc, h, ι₁_fatJoinCylinderComparison_assoc,
    (simplicialOvercategoryHomEquiv e A k).property]

private theorem arrowsOfOverEdge_face {A C : SSet.{u}} {e : I ⟶ C}
    (k : A ⟶ simplicialOvercategory e) (i : Fin 2)
    (δ : P ⟶ I) (hδ : δ = SSet.const (stdSimplex.obj₀Equiv.symm i))
    (h : δ ≫ e = edgeEndpointPoint e i) :
    IntervalCorrespondence.intervalFace A i ≫ arrowsOfOverEdge k =
      (k ≫ simplicialOvercategoryRestrict δ h) ≫
        overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e i) ≫ pullback.fst _ _ := by
  let p := edgeEndpointPoint e i
  apply uncurry_injective
  rw [uncurry_natural_left, arrowsOfOverEdge, uncurry_curry]
  have hR := fatOvercategoryFixedTargetIso_hom_fst p
    ((k ≫ simplicialOvercategoryRestrict δ h) ≫ fatOvercategoryComparison p)
  rw [fatOvercategoryHomEquiv_comparison, simplicialOvercategoryHomEquiv_restrict] at hR
  simp only [Category.assoc, fatJoinCylinder_comparison_assoc] at hR
  simp only [overcategoryToFixedTargetArrowFiber, Category.assoc]
  rw [hR]
  have hcoord :
      I ◁ IntervalCorrespondence.intervalFace A i ≫ (β_ I (A ⊗ I)).hom =
      lift (lift (snd I A) (stdSimplex.isTerminalObj₀.from (I ⊗ A))) (fst I A) ≫
        ((𝟙 A ⊗ₘ δ) ▷ I) := by
    rw [hδ]
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    · simp
  rw [← Category.assoc, hcoord]
  simp only [Category.assoc, fatJoinCylinderComparison_naturality_assoc]

private theorem arrowsOfOverEdge_source_const {A C : SSet.{u}} {e : I ⟶ C}
    (k : A ⟶ simplicialOvercategory e) (x : A _⦋0⦌) :
    ∃ y : C _⦋0⦌, IntervalCorrespondence.intervalEdge x ≫ arrowsOfOverEdge k ≫
      arrowEndpoint C 0 = SSet.const y := by
  rw [arrowsOfOverEdge, curry_arrowEndpoint]
  have h : leftCylinderEndpoint 0 (A ⊗ I) ≫ (β_ I (A ⊗ I)).hom = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, leftCylinderEndpoint, SSet.ι₀, lift_snd, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, leftCylinderEndpoint, SSet.ι₀, lift_fst, lift_snd]
  rw [← Category.assoc (leftCylinderEndpoint 0 _), h, ι₀_fatJoinCylinderComparison_assoc,
    ← Category.assoc, lift_fst]
  exact ⟨_, SSet.const_comp _ _⟩

/-- A coherent cone on the original edge gives the associated left cylinder
in the arrow correspondence, with the specified actual endpoint comparisons. -/
theorem isAssociatedLeft_rechart_of_overEdge {A B C : SSet.{u}} [C.Quasicategory]
    (e : I ⟶ C) (k : A ⟶ simplicialOvercategory e)
    (a : A ⟶ simplicialOvercategory (edgeEndpointPoint e 0))
    (b : B ⟶ simplicialOvercategory (edgeEndpointPoint e 1))
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    (f : A ⟶ B)
    (hs : k ≫ overEdgeToSource e = a)
    (ht : k ≫ overEdgeToTarget e = f ≫ b) :
    ((slicePullbackCorrespondence e).rechart a b ha hb).IsAssociatedLeft f := by
  let p := arrowEndpoint C 1
  let M := slicePullbackCorrespondence e
  let N := M.rechart a b ha hb
  let H : A ⊗ I ⟶ pullback p e :=
    pullback.lift (arrowsOfOverEdge k) (snd A I) (arrowsOfOverEdge_over k)
  have hface (i : Fin 2) (δ : P ⟶ I) (hδ : δ = SSet.const (stdSimplex.obj₀Equiv.symm i))
      (h : δ ≫ e = edgeEndpointPoint e i) :
      IntervalCorrespondence.intervalFace A i ≫ H =
        (k ≫ simplicialOvercategoryRestrict δ h) ≫
          overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e i) ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫ pullback.fst _ _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, arrowsOfOverEdge_face k i δ hδ h]
      simp only [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        Iso.inv_hom_id_assoc]
      rfl
    · rw [Category.assoc, pullback.lift_snd, lift_snd]
      simp only [Category.assoc, pullback.condition, SSet.comp_const]
  have hδ₀ : stdSimplex.δ (1 : Fin 2) = (SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ I) := by
    exact stdSimplex.δ_one_eq_const
  have hδ₁ : stdSimplex.δ (0 : Fin 2) = (SSet.const (stdSimplex.obj₀Equiv.symm 1) : P ⟶ I) := by
    exact stdSimplex.δ_zero_eq_const
  refine ⟨⟨H, pullback.lift_snd _ _ _, ?_, ?_⟩, fun x => ?_⟩
  · have h₀ := hface 0 _ hδ₀ (edgeVertex_δ_one e)
    change _ = a ≫ M.source ≫ pullback.fst _ _
    change _ = (k ≫ overEdgeToSource e) ≫ _ at h₀
    simpa only [hs, M, slicePullbackCorrespondence, Category.assoc] using h₀
  · have h₁ := hface 1 _ hδ₁ (edgeVertex_δ_zero e)
    change _ = f ≫ (b ≫ M.target) ≫ pullback.fst _ _
    change _ = (k ≫ overEdgeToTarget e) ≫ _ at h₁
    simpa only [ht, M, slicePullbackCorrespondence, Category.assoc] using h₁
  · apply HigherToposTheory.isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p e)
    rw [Category.assoc, pullback.lift_fst]
    obtain ⟨y, hy⟩ := arrowsOfOverEdge_source_const k x
    exact isCocartesianEdge_arrowTarget_of_source_const _ y
      ((Category.assoc _ _ _).trans hy)

/-- The right mate uses the source and target comparisons of the same coherent
diagram over the given original edge. -/
theorem spaces_reindexing_mate_of_overEdge {X Y : SSet.{u}} (f : X ⟶ Y) [Fibration f]
    (e : (Δ[1] : SSet.{u+1}) ⟶ spaces.{u})
    (k : KanSliceBaseChange.nerve X ⟶ simplicialOvercategory e)
    (a : KanSliceBaseChange.nerve X ⟶ simplicialOvercategory (edgeEndpointPoint e 0))
    (b : KanSliceBaseChange.nerve Y ⟶ simplicialOvercategory (edgeEndpointPoint e 1))
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    (hs : k ≫ overEdgeToSource e = a)
    (ht : k ≫ overEdgeToTarget e = KanSliceBaseChange.nervePostcompose f ≫ b)
    (g : simplicialOvercategory (edgeEndpointPoint e 1) ⟶
      simplicialOvercategory (edgeEndpointPoint e 0))
    (hg : (slicePullbackCorrespondence e).IsAssociatedRight g) :
    AreHomotopic (KanSliceBaseChange.nervePullback f ≫ a) (b ≫ g) :=
  spaces_reindexing_mate_of_postcompose f e a b ha hb g hg
    (isAssociatedLeft_rechart_of_overEdge e k a b ha hb _ hs ht)

end
end HigherToposTheory
