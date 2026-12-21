module

import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import all HigherToposTheory.Chapter5.AdjunctionComposition
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter2.BifibrationOpposite
import all HigherToposTheory.Chapter4.RelativeColimitInvariance
import all HigherToposTheory.Chapter3.CocartesianSliceExponentials
import all HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import HigherToposTheory.Chapter6.SpacesPullbacks
import LeanFormalizations.Quasicategories.CategoricalInverses

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace IntervalCorrespondence

variable {A B C D : SSet.{u}} (M : IntervalCorrespondence C D)

/-- The same correspondence with both endpoint fibers presented by equivalent categories. -/
def rechart (a : A ⟶ C) (b : B ⟶ D)
    (ha : SSet.categoricalEquivalences a) (hb : SSet.categoricalEquivalences b) :
    IntervalCorrespondence A B where
  total := M.total
  projection := M.projection
  source := a ≫ M.source
  target := b ≫ M.target
  sourceEquivalence := SSet.categoricalEquivalences.comp_mem _ _ ha M.sourceEquivalence
  targetEquivalence := SSet.categoricalEquivalences.comp_mem _ _ hb M.targetEquivalence

private theorem Cylinder.precomp {K L : SSet.{u}} {s t : K ⟶ M.total}
    (H : M.Cylinder s t) (k : L ⟶ K) :
    ∃ H' : M.Cylinder (k ≫ s) (k ≫ t), ∀ x : L _⦋0⦌,
      intervalEdge x ≫ H'.hom = intervalEdge (k.app (Opposite.op ⦋0⦌) x) ≫ H.hom := by
  have hface (i : Fin 2) : intervalFace L i ≫ (k ▷ Δ[1]) = k ≫ intervalFace K i := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have hedge (x : L _⦋0⦌) :
      intervalEdge x ≫ (k ▷ Δ[1]) = intervalEdge (k.app (Opposite.op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  refine ⟨⟨(k ▷ Δ[1]) ≫ H.hom, ?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [Category.assoc, H.over, CartesianMonoidalCategory.whiskerRight_snd]
  · rw [← Category.assoc, hface, Category.assoc, H.atSource]
  · rw [← Category.assoc, hface, Category.assoc, H.atTarget]
  · rw [← Category.assoc, hedge]

/-- Two Cartesian cylinders with the same target give equivalent source diagrams
in the chosen presentation of the zero fiber. -/
theorem areHomotopic_of_commonTarget [C.Quasicategory]
    (hp : IsCartesianFibration M.projection) {l r : B ⟶ C} {t : B ⟶ M.total}
    (H : M.Cylinder (l ≫ M.sourceInclusion) t)
    (H' : M.Cylinder (r ≫ M.sourceInclusion) t)
    (hH : ∀ x : B _⦋0⦌, IsCartesianEdge M.projection (intervalEdge x ≫ H.hom))
    (hH' : ∀ x : B _⦋0⦌, IsCartesianEdge M.projection (intervalEdge x ≫ H'.hom)) :
    AreHomotopic l r := by
  let : (correspondenceFiber M.projection 0).Quasicategory := M.quasicategory_fiber hp 0
  have h := areHomotopic_of_cartesian_cylinders hp H.hom H'.hom H.over H'.over
    (H.atTarget.trans H'.atTarget.symm) hH hH'
  have face {v : B ⟶ C} (J : M.Cylinder (v ≫ M.sourceInclusion) t) :
      pullback.lift (intervalFace B 0 ≫ J.hom) (stdSimplex.isTerminalObj₀.from B)
        (by rw [Category.assoc, J.over, CartesianMonoidalCategory.lift_snd]
            exact (SSet.comp_const _ _).symm) = v ≫ M.source := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, J.atSource, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [face H, face H'] at h
  obtain ⟨s, hs, _⟩ :=
    (SSet.categoricalEquivalences_iff_exists_inverse M.source).1 M.sourceEquivalence
  have hinv := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs
  have hl : AreHomotopic (l ≫ M.source ≫ s) l := by
    simpa only [Category.comp_id] using hinv.comp_left l
  have hr : AreHomotopic (r ≫ M.source ≫ s) r := by
    simpa only [Category.comp_id] using hinv.comp_left r
  exact hl.symm.trans ((by simpa only [Category.assoc] using h.comp_right s :
    AreHomotopic (l ≫ M.source ≫ s) (r ≫ M.source ≫ s)).trans hr)

/-- Identifies right-associated functors across the two chosen endpoint equivalences. -/
theorem areHomotopic_rechart_right [C.Quasicategory]
    (hp : IsCartesianFibration M.projection) {a : A ⟶ C} {b : B ⟶ D}
    (ha : SSet.categoricalEquivalences a) (hb : SSet.categoricalEquivalences b)
    {g : D ⟶ C} {g' : B ⟶ A} (hg : M.IsAssociatedRight g)
    (hg' : (M.rechart a b ha hb).IsAssociatedRight g') :
    AreHomotopic (g' ≫ a) (b ≫ g) := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨G', hG'⟩ := hg'
  obtain ⟨H, hH⟩ := G.precomp M b
  let first : M.Cylinder ((g' ≫ a) ≫ M.sourceInclusion) (b ≫ M.targetInclusion) :=
    ⟨G'.hom, G'.over, by
      rw [G'.atSource]
      change g' ≫ (a ≫ M.source) ≫ _ = (g' ≫ a) ≫ M.source ≫ _
      simp only [Category.assoc]
      rfl, by
      rw [G'.atTarget]
      exact Category.assoc _ _ _⟩
  let second : M.Cylinder ((b ≫ g) ≫ M.sourceInclusion) (b ≫ M.targetInclusion) :=
    ⟨H.hom, H.over, by simpa only [Category.assoc] using H.atSource, H.atTarget⟩
  apply M.areHomotopic_of_commonTarget hp first second hG'
  intro x
  change IsCartesianEdge M.projection (intervalEdge x ≫ H.hom)
  rw [hH x]
  exact hG _

/-- Right adjoints to the same coherent left adjoint are equivalent. -/
theorem rightAdjoints_areHomotopic [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} {g h : B ⟶ A}
    (hg : IsQuasicategoryLeftAdjoint f g) (hh : IsQuasicategoryLeftAdjoint f h) :
    AreHomotopic g h := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : A.op.op.Quasicategory := quasicategory_op
  obtain ⟨G, hGleft, hGright⟩ := hg.op
  obtain ⟨H, hHleft, hHright⟩ := hh.op
  have hOther := (isAssociatedLeft_iff_of_commonRight G.toIntervalCorrespondence
    H.toIntervalCorrespondence _ _ G.cartesian H.cartesian hGright hHright).1 hGleft
  have hopen := H.op.toIntervalCorrespondence.areHomotopic_of_isAssociatedRight
    H.op.cartesian hOther.op_isAssociatedRight hHleft.op_isAssociatedRight
  let e := SSet.opFunctorCompOpFunctorIso.{u}
  have h₁ := e.hom.naturality g
  have h₂ := e.hom.naturality h
  change SSet.opFunctor.map (SSet.opFunctor.map g) ≫ e.hom.app A = e.hom.app B ≫ g at h₁
  change SSet.opFunctor.map (SSet.opFunctor.map h) ≫ e.hom.app A = e.hom.app B ≫ h at h₂
  have hm := hopen.comp_right (e.hom.app A)
  rw [h₁, h₂] at hm
  simpa only [← Category.assoc, e.inv_hom_id_app, Category.id_comp] using
    hm.comp_left (e.inv.app B)

/-- The mate of an actual left-associated comparison in the recharted
correspondence compares the checked right adjoint with the original reindexing. -/
theorem areHomotopic_rechart_mate [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (hp : IsCartesianFibration M.projection) (hc : IsCocartesianFibration M.projection)
    {a : A ⟶ C} {b : B ⟶ D}
    (ha : SSet.categoricalEquivalences a) (hb : SSet.categoricalEquivalences b)
    {f : A ⟶ B} {g : D ⟶ C} {g' : B ⟶ A} (hg : M.IsAssociatedRight g)
    (hf : (M.rechart a b ha hb).IsAssociatedLeft f)
    (hAdj : IsQuasicategoryLeftAdjoint f g') :
    AreHomotopic (g' ≫ a) (b ≫ g) := by
  let N := M.rechart a b ha hb
  have hN : IsCartesianFibration N.projection := hp
  let : InnerFibration N.projection := hN.innerFibration
  obtain ⟨r, hr⟩ := N.exists_isAssociatedRight hN
  have hAdj' : IsQuasicategoryLeftAdjoint f r :=
    ⟨{ toIntervalCorrespondence := N
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hN
       cocartesian := hc }, hf, hr⟩
  exact ((rightAdjoints_areHomotopic hAdj hAdj').comp_right a).trans
    (M.areHomotopic_rechart_right hp ha hb hg hr)

end IntervalCorrespondence

/-- Postcomposition squares whose domain side is constant are coCartesian
for the actual target projection of the arrow simplicial set. -/
theorem isCocartesianEdge_arrowTarget_of_source_const {C : SSet.{u}} [C.Quasicategory]
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C) (x : C _⦋0⦌)
    (hx : F ≫ arrowEndpoint C 0 = SSet.const x) :
    IsCocartesianEdge (arrowEndpoint C 1) F := by
  let : C.op.Quasicategory := quasicategory_op
  let k := lift (arrowEndpoint C 1) (arrowEndpoint C 0)
  have h := ((isBifibration_iff_bifibrationOp k).1
    (isBifibration_arrowEndpoint C)).isCartesianEdge_snd_iff (opEdgeMap F)
  have ht : bifibrationOp k ≫ snd C.op C.op = opFunctor.map (arrowEndpoint C 1) := by
    rw [bifibrationOp_snd]
    exact congrArg opFunctor.map (CartesianMonoidalCategory.lift_fst _ _)
  have hs : bifibrationOp k ≫ fst C.op C.op = opFunctor.map (arrowEndpoint C 0) := by
    rw [bifibrationOp_fst]
    exact congrArg opFunctor.map (CartesianMonoidalCategory.lift_snd _ _)
  have h' : IsCartesianEdge (bifibrationOp k ≫ snd C.op C.op) (opEdgeMap F) ↔
      IsIso (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (opEdgeMap F ≫ bifibrationOp k ≫ fst C.op C.op)))) := h
  rw [ht, hs, ← opEdgeMap_comp, hx] at h'
  apply h'.2
  rw [CocartesianSliceExponentials.opEdgeMap_const]
  exact ColimitTransformation.isIso_homMk_const _ _ rfl

open IntervalCorrespondence in
/-- The mate for a specified original edge and a postcomposition cylinder
in the actual arrow correspondence. Both endpoint comparisons are used. -/
theorem spaces_reindexing_mate_of_postcompose {X Y : SSet.{u}} (f : X ⟶ Y) [Fibration f]
    (e : (Δ[1] : SSet.{u+1}) ⟶ spaces.{u})
    (a : KanSliceBaseChange.nerve X ⟶ simplicialOvercategory (edgeEndpointPoint e 0))
    (b : KanSliceBaseChange.nerve Y ⟶ simplicialOvercategory (edgeEndpointPoint e 1))
    (ha : SSet.categoricalEquivalences a) (hb : SSet.categoricalEquivalences b)
    (g : simplicialOvercategory (edgeEndpointPoint e 1) ⟶
      simplicialOvercategory (edgeEndpointPoint e 0))
    (hg : (slicePullbackCorrespondence e).IsAssociatedRight g)
    (hf : ((slicePullbackCorrespondence e).rechart a b ha hb).IsAssociatedLeft
      (KanSliceBaseChange.nervePostcompose f)) :
    AreHomotopic (KanSliceBaseChange.nervePullback f ≫ a) (b ≫ g) := by
  let : (simplicialOvercategory (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let M := slicePullbackCorrespondence e
  have hp : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) spaces_arrowTarget_isCartesianFibration
  have hco : IsCocartesianFibration M.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCocartesianFibration_arrowEndpoint_one spaces)
  exact M.areHomotopic_rechart_mate hp hco ha hb hg hf
    (KanSliceBaseChange.nervePostcompose_isLeftAdjoint f)


end
end HigherToposTheory
