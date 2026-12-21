module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.RawEdgeCone
import all HigherToposTheory.Chapter2.PointBaseStraightening
import all LeanFormalizations.Quasicategories.RightMappingRealizationProjection

open CategoryTheory EnrichedCategory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingRealization
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

namespace RawConeMaximum

universe u

noncomputable section

private abbrev R := HigherToposTheory.coherentRealization.{u}
private abbrev V := HigherToposTheory.coherentRealizationObjectsIso.{u}
private abbrev E := HigherToposTheory.coherentRealizationStdSimplexIso.{u}
private abbrev I0 := (Δ[0] : SSet.{u})
private abbrev Th (n : ℕ) := cosimplicialThickening.{u}.obj ⦋n⦌

private abbrev stdCone (r : ℕ) := rightMappingCone (Δ[r] : SSet.{u})

private abbrev coneGen (r : ℕ) : (Δ[r + 1] : SSet.{u}) ⟶ stdCone.{u} r :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso r 0).inv ≫ pushout.inl _ _

private abbrev coneLeg (r : ℕ) : Th.{u} (r + 1) ⟶ R.obj (stdCone.{u} r) :=
  RightMappingWeightPushout.coneLeg E r

private abbrev start (r : ℕ) : Th.{u} (r + 1) := MixedPathQuotient.pt (0 : Fin (r + 1))
private abbrev tip (r : ℕ) : Th.{u} (r + 1) := MixedPathQuotient.tip r

private abbrev legHom (r : ℕ) :=
  homMap (coneLeg.{u} r) (CoherentWeight.coneLeg_obj_pt V E (0 : Fin (r + 1)))
    (CoherentWeight.coneLeg_obj_tip V E r)

/-- On the full path of a standard right-mapping probe, select the greatest
source vertex occurring in the path. -/
abbrev maximum (r : ℕ) : (start.{u} r ⟶[SSet.{u}] tip.{u} r) ⟶ (Δ[r] : SSet.{u}) :=
  MixedPathQuotient.chain (0 : Fin (r + 1)) ≫ subdivisionLastVertex.app ⦋r⦌

private theorem epi_legHom (r : ℕ) : Epi (legHom.{u} r) := by
  have h := rightMappingCoherentWeightIso_mixed V E coherentRightMapping_preserves (0 : Fin (r + 1))
  let q := (rightMappingCoherentWeightIso V E coherentRightMapping_preserves).hom.app ⦋r⦌
  have hq : legHom r ≫ q = MixedPathQuotient.toQuotient (0 : Fin (r + 1)) := h
  have : Epi (legHom r ≫ q) := hq.symm ▸
    (inferInstance : Epi (MixedPathQuotient.toQuotient (0 : Fin (r + 1))))
  have : IsIso q := by dsimp only [q]; infer_instance
  have e := Category.assoc (legHom r) q (inv q)
  exact (e.trans ((congrArg (legHom r ≫ ·) (IsIso.hom_inv_id q)).trans
    (Category.comp_id _))) ▸ epi_comp (legHom r ≫ q) (inv q)

set_option backward.isDefEq.respectTransparency false in
private theorem pointBaseComparison_simplex (r : ℕ) :
    (rightMappingRealizationStdSimplexIso R V).inv.app ⦋r⦌ ≫
      pointBaseStraighteningComparison (Δ[r] : SSet.{u}) = 𝟙 _ := by
  let X := (Δ[r] : SSet.{u})
  let x := pointBaseSource X
  let y := pointBaseTarget X
  let α := pointBaseRightMappingInclusion X
  have h := rightMappingComparison_generator R V x y (SSet.yonedaEquiv α)
  have hId :
      (rightMappingSpaceSimplexEquiv ⦋r⦌ x y (SSet.yonedaEquiv α)).val = 𝟙 (stdCone r) := by
    change (rightMappingSpaceConeEquiv X x y (SSet.yonedaEquiv.symm (SSet.yonedaEquiv α))).val = _
    rw [Equiv.symm_apply_apply]
    exact pointBaseRightMappingInclusion_markedCone X
  change (rightMappingRealizationStdSimplexIso R V).inv.app ⦋r⦌ ≫
    ((LeanFormalizations.Quasicategories.rightMappingRealization R V).map α ≫ rightMappingComparison R V x y) = _
  exact (congrArg (fun u ↦ (rightMappingRealizationStdSimplexIso R V).inv.app ⦋r⦌ ≫
    (LeanFormalizations.Quasicategories.rightMappingRealization R V).map u ≫ rightMappingComparison R V x y)
    (Equiv.symm_apply_apply SSet.yonedaEquiv α).symm).trans
    (h.trans (realizedHomMap_id R V hId (by rw [hId]; rfl) (by rw [hId]; rfl)))

set_option backward.isDefEq.respectTransparency false in
private theorem coneLeg_label {r : ℕ} {D : SmallSimplicialCategory.{u}}
    (t : (Δ[r + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (M : stdCone.{u} r ⟶ simplicialNerveFunctor.obj D) (h : coneGen r ≫ M = t) :
    SSet.yonedaEquiv t = coneLeg r ≫ (coherentRealizationAdjunction.homEquiv _ _).symm M := by
  let F := (coherentRealizationAdjunction.homEquiv _ _).symm M
  have hh := coherentRealizationAdjunction_generator F (coneGen r)
  have hM : coherentRealizationAdjunction.homEquiv _ _ F = M :=
    (coherentRealizationAdjunction.homEquiv _ _).apply_symm_apply M
  rw [hM, ← SSet.yonedaEquiv_comp, h] at hh
  change SSet.yonedaEquiv t = _ at hh
  change SSet.yonedaEquiv t = RightMappingWeightPushout.coneLeg E r ≫ F
  have hE : E.inv.app ⦋r+1⦌ = (coherentRealizationStdSimplexIso.{u}.app ⦋r+1⦌).inv := rfl
  simpa only [coneGen, RightMappingWeightPushout.coneLeg, CategoryTheory.Functor.map_comp,
    Category.assoc, hE] using hh

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A labelled standard cone probe is determined by its actual full path.
In arbitrary degree, the label used by the Book's point-base comparison
is the maximum source vertex in that path. -/
theorem coneGen_label {r : ℕ} {D : SmallSimplicialCategory.{u}}
    (a b : D) (f : (Δ[r] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b)) :
    let T := SSet.yonedaEquiv (coneGen r ≫ RawEdgeCone.coneLabel a b f)
    ∃ (ha : T.obj (start r) = a) (hb : T.obj (tip r) = b),
      homMap T ha hb = maximum r ≫ f := by
  let M := RawEdgeCone.coneLabelMarked a b f
  let H := RawEdgeCone.coneLabel a b f
  let T := SSet.yonedaEquiv (coneGen r ≫ H)
  have hT : T = coneLeg r ≫ M.val := by
    have h := coneLeg_label _ H rfl
    exact h.trans (congrArg (coneLeg r ≫ ·) (Equiv.symm_apply_apply _ M.val))
  let ha := CoherentWeight.coneLeg_obj_pt V E (0 : Fin (r + 1))
  let hb := CoherentWeight.coneLeg_obj_tip V E r
  let ha' : T.obj (start r) = a :=
    (congrArg (fun F : Th (r+1) ⟶ D ↦ F.obj (start r)) hT).trans
      ((congrArg M.val.obj ha).trans M.prop.1)
  let hb' : T.obj (tip r) = b :=
    (congrArg (fun F : Th (r+1) ⟶ D ↦ F.obj (tip r)) hT).trans
      ((congrArg M.val.obj hb).trans M.prop.2)
  refine ⟨ha', hb', ?_⟩
  have hM : pointBaseStraighteningComparison (Δ[r] : SSet.{u}) ≫ homMap M.val M.prop.1 M.prop.2 =
      RawEdgeCone.maxProjection.app (Δ[r] : SSet.{u}) ≫ f :=
    (pointBaseMarkedFunctorEquiv _ a b).apply_symm_apply _
  have hproj : (rightMappingRealizationStdSimplexIso R V).inv.app ⦋r⦌ ≫
      RawEdgeCone.maxProjection.app (Δ[r] : SSet.{u}) =
      (rightMappingCoherentWeightProjection V E coherentRightMapping_preserves).app ⦋r⦌ := by
    have hh := rightMappingRealizationProjection_generator V E coherentRightMapping_preserves
      (𝟙 (Δ[r] : SSet.{u}))
    change _ ≫ _ ≫ _ = _ at hh
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hh
    exact hh
  calc
    homMap T ha' hb' = legHom r ≫ homMap M.val M.prop.1 M.prop.2 :=
      (homMap_comp hT.symm ha hb M.prop.1 M.prop.2 ha' hb').symm
    _ = legHom r ≫ ((rightMappingRealizationStdSimplexIso R V).inv.app ⦋r⦌ ≫
          pointBaseStraighteningComparison (Δ[r] : SSet.{u})) ≫ homMap M.val M.prop.1 M.prop.2 := by
      have h := congrArg (fun k ↦ legHom r ≫ k ≫ homMap M.val M.prop.1 M.prop.2)
        (pointBaseComparison_simplex.{u} r)
      exact (h.trans (congrArg (legHom r ≫ ·) (Category.id_comp _))).symm
    _ = legHom r ≫ (rightMappingRealizationStdSimplexIso R V).inv.app ⦋r⦌ ≫
          (pointBaseStraighteningComparison (Δ[r] : SSet.{u}) ≫ homMap M.val M.prop.1 M.prop.2) :=
      congrArg (legHom r ≫ ·) (Category.assoc _ _ _)
    _ = legHom r ≫ ((rightMappingRealizationStdSimplexIso R V).inv.app ⦋r⦌ ≫
          RawEdgeCone.maxProjection.app (Δ[r] : SSet.{u})) ≫ f :=
      (congrArg (fun k ↦ legHom r ≫ (rightMappingRealizationStdSimplexIso R V).inv.app ⦋r⦌ ≫ k)
        hM).trans (congrArg (legHom r ≫ ·) (Category.assoc _ _ _).symm)
    _ = maximum r ≫ f :=
      (congrArg (fun k ↦ legHom r ≫ k ≫ f) hproj).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f) (rightMappingCoherentWeightProjection_mixed V E
          coherentRightMapping_preserves (0 : Fin (r + 1)))))


private theorem coneGen_source (r : ℕ) :
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋r⦌ ⦋0⦌) ≫ coneGen r =
      stdSimplex.isTerminalObj₀.from (Δ[r] : SSet.{u}) ≫ rightMappingConeSource (Δ[r] : SSet.{u}) := by
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc, pushout.condition]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Constant-source probes can be compared on the single longest Hom
since the selected path chart maps epimorphically to the actual weight. -/
theorem coneGen_label_unique {r : ℕ} {D : SmallSimplicialCategory.{u}}
    (a b : D) (f : (Δ[r] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b))
    (t : (Δ[r+1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    (hBase : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋r⦌ ⦋0⦌) ≫ t =
      stdSimplex.isTerminalObj₀.from (Δ[r] : SSet.{u}) ≫
        (SSet.const ((coherentNerveVertexEquiv D).symm a) : I0 ⟶ _))
    (ha : (SSet.yonedaEquiv t).obj (start r) = a)
    (hb : (SSet.yonedaEquiv t).obj (tip r) = b)
    (hLabel : homMap (SSet.yonedaEquiv t) ha hb = maximum r ≫ f) :
    t = coneGen r ≫ RawEdgeCone.coneLabel a b f := by
  let J := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} r 0
  let M : stdCone r ⟶ simplicialNerveFunctor.obj D :=
    pushout.desc (J.hom ≫ t) (SSet.const ((coherentNerveVertexEquiv D).symm a)) (by
      rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, hBase])
  have hM : coneGen r ≫ M = t := by
    rw [coneGen, Category.assoc, pushout.inl_desc, Iso.inv_hom_id_assoc]
  let F := (coherentRealizationAdjunction.homEquiv _ _).symm M
  have hF := coneLeg_label t M hM
  let hx : (coneLeg r).obj (start r) = vertex R V (pointBaseSource (Δ[r] : SSet.{u})) :=
    CoherentWeight.coneLeg_obj_pt V E 0
  let hy : (coneLeg r).obj (tip r) = vertex R V (pointBaseTarget (Δ[r] : SSet.{u})) :=
    CoherentWeight.coneLeg_obj_tip V E r
  let fa : F.obj (vertex R V (pointBaseSource (Δ[r] : SSet.{u}))) = a :=
    (congrArg F.obj hx).symm.trans
      ((congrArg (fun G : Th (r+1) ⟶ D ↦ G.obj (start r)) hF).symm.trans ha)
  let fb : F.obj (vertex R V (pointBaseTarget (Δ[r] : SSet.{u}))) = b :=
    (congrArg F.obj hy).symm.trans
      ((congrArg (fun G : Th (r+1) ⟶ D ↦ G.obj (tip r)) hF).symm.trans hb)
  let N : MarkedEnrichedFunctor (vertex R V (pointBaseSource (Δ[r] : SSet.{u})))
      (vertex R V (pointBaseTarget (Δ[r] : SSet.{u}))) a b := ⟨F, fa, fb⟩
  let N' := RawEdgeCone.coneLabelMarked a b f
  obtain ⟨ha', hb', hLabel'⟩ := coneGen_label a b f
  let t' := coneGen r ≫ RawEdgeCone.coneLabel a b f
  have hF' : SSet.yonedaEquiv t' = coneLeg r ≫ N'.val := by
    have h := coneLeg_label t' (RawEdgeCone.coneLabel a b f) rfl
    exact h.trans (congrArg (coneLeg r ≫ ·) (Equiv.symm_apply_apply _ N'.val))
  have hN : N = N' := by
    apply (pointBaseMarkedFunctorEquiv _ _ _).injective
    rw [pointBaseMarkedFunctorEquiv_apply, pointBaseMarkedFunctorEquiv_apply]
    let := epi_legHom.{u} r
    have eqN : homMap (SSet.yonedaEquiv t) ha hb = legHom r ≫ homMap N.val N.prop.1 N.prop.2 :=
      (homMap_comp hF.symm hx hy fa fb ha hb).symm
    have eqN' : homMap (SSet.yonedaEquiv t') ha' hb' =
        legHom r ≫ homMap N'.val N'.prop.1 N'.prop.2 :=
      (homMap_comp hF'.symm hx hy N'.prop.1 N'.prop.2 ha' hb').symm
    have eq : homMap N.val N.prop.1 N.prop.2 = homMap N'.val N'.prop.1 N'.prop.2 :=
      (cancel_epi (legHom r)).1 (eqN.symm.trans (hLabel.trans (hLabel'.symm.trans eqN')))
    rw [eq]
  have hm : M = RawEdgeCone.coneLabel a b f := by
    rw [← (coherentRealizationAdjunction.homEquiv _ _).apply_symm_apply M]
    exact congrArg (fun G : MarkedEnrichedFunctor _ _ a b ↦
      coherentRealizationAdjunction.homEquiv _ _ G.val) hN
  exact hM.symm.trans (congrArg (coneGen r ≫ ·) hm)

end

end RawConeMaximum
