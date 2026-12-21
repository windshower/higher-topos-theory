module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinShape
import all HigherToposTheory.Chapter5.RawCoherentBoundary.RightConeGeneratorExt
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedChartComputations
import all HigherToposTheory.Chapter5.RawCoherentBoundary.RawFillerComparisons

open CategoryTheory EnrichedCategory Limits Opposite SSet
open HigherToposTheory hiding simplicialJoinBifunctor simplicialJoinStdIso simplicialJoinStdIso_inr
open HigherToposTheory.CoherentBoundary HigherToposTheory.CoherentBoundaryAttachment
open HigherToposTheory.CoherentNerveBoundaryFillers HigherToposTheory.CoherentBoundaryHomotopy
open LeanFormalizations.Quasicategories hiding splice
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial CategoryTheory.Prod

namespace BoundedJoinRawLabels

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open BoundedJoinLayout BoundedJoinCells BoundedJoinCommonCone BoundedJoinGeometry BoundedJoinSplice
open BoundedJoinSection BoundedChartComputations RawFillerComparisons

private abbrev N (D : SmallSimplicialCategory.{u}) := simplicialNerveFunctor.obj D
private abbrev T (m : ℕ) := cosimplicialThickening.{u}.obj ⦋m+1⦌
private abbrev L (m : ℕ) := BoundedJoinCommonCone.L.{u} m
private abbrev B (m : ℕ) := BoundedJoinCommonCone.B.{u} m
private abbrev tp := stdSimplex.isTerminalObj₀.{u}

private abbrev first {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D) := RawCylinderTransfer.firstObj f₀
private abbrev last {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D) := RawCylinderTransfer.lastObj f₀

private theorem filler_first {m : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D} (f : NerveFillers f₀) :
    (SSet.yonedaEquiv f.val).obj (⟨⊥⟩ : T m) = first f₀ := filler_vertex f 0

private theorem filler_last {m : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D} (f : NerveFillers f₀) :
    (SSet.yonedaEquiv f.val).obj (⟨⊤⟩ : T m) = last f₀ := filler_vertex f (Fin.last (m+1))

private theorem constant_chart {m d : ℕ} (A : BoundedCoordinateChart.Chart.{u} d (m+1))
    (k : Vertices.{u} m) (h : ∀ v, A.color v = k) :
    BoundedCoordinateChart.functor A =
      (SSet.const (X := Δ[d]) ((coherentNerveVertexEquiv (T m)).symm ⟨k⟩)).app
        (op ⦋d⦌) (SSet.yonedaEquiv (𝟙 (Δ[d] : SSet.{u}))) := by
  let V := (coherentNerveVertexEquiv (T m)).symm ⟨k⟩
  let K : cosimplicialThickening.obj ⦋d⦌ ⟶ T m :=
    (N (T m)).map ((⦋d⦌ : SimplexCategory).const ⦋0⦌ 0).op V
  change BoundedCoordinateChart.functor A = K
  have hV : V.obj ⟨ULift.up 0⟩ = (⟨k⟩ : T m) := by
    rw [← coherentNerveVertexEquiv_eval]
    exact Equiv.apply_symm_apply _ _
  have hK (v : cosimplicialThickening.{u}.obj ⦋d⦌) : K.obj v = (⟨k⟩ : T m) := hV
  refine EnrichedFunctor.ext SSet
    (fun v ↦ (congrArg SimplicialThickening.mk (h v.as)).trans (hK v).symm) ?_
  intro x y
  apply SSet.hom_ext
  intro q
  apply ConcreteCategory.hom_ext
  intro p
  have he : K.obj x = K.obj y := (hK x).trans (hK y).symm
  have hsub : Subsingleton ((K.obj x ⟶[SSet.{u}] K.obj y).obj q) := by
    rw [he]
    let : Subsingleton (SimplicialThickening.Path (K.obj y).as (K.obj y).as) :=
      SimplicialThickening.Path.subsingleton_of_forall_not_lt (fun v hv ↦ not_lt_of_ge hv.le)
    exact ⟨fun a b ↦ nerve.ext_of_isThin (C := SimplicialThickening.Path (K.obj y).as (K.obj y).as)
      (funext fun _ ↦ Subsingleton.elim _ _)⟩
  exact hsub.elim _ _

private abbrev universal₀ (m : ℕ) : (layout.{u} m : SSet.{u}) ⟶ N (T m) :=
  layoutToBounded m ≫ BoundedJoinLabel.toCoherentNerve m

private theorem base_universal₀ (m : ℕ) :
    baseIn (layout.{u} m) (pureVirtual_le_layout m) ≫ universal₀ m =
      SSet.const ((coherentNerveVertexEquiv (T m)).symm ⟨⊥⟩) := by
  rw [← Category.assoc, BoundedJoinShape.layout_base]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  exact constant_chart _ ⊥ (fun _ ↦ rfl)

private def universal (m : ℕ) : L.{u} m ⟶ N (T m) :=
  pushout.desc (universal₀ m) (SSet.const ((coherentNerveVertexEquiv (T m)).symm ⟨⊥⟩))
    (by rw [base_universal₀, SSet.comp_const])

@[reassoc]
private theorem universal_inl (m : ℕ) :
    pushout.inl (baseIn (layout.{u} m) (pureVirtual_le_layout m)) (tp.from (B.{u} m)) ≫
      universal m = universal₀ m := pushout.inl_desc ..

@[reassoc]
private theorem universal_inr (m : ℕ) :
    pushout.inr (baseIn (layout.{u} m) (pureVirtual_le_layout m)) (tp.from (B.{u} m)) ≫
      universal m = SSet.const ((coherentNerveVertexEquiv (T m)).symm ⟨⊥⟩) := pushout.inr_desc ..

def rawLabel {m : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D} (f : NerveFillers f₀) : L.{u} m ⟶ N D :=
  universal m ≫ simplicialNerveFunctor.map (SSet.yonedaEquiv f.val)

theorem rawLabel_section {m : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D} (f : NerveFillers f₀) :
    sectionMap.{u} m ≫ rawLabel f = f.val := by
  rw [sectionMap, rawLabel, Category.assoc, ← Category.assoc (pushout.inl _ _), universal,
    pushout.inl_desc]
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, section₀_label]
  rfl

theorem rawLabel_common {m : ℕ} (hm : 0 < m) {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D} (f g : NerveFillers f₀) :
    commonToLayout.{u} m ≫ rawLabel f = commonToLayout m ≫ rawLabel g := by
  apply pushout.hom_ext
  · simp only [rawLabel, commonToLayout, CollapsedJoinProjection.inl_map_assoc,
      universal_inl_assoc]
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact boundary_chart_agreement f g _
      (common_chart_takesBoundary hm x)
  · simp only [rawLabel, commonToLayout, CollapsedJoinProjection.inr_map_assoc,
      universal_inr_assoc, SSet.const_comp]
    congr 1
    apply (coherentNerveVertexEquiv D).injective
    simp [coherentNerveVertexEquiv_naturality, filler_first]

private def mixedProbe {m r : ℕ} (x : (Δ[r] : SSet.{u}) ⟶ B.{u} m) :
    (Δ[r+1] : SSet.{u}) ⟶ (BoundedJoinLabel.bounded m : SSet.{u}) :=
  (simplicialJoinStdIso r 0).inv ≫
    simplicialJoinBifunctor.map (x ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneToLayout₀ m ≫ layoutToBounded m

private theorem mixedProbe_ι {m r : ℕ} (x : (Δ[r] : SSet.{u}) ⟶ B.{u} m) :
    mixedProbe x ≫ (BoundedJoinLabel.bounded m).ι = splice x (lastPoint m) ≫ (BoundedJoinGeometry.compare m).inv := by
  simp only [mixedProbe, splice, Category.assoc, show layoutToBounded.{u} m ≫
    (BoundedJoinLabel.bounded m).ι = (layout m).ι ≫ (BoundedJoinGeometry.compare m).inv
    from Subcomplex.lift_ι ..]
  rw [← Category.assoc (coneToLayout₀ m), coneToLayout₀_ι,
    ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.comp_id, Category.id_comp]

private abbrev mixedChart {m r : ℕ} (x : (Δ[r] : SSet.{u}) ⟶ B.{u} m) :=
  BoundedJoinLabel.chart (SSet.yonedaEquiv (mixedProbe x))

private theorem mixedChart_left {m r : ℕ} (x : (Δ[r] : SSet.{u}) ⟶ B.{u} m) (i : Fin (r+1)) :
    (SSet.yonedaEquiv (mixedProbe x)).val.obj i.castSucc =
      Join.left ((SSet.yonedaEquiv x).obj i) := by
  have h := splice_chart_left x (lastPoint m) i
  rw [inl_castSucc, ← mixedProbe_ι, SSet.yonedaEquiv_comp] at h
  exact h

private theorem lastPoint_vertex (m : ℕ) :
    (SSet.yonedaEquiv (lastPoint.{u} m)) 0 = Fin.last m := by
  have h := ((stdSimplex.faceSingletonIso.{u} (Fin.last m)).hom.app (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).prop
  rw [stdSimplex.mem_face_iff] at h
  exact Finset.mem_singleton.mp (h 0)

private theorem mixedChart_tip {m r : ℕ} (x : (Δ[r] : SSet.{u}) ⟶ B.{u} m) :
    (SSet.yonedaEquiv (mixedProbe x)).val.obj (Fin.last (r+1)) =
      Join.right (ULift.up (Fin.last m)) := by
  have h := splice_chart_right x (lastPoint m) 0
  rw [inr_last, ← mixedProbe_ι, SSet.yonedaEquiv_comp, lastPoint_vertex] at h
  exact h

private theorem gen_rawLabel {m r : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D} (f : NerveFillers f₀)
    (x : (Δ[r] : SSet.{u}) ⟶ B.{u} m) :
    RawConeMaximum.coneGen r ≫ rightMappingConeMap x ≫ coneToLayout m ≫ rawLabel f =
      mixedProbe x ≫ BoundedJoinLabel.toCoherentNerve m ≫ simplicialNerveFunctor.map (SSet.yonedaEquiv f.val) := by
  simp only [RawConeMaximum.coneGen, Category.assoc, rightMappingCone_inl_map_assoc,
    coneToLayout, CollapsedJoinProjection.inl_map_assoc, rawLabel,
    universal_inl_assoc, mixedProbe]

private theorem rawLabel_source {m : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D} (f : NerveFillers f₀) :
    rightMappingConeSource (B.{u} m) ≫ coneToLayout m ≫ rawLabel f =
      SSet.const ((coherentNerveVertexEquiv D).symm (first f₀)) := by
  rw [coneToLayout, CollapsedJoinProjection.inr_map_assoc, rawLabel, ← Category.assoc,
    universal, pushout.inr_desc, SSet.const_comp]
  congr 1
  apply (coherentNerveVertexEquiv D).injective
  simp [coherentNerveVertexEquiv_naturality, filler_first]

private theorem rawLabel_probe {m r : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D} (f : NerveFillers f₀)
    (x : (Δ[r] : SSet.{u}) ⟶ B.{u} m) :
    RawConeMaximum.coneGen r ≫ rightMappingConeMap x ≫ coneToLayout m ≫ rawLabel f =
      RawConeMaximum.coneGen r ≫ RawEdgeCone.coneLabel (first f₀) (last f₀)
        (x ≫ (endpointFiller f₀ f).val) := by
  let A := mixedChart x
  let G := SSet.yonedaEquiv f.val
  let a := first f₀
  let b := last f₀
  let t := RawConeMaximum.coneGen r ≫ rightMappingConeMap x ≫ coneToLayout m ≫ rawLabel f
  have hT : SSet.yonedaEquiv t = (BoundedCoordinateChart.functor A).comp SSet G := by
    dsimp only [t]
    rw [gen_rawLabel, SSet.yonedaEquiv_comp]
    rfl
  have hcolor (v : Fin (r+1)) : A.color ⟨v.castSucc⟩ = ⊥ := by
    change BoundedJoinLabel.color _ = _
    rw [mixedChart_left]
    rfl
  have htip : A.color ⟨Fin.last (r+1)⟩ = ⊤ := by
    change BoundedJoinLabel.color _ = _
    rw [mixedChart_tip]
    rfl
  have hmarks (v : Fin (r+1)) :
      A.marks ⟨v.castSucc⟩ = interiorVertex '' (SSet.yonedaEquiv x).obj v := by
    change BoundedJoinLabel.marks _ = _
    rw [mixedChart_left]
    rfl
  have hmarkTip : A.marks ⟨Fin.last (r+1)⟩ = ∅ := by
    change BoundedJoinLabel.marks _ = _
    rw [mixedChart_tip]
    rfl
  let ha := congrArg SimplicialThickening.mk (hcolor 0)
  let hb := congrArg SimplicialThickening.mk htip
  have h₀ : (SSet.yonedaEquiv t).obj (RawConeMaximum.start r) = a := by
    rw [hT]
    exact (congrArg G.obj ha).trans (filler_first f)
  have h₁ : (SSet.yonedaEquiv t).obj (RawConeMaximum.tip r) = b := by
    rw [hT]
    exact (congrArg G.obj hb).trans (filler_last f)
  refine RawConeMaximum.coneGen_label_unique a b _ t ?_ h₀ h₁ ?_
  · dsimp only [t]
    rw [← Category.assoc (stdSimplex.map _), RawConeMaximum.coneGen_source, Category.assoc,
      rightMappingConeSource_map_assoc, rawLabel_source, SSet.comp_const]
  · have hcomp := homMap_comp hT.symm ha hb (filler_first f) (filler_last f) h₀ h₁
    refine hcomp.symm.trans ?_
    rw [terminal_hom (SSet.yonedaEquiv x) A hcolor htip hmarks hmarkTip, Equiv.symm_apply_apply,
      filler_endpoint]
    simp only [Category.assoc, homMap]

theorem rawLabel_cone {m : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D} (f : NerveFillers f₀) :
    coneToLayout m ≫ rawLabel f = RawEdgeCone.coneLabel (first f₀) (last f₀) (endpointFiller f₀ f).val := by
  let M := RawEdgeCone.coneLabel (first f₀) (last f₀) (endpointFiller f₀ f).val
  let K := coneToLayout m ≫ rawLabel f
  have hg (r : ℕ) (x : (Δ[r] : SSet.{u}) ⟶ B.{u} m) :
      RawConeMaximum.coneGen r ≫ rightMappingConeMap x ≫ K =
        RawConeMaximum.coneGen r ≫ rightMappingConeMap x ≫ M := by
    rw [RawEdgeCone.coneLabel_naturality]
    exact rawLabel_probe f x
  apply RightConeGeneratorExt.ext K M ?_ ?_ hg
  · exact (rawLabel_source f).trans (RawEdgeCone.coneLabel_marks _ _ _).1.symm
  · let x := bottomPoint.{u} m
    have h := congrArg (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ ·) (hg 0 x)
    have ht : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ RawConeMaximum.coneGen.{u} 0 =
        rightMappingConeTarget (Δ[0] : SSet.{u}) := by
      rw [RawConeMaximum.coneGen, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc]
    have ht' (P : rightMappingCone (B.{u} m) ⟶ N D) :
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫
          RawConeMaximum.coneGen 0 ≫ rightMappingConeMap x ≫ P = rightMappingConeTarget (B m) ≫ P := by
      rw [← Category.assoc (stdSimplex.map _), ht]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) (rightMappingConeTarget_map x))
    exact ((ht' K).symm.trans h).trans (ht' M)

end

end BoundedJoinRawLabels
