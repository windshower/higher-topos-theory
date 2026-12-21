module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinSplice
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinCommonCone
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedChartComputations

open CategoryTheory EnrichedCategory Limits Opposite SSet
open HigherToposTheory (simplicialCubeUpperFace simplicialCubeLowerFace cosimplicialThickening)
open CollapsedJoinProjection (inl_map)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace BoundedJoinSection

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open BoundedJoinLayout BoundedJoinGeometry BoundedJoinCommonCone BoundedJoinSplice

private abbrev Mask (m : ℕ) := BoundedJoinLabel.Mask.{u} m
private abbrev Label (m : ℕ) := BoundedJoinLabel.Label.{u} m
private abbrev delta (m : ℕ) := (Δ[m+1] : SSet.{u})
private abbrev bd (m : ℕ) : (∂Δ[m+1] : SSet.{u}) ⟶ delta.{u} m := (boundary (m+1)).ι

private def bottomPoint (m : ℕ) : (Δ[0] : SSet.{u}) ⟶ cube.{u} m :=
  SSet.const ((CategoryTheory.Functor.const (Fin 1)).obj (∅ : Mask m))

private abbrev originalJoin (m : ℕ) : delta.{u} m ⟶ ambient.{u} m :=
  splicePoint (bottomPoint m) (𝟙 (Δ[m] : SSet.{u}))

private abbrev originalNerve (m : ℕ) : delta.{u} m ⟶ nerve (Label.{u} m) :=
  originalJoin m ≫ (BoundedJoinGeometry.compare m).inv

private theorem originalNerve_zero (m : ℕ) :
    (SSet.yonedaEquiv (originalNerve.{u} m)).obj 0 = Join.left ∅ := by
  exact splicePoint_chart_zero (bottomPoint.{u} m) (𝟙 (Δ[m] : SSet.{u}))

private theorem originalNerve_succ (m : ℕ) (i : Fin (m+1)) :
    (SSet.yonedaEquiv (originalNerve.{u} m)).obj i.succ = Join.right (ULift.up i) := by
  exact splicePoint_chart_succ (bottomPoint.{u} m) (𝟙 (Δ[m] : SSet.{u})) i

private theorem originalNerve_marks (m : ℕ) (k : Fin (m+2)) :
    BoundedJoinLabel.marks ((SSet.yonedaEquiv (originalNerve.{u} m)).obj k) = ∅ := by
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · rw [originalNerve_zero]
    exact Set.image_empty _
  · rw [originalNerve_succ]
    rfl

private theorem originalNerve_color (m : ℕ) (k : Fin (m+2)) :
    BoundedJoinLabel.color ((SSet.yonedaEquiv (originalNerve.{u} m)).obj k) = ULift.up k := by
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · rw [originalNerve_zero]
    rfl
  · rw [originalNerve_succ]
    rfl

private def originalBounded (m : ℕ) : delta.{u} m ⟶ BoundedJoinLabel.bounded m :=
  SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv (originalNerve m), by
    intro v k h
    rw [originalNerve_marks] at h
    exact h.elim⟩

private theorem originalBounded_ι (m : ℕ) :
    originalBounded.{u} m ≫ (BoundedJoinLabel.bounded m).ι = originalNerve m := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, originalBounded, Equiv.apply_symm_apply]
  rfl

def section₀ (m : ℕ) : delta.{u} m ⟶ (layout.{u} m : SSet.{u}) :=
  originalBounded m ≫ (layoutBoundedIso m).inv

theorem section₀_ι (m : ℕ) : section₀.{u} m ≫ (layout m).ι = originalJoin m := by
  rw [section₀, Category.assoc, show (layoutBoundedIso m).inv ≫ (layout m).ι =
    (BoundedJoinLabel.bounded m).ι ≫ (BoundedJoinGeometry.compare m).hom from Subcomplex.lift_ι _ (by rintro d _ ⟨x,rfl⟩; exact bounded_lies_layout x),
    ← Category.assoc, originalBounded_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem chart_original (m : ℕ) :
    BoundedCoordinateChart.functor (BoundedJoinLabel.chart (SSet.yonedaEquiv (originalBounded.{u} m))) =
      𝟙 (cosimplicialThickening.{u}.obj ⦋m+1⦌) := by
  have hv : (SSet.yonedaEquiv (originalBounded m)).val =
      SSet.yonedaEquiv (originalNerve.{u} m) := by
    rw [originalBounded, Equiv.apply_symm_apply]
  have hColor : (BoundedJoinLabel.chart (SSet.yonedaEquiv (originalBounded.{u} m))).color =
      OrderHom.id := by
    apply OrderHom.ext
    funext k
    rcases k with ⟨k⟩
    change BoundedJoinLabel.color ((SSet.yonedaEquiv (originalBounded m)).val.obj k) = ULift.up k
    rw [hv, originalNerve_color]
  change BoundedChartComputations.F _ = EnrichedFunctor.id SSet (BoundedCoordinateChart.Thick.{u} (m+1))
  rw [BoundedChartComputations.chart_no_marks _ (by
    intro v
    change BoundedJoinLabel.marks ((SSet.yonedaEquiv (originalBounded m)).val.obj v.down) = ∅
    rw [hv, originalNerve_marks]), hColor]
  exact SimplicialThickening.functor_id _

theorem section₀_label (m : ℕ) :
    SSet.yonedaEquiv (section₀.{u} m ≫ layoutToBounded m ≫ BoundedJoinLabel.toCoherentNerve m) =
      𝟙 (cosimplicialThickening.{u}.obj ⦋m+1⦌) := by
  rw [section₀, Category.assoc, ← Category.assoc (layoutBoundedIso m).inv,
    show (layoutBoundedIso m).inv ≫ layoutToBounded m = 𝟙 _ from (layoutBoundedIso m).inv_hom_id,
    Category.id_comp, SSet.yonedaEquiv_comp]
  exact chart_original m

private theorem boundary_section_range (m d : ℕ) (x : (∂Δ[m+1] : SSet.{u}).obj (op ⦋d⦌)) :
    (originalJoin m).app _ x.val ∈ (boundaryPart m).obj (op ⦋d⦌) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i : Fin (m+2), ∀ k, x.val k ≠ i := by
    have hx := x.prop
    change _ at hx
    rw [mem_boundary_iff_notMem_range] at hx
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,fun k h ↦ hi ⟨k,h⟩⟩
  let z := (originalNerve m).app (op ⦋d⦌) x.val
  have hz : (BoundedJoinGeometry.compare m).hom.app (op ⦋d⦌) z = (originalJoin m).app _ x.val := by
    change ((originalJoin m ≫ (BoundedJoinGeometry.compare m).inv) ≫
      (BoundedJoinGeometry.compare m).hom).app _ x.val = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hzobj (v : Fin (d+1)) : z.obj v = (SSet.yonedaEquiv (originalNerve m)).obj (x.val v) := by
    change ((originalNerve m).app _ x.val).obj v = _
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (originalNerve m), ← stdSimplex.map_objEquiv_op_apply]
    rfl
  rw [← hz]
  refine Fin.cases ?_ (fun i ↦ ?_) i hi
  · intro hi
    have hle : JoinRangeCells.range (⊥ : (cube.{u} m).Subcomplex) (⊤ : (right.{u} m).Subcomplex) ≤
        boundaryPart m := le_sup_right.trans (le_sup_left.trans le_sup_left)
    apply hle _
    rw [bot_eq_nerve, real_top_eq]
    apply (compare_join_range _ _ z).2
    intro k
    rw [hzobj]
    refine Fin.cases ?_ (fun j ↦ ?_) (x.val k) (hi k)
    · intro h
      exact (h rfl).elim
    · intro _
      rw [originalNerve_succ]
      trivial
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro hi
      apply (le_sup_left.trans (le_sup_left.trans le_sup_left) : _ ≤ boundaryPart m) _
      rw [top_eq_nerve, oppositeFace_eq]
      apply (compare_join_range _ _ z).2
      intro k
      rw [hzobj]
      refine Fin.cases ?_ (fun j ↦ ?_) (x.val k) (hi k)
      · intro _
        rw [originalNerve_zero]
        trivial
      · intro h
        rw [originalNerve_succ]
        exact fun hk ↦ h (congrArg Fin.succ hk)
    · intro hi
      have hle : JoinRangeCells.range (simplicialCubeLowerFace.{u} j) (oppositeFace j.castSucc) ≤
          boundaryPart m := (le_iSup (fun k : Fin m ↦ JoinRangeCells.range (simplicialCubeLowerFace k)
            (oppositeFace k.castSucc)) j).trans le_sup_right
      apply hle _
      rw [lower_eq, oppositeFace_eq]
      apply (compare_join_range _ _ z).2
      intro k
      rw [hzobj]
      refine Fin.cases ?_ (fun j' ↦ ?_) (x.val k) (hi k)
      · intro _
        rw [originalNerve_zero]
        exact fun h ↦ h
      · intro h
        rw [originalNerve_succ]
        exact fun hk ↦ h (congrArg Fin.succ hk)

private def boundary₀ (m : ℕ) : (∂Δ[m+1] : SSet.{u}) ⟶ common.{u} m :=
  (common m).lift (bd m ≫ originalJoin m) (by
    rintro ⟨⟨d⟩⟩ _ ⟨x,rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← section₀_ι]
      exact ((section₀ m).app (op ⦋d⦌) x.val).prop
    · exact boundary_section_range m d x)

theorem boundary₀_section (m : ℕ) :
    boundary₀.{u} m ≫ Subcomplex.homOfLE (inf_le_left : common m ≤ layout m) =
      bd m ≫ section₀ m := by
  apply (cancel_mono (layout m).ι).1
  rw [Category.assoc, Subcomplex.homOfLE_ι, show boundary₀ m ≫ (common m).ι =
    bd m ≫ originalJoin m from Subcomplex.lift_ι .., Category.assoc, section₀_ι]

def sectionMap (m : ℕ) : delta.{u} m ⟶ L.{u} m := section₀ m ≫ pushout.inl _ _

def boundaryMap (m : ℕ) : (∂Δ[m+1] : SSet.{u}) ⟶ A.{u} m := boundary₀ m ≫ pushout.inl _ _

theorem section_boundary (m : ℕ) :
    boundaryMap.{u} m ≫ commonToLayout m = bd m ≫ sectionMap m := by
  rw [boundaryMap, Category.assoc, commonToLayout, inl_map, ← Category.assoc, boundary₀_section,
    Category.assoc]
  rfl

end

end BoundedJoinSection
