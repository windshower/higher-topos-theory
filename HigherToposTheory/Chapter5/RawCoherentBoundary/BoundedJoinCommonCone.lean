module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinCells
import all HigherToposTheory.Chapter5.RawCoherentBoundary.CollapsedJoinProjection
import LeanFormalizations.Quasicategories.RightMappingWeight

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (simplicialCubeBoundary)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace BoundedJoinCommonCone

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open BoundedJoinLayout BoundedJoinCells CollapsedJoinProjection

private abbrev One := (Δ[0] : SSet.{u})
private abbrev tp := SSet.stdSimplex.isTerminalObj₀.{u}

private def lastPoint (m : ℕ) : One.{u} ⟶ right.{u} m :=
  (stdSimplex.faceSingletonIso.{u} (Fin.last m)).hom ≫ (lastFace m).ι

private def joinPoint (m : ℕ) (A : (cube.{u} m).Subcomplex) :
    simplicialJoin A One ⟶ ambient.{u} m :=
  simplicialJoinBifunctor.map (A.ι ×ₘ lastPoint m)

private theorem joinPoint_range (m : ℕ) (A : (cube.{u} m).Subcomplex) :
    Subcomplex.range (joinPoint m A) = JoinRangeCells.range A (lastFace m) := by
  have he : (𝟙 (A : SSet.{u}) ×ₘ (stdSimplex.faceSingletonIso.{u} (Fin.last m)).hom) ≫
      (A.ι ×ₘ (lastFace m).ι) = (A.ι ×ₘ lastPoint m) :=
    Prod.ext (Category.id_comp _) rfl
  change Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ lastPoint m)) = _
  rw [← he, CategoryTheory.Functor.map_comp, Subcomplex.range_comp]
  have : IsIso (𝟙 (A : SSet.{u}) ×ₘ (stdSimplex.faceSingletonIso.{u} (Fin.last m)).hom) :=
    ((Iso.refl (A : SSet.{u})).prod (stdSimplex.faceSingletonIso.{u} (Fin.last m))).isIso_hom
  rw [Subcomplex.range_eq_top, Subcomplex.image_top]
  rfl

private theorem terminalCone_range (m : ℕ) :
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (cube.{u} m) ×ₘ lastPoint m)) = fullCone m := by
  have h : ((Subcomplex.topIso (cube.{u} m)).hom ×ₘ 𝟙 (One : SSet.{u})) ≫
      (𝟙 (cube.{u} m) ×ₘ lastPoint m) = ((⊤ : (cube m).Subcomplex).ι ×ₘ lastPoint m) :=
    Prod.ext (Category.comp_id _) (Category.id_comp _)
  have h' := joinPoint_range.{u} m (⊤ : (cube m).Subcomplex)
  change Subcomplex.range (simplicialJoinBifunctor.map _) = _ at h'
  rw [← h, CategoryTheory.Functor.map_comp, Subcomplex.range_comp] at h'
  have : IsIso ((Subcomplex.topIso (cube.{u} m)).hom ×ₘ 𝟙 (One : SSet.{u})) :=
    ((Subcomplex.topIso (cube.{u} m)).prod (Iso.refl One)).isIso_hom
  rw [Subcomplex.range_eq_top, Subcomplex.image_top] at h'
  exact h'

private theorem pureVirtual_range (m : ℕ) :
    Subcomplex.range (simplicialJoinInl (cube.{u} m) (right m)) = pureVirtual m := by
  rw [pureVirtual, JoinRangeCells.range_bot_right]
  change _ = Subcomplex.range ((Subcomplex.topIso (cube.{u} m)).hom ≫ simplicialJoinInl (cube m) (right m))
  rw [Subcomplex.range_comp, Subcomplex.range_eq_top (Subcomplex.topIso (cube.{u} m)).hom,
    Subcomplex.image_top]

private def baseIn {m : ℕ} (W : (ambient.{u} m).Subcomplex) (hW : pureVirtual m ≤ W) :
    (cube.{u} m) ⟶ (W : SSet.{u}) :=
  W.lift (simplicialJoinInl (cube m) (right m)) ((pureVirtual_range m).trans_le hW)

@[reassoc]
private theorem baseIn_ι {m : ℕ} (W : (ambient.{u} m).Subcomplex) (hW : pureVirtual m ≤ W) :
    baseIn W hW ≫ W.ι = simplicialJoinInl _ _ := Subcomplex.lift_ι ..

private theorem pureVirtual_mono (m : ℕ) :
    Mono (simplicialJoinInl (cube.{u} m) (right m)) := by
  let Y := right.{u} m
  let i := initial.to Y
  let : Mono i := inferInstanceAs (Mono (initial.to Y))
  have : IsIso (simplicialJoinInl (cube m) (⊥_ SSet.{u})) := isIso_simplicialJoinInl_initial _
  have : Mono (simplicialJoinBifunctor.map (𝟙 (cube m) ×ₘ i)) := simplicialJoin_map_mono _ _
  have h := simplicialJoinInl_naturality (𝟙 (cube m)) i
  rw [Category.id_comp] at h
  have : Mono (simplicialJoinInl (cube m) Y) := by
    rw [← h]
    infer_instance
  assumption

private theorem baseIn_comp {m : ℕ} {W V : (ambient.{u} m).Subcomplex} (hW : pureVirtual m ≤ W)
    (h : W ≤ V) :
    baseIn W hW ≫ Subcomplex.homOfLE h = baseIn V (hW.trans h) := by
  apply (cancel_mono V.ι).1
  rw [Category.assoc, Subcomplex.homOfLE_ι, baseIn_ι, baseIn_ι]

private abbrev L (m : ℕ) := collapse (baseIn (layout.{u} m) (pureVirtual_le_layout m))

private abbrev A (m : ℕ) := collapse (baseIn (common.{u} m) (pureVirtual_le_common m))

private abbrev commonToLayout (m : ℕ) : A.{u} m ⟶ L.{u} m :=
  map (𝟙 _) (Subcomplex.homOfLE (inf_le_left : common m ≤ layout m))
    ((baseIn_comp (pureVirtual_le_common m) inf_le_left).trans (Category.id_comp _).symm)

private def coneToLayout₀ (m : ℕ) : simplicialJoin (cube.{u} m) One ⟶ layout.{u} m :=
  (layout m).lift (simplicialJoinBifunctor.map (𝟙 (cube.{u} m) ×ₘ lastPoint m))
    ((terminalCone_range m).trans_le (terminalCone_le m))

private theorem coneToLayout₀_ι (m : ℕ) :
    coneToLayout₀.{u} m ≫ (layout m).ι =
      simplicialJoinBifunctor.map (𝟙 (cube.{u} m) ×ₘ lastPoint m) := Subcomplex.lift_ι ..

private theorem coneToLayout₀_base (m : ℕ) :
    simplicialJoinInl (cube.{u} m) One ≫ coneToLayout₀ m =
      baseIn (layout m) (pureVirtual_le_layout m) := by
  apply (cancel_mono (layout m).ι).1
  rw [Category.assoc, coneToLayout₀_ι, baseIn_ι, simplicialJoinInl_naturality, Category.id_comp]

/-- The terminal part of the layout is the actual collapsed right cone
on the Book's full endpoint cube. -/
def coneToLayout (m : ℕ) : rightMappingCone (cube.{u} m) ⟶ L.{u} m :=
  map (𝟙 _) (coneToLayout₀ m) ((coneToLayout₀_base m).trans (Category.id_comp _).symm)

private theorem boundaryCone_le_common (m : ℕ) (hm : 0 < m) :
    boundaryCone.{u} m ≤ common m := by
  have h : boundaryCone.{u} m ≤ common m ⊓ fullCone m := by
    rw [common_inf_fullCone m hm]
    exact le_sup_right
  exact h.trans inf_le_left

private def boundaryConeToCommon₀ (m : ℕ) (hm : 0 < m) :
    simplicialJoin (simplicialCubeBoundary.{u} m) One ⟶ common.{u} m :=
  (common m).lift (joinPoint m (simplicialCubeBoundary m))
    ((joinPoint_range m _).trans_le (boundaryCone_le_common m hm))

private theorem boundaryConeToCommon₀_ι (m : ℕ) (hm : 0 < m) :
    boundaryConeToCommon₀.{u} m hm ≫ (common m).ι = joinPoint m (simplicialCubeBoundary m) :=
  Subcomplex.lift_ι ..

private theorem boundaryConeToCommon₀_base (m : ℕ) (hm : 0 < m) :
    simplicialJoinInl (simplicialCubeBoundary.{u} m) One ≫ boundaryConeToCommon₀ m hm =
      (simplicialCubeBoundary m).ι ≫ baseIn (common m) (pureVirtual_le_common m) := by
  apply (cancel_mono (common m).ι).1
  rw [Category.assoc, boundaryConeToCommon₀_ι, Category.assoc, baseIn_ι, joinPoint,
    simplicialJoinInl_naturality]

/-- The cubical boundary cone maps into the common part of both copies. -/
def boundaryConeToCommon (m : ℕ) (hm : 0 < m) :
    rightMappingCone (simplicialCubeBoundary.{u} m) ⟶ A.{u} m :=
  map (simplicialCubeBoundary m).ι (boundaryConeToCommon₀ m hm) (boundaryConeToCommon₀_base m hm)

theorem boundaryCone_agrees (m : ℕ) (hm : 0 < m) :
    boundaryConeToCommon.{u} m hm ≫ commonToLayout m =
      rightMappingConeMap (simplicialCubeBoundary m).ι ≫ coneToLayout m := by
  apply pushout.hom_ext
  · have h : boundaryConeToCommon₀ m hm ≫ Subcomplex.homOfLE (inf_le_left : common m ≤ layout m) =
        simplicialJoinBifunctor.map ((simplicialCubeBoundary m).ι ×ₘ 𝟙 One) ≫ coneToLayout₀ m := by
      apply (cancel_mono (layout m).ι).1
      rw [Category.assoc, Subcomplex.homOfLE_ι, Category.assoc, coneToLayout₀_ι,
        boundaryConeToCommon₀_ι, joinPoint, ← CategoryTheory.Functor.map_comp]
      exact congrArg simplicialJoinBifunctor.map
        (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
    rw [boundaryConeToCommon, commonToLayout, coneToLayout, inl_map_assoc,
      inl_map, rightMappingCone_inl_map_assoc, inl_map, ← Category.assoc, h, Category.assoc]
  · rw [boundaryConeToCommon, commonToLayout, coneToLayout, inr_map_assoc,
      inr_map, rightMappingConeSource_map_assoc, inr_map]


private abbrev B (m : ℕ) := cube.{u} m
private abbrev C (m : ℕ) := (simplicialCubeBoundary.{u} m : SSet.{u})
private abbrev c (m : ℕ) : C.{u} m ⟶ B.{u} m := (simplicialCubeBoundary m).ι
private abbrev I (m : ℕ) := pureVirtual.{u} m ⊓ boundaryCone m
private abbrev W (m : ℕ) := pureVirtual.{u} m ⊔ boundaryCone m
private abbrev U (m : ℕ) := common.{u} m ⊔ fullCone m

private theorem overlap_range (m : ℕ) :
    Subcomplex.range (c.{u} m ≫ simplicialJoinInl (B m) (right m)) = I.{u} m := by
  rw [I, pureVirtual, boundaryCone, JoinRangeCells.range_inf, top_inf_eq, bot_inf_eq,
    JoinRangeCells.range_bot_right]

private def rangeIso {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j]
    {Z : Y.Subcomplex} (h : Subcomplex.range j = Z) : X ≅ Z :=
  asIso (Subcomplex.toRange j) ≪≫ Subcomplex.eqToIso h

@[reassoc]
private theorem rangeIso_ι {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j] {Z : Y.Subcomplex}
    (h : Subcomplex.range j = Z) : (rangeIso j h).hom ≫ Z.ι = j := rfl

private theorem joinPoint_mono (m : ℕ) : Mono (joinPoint.{u} m (simplicialCubeBoundary m)) := by
  have h : Mono (lastPoint.{u} m) := inferInstanceAs (Mono
    ((stdSimplex.faceSingletonIso.{u} (Fin.last m)).hom ≫ (lastFace m).ι))
  exact simplicialJoin_map_mono _ _

private def boundaryUnionLeft (m : ℕ) :
    simplicialJoin (C.{u} m) One ⟶ W.{u} m :=
  (W m).lift (joinPoint m (simplicialCubeBoundary m)) ((joinPoint_range m _).trans_le le_sup_right)

private theorem boundaryUnionLeft_ι (m : ℕ) :
    boundaryUnionLeft.{u} m ≫ (W m).ι = joinPoint m (simplicialCubeBoundary m) :=
  Subcomplex.lift_ι ..

private theorem boundaryUnion (m : ℕ) :
    IsPushout (simplicialJoinInl (C.{u} m) One) (c m) (boundaryUnionLeft m)
      (baseIn (W m) le_sup_left) := by
  have : Mono (simplicialJoinInl (B.{u} m) (right m)) :=
    pureVirtual_mono m
  have : Mono (joinPoint.{u} m (simplicialCubeBoundary m)) := joinPoint_mono m
  let i := rangeIso (c m ≫ simplicialJoinInl (B m) (right m)) (overlap_range m)
  let j := rangeIso (joinPoint m (simplicialCubeBoundary m)) (joinPoint_range m _)
  let k := rangeIso (simplicialJoinInl (B m) (right m)) (pureVirtual_range m)
  let sq : Subcomplex.BicartSq (I.{u} m) (boundaryCone m) (pureVirtual m) (W m) :=
    ⟨sup_comm _ _, inf_comm _ _⟩
  refine sq.isPushout.of_iso i.symm j.symm k.symm (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (cancel_epi i.hom).1
    apply (cancel_mono j.hom).1
    apply (cancel_mono (boundaryCone m).ι).1
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.hom_inv_id_assoc, Subcomplex.homOfLE_ι]
    rw [show j.hom ≫ (boundaryCone m).ι = joinPoint m (simplicialCubeBoundary m)
      from rangeIso_ι _ _, joinPoint, simplicialJoinInl_naturality]
    rfl
  · apply (cancel_epi i.hom).1
    apply (cancel_mono k.hom).1
    apply (cancel_mono (pureVirtual m).ι).1
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.hom_inv_id_assoc, Subcomplex.homOfLE_ι]
    rw [show k.hom ≫ (pureVirtual m).ι = _ from rangeIso_ι _ _]
    rfl
  · apply (cancel_mono (W m).ι).1
    simp only [Iso.refl_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
      boundaryUnionLeft_ι, Subcomplex.homOfLE_ι]
    rw [← show j.hom ≫ (boundaryCone m).ι = _ from rangeIso_ι _ _, Iso.inv_hom_id_assoc]
  · apply (cancel_mono (W m).ι).1
    simp only [Iso.refl_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
      baseIn_ι, Subcomplex.homOfLE_ι]
    rw [← show k.hom ≫ (pureVirtual m).ι = _ from rangeIso_ι _ _, Iso.inv_hom_id_assoc]

/-- The actual cubical boundary cone includes monomorphically. -/
theorem boundaryConeToCommon_mono (m : ℕ) (hm : 0 < m) :
    Mono (boundaryConeToCommon.{u} m hm) := by
  have hW : W.{u} m ≤ common m := (common_inf_fullCone m hm).symm.le.trans inf_le_left
  have hbase := baseIn_comp (m := m) (W := W m) (V := common m) le_sup_left hW
  have hcone : boundaryUnionLeft m ≫ Subcomplex.homOfLE hW = boundaryConeToCommon₀ m hm := by
    apply (cancel_mono (common m).ι).1
    rw [Category.assoc, Subcomplex.homOfLE_ι, boundaryUnionLeft_ι, boundaryConeToCommon₀_ι]
  exact mono_collapse_of_union (boundaryUnion m) (Subcomplex.homOfLE hW) hbase hcone
    (boundaryConeToCommon₀_base m hm)


private theorem fullPoint_mono (m : ℕ) :
    Mono (simplicialJoinBifunctor.map (𝟙 (B.{u} m) ×ₘ lastPoint m)) := by
  have : Mono (lastPoint.{u} m) := inferInstanceAs (Mono
    ((stdSimplex.faceSingletonIso.{u} (Fin.last m)).hom ≫ (lastFace m).ι))
  exact simplicialJoin_map_mono _ _

private def boundaryToFull₀ (m : ℕ) :
    simplicialJoin (C.{u} m) One ⟶ simplicialJoin (B.{u} m) One :=
  simplicialJoinBifunctor.map (c m ×ₘ 𝟙 One)

private def coneToUnion₀ (m : ℕ) : simplicialJoin (B.{u} m) One ⟶ U.{u} m :=
  (U m).lift (simplicialJoinBifunctor.map (𝟙 (B m) ×ₘ lastPoint m))
    ((terminalCone_range m).trans_le le_sup_right)

private theorem coneToUnion₀_ι (m : ℕ) :
    coneToUnion₀.{u} m ≫ (U m).ι =
      simplicialJoinBifunctor.map (𝟙 (B m) ×ₘ lastPoint m) := Subcomplex.lift_ι ..

private theorem coneToUnion₀_base (m : ℕ) :
    simplicialJoinInl (B.{u} m) One ≫ coneToUnion₀ m =
      baseIn (U m) ((JoinRangeCells.range_mono le_rfl bot_le : pureVirtual m ≤ fullCone m).trans le_sup_right) := by
  apply (cancel_mono (U m).ι).1
  rw [Category.assoc, coneToUnion₀_ι, baseIn_ι, simplicialJoinInl_naturality, Category.id_comp]

private theorem boundaryToFull₀_natural (m : ℕ) :
    simplicialJoinInl (C.{u} m) One ≫ boundaryToFull₀ m =
      c m ≫ simplicialJoinInl (B m) One := simplicialJoinInl_naturality _ _

private theorem unionUncollapsed (m : ℕ) (hm : 0 < m) :
    ∃ (f : (W.{u} m : SSet.{u}) ⟶ simplicialJoin (B.{u} m) One)
      (g : (W.{u} m : SSet.{u}) ⟶ (common.{u} m : SSet.{u})),
    IsPushout f g (coneToUnion₀ m) (Subcomplex.homOfLE (le_sup_left : common m ≤ U m)) ∧
      baseIn (W m) le_sup_left ≫ f = simplicialJoinInl (B m) One ∧
      baseIn (W m) le_sup_left ≫ g = baseIn (common m) (pureVirtual_le_common m) ∧
      boundaryUnionLeft m ≫ f = boundaryToFull₀ m ∧
      boundaryUnionLeft m ≫ g = boundaryConeToCommon₀ m hm := by
  have : Mono (simplicialJoinBifunctor.map (𝟙 (B.{u} m) ×ₘ lastPoint m)) := fullPoint_mono m
  let e := rangeIso (simplicialJoinBifunctor.map (𝟙 (B.{u} m) ×ₘ lastPoint m))
    (terminalCone_range m)
  let h := common_inf_fullCone.{u} m hm
  let sq : Subcomplex.BicartSq (W m) (fullCone m) (common m) (U m) :=
    ⟨sup_comm _ _, (inf_comm _ _).trans h⟩
  let a := baseIn (W m) (le_sup_left : pureVirtual m ≤ W m)
  let b := baseIn (fullCone m) (JoinRangeCells.range_mono le_rfl bot_le)
  have hab : a ≫ Subcomplex.homOfLE sq.le₁₂ = b := baseIn_comp _ _
  have po : IsPushout (Subcomplex.homOfLE sq.le₁₂ ≫ e.inv)
      (Subcomplex.homOfLE sq.le₁₃) (coneToUnion₀ m) (Subcomplex.homOfLE sq.le₃₄) := by
    refine sq.isPushout.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · apply (cancel_mono (U m).ι).1
      simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Category.assoc,
        coneToUnion₀_ι, Subcomplex.homOfLE_ι]
      rw [← show e.hom ≫ (fullCone m).ι = _ from rangeIso_ι _ _, Iso.inv_hom_id_assoc]
    · simp
  have ha : a ≫ (Subcomplex.homOfLE sq.le₁₂ ≫ e.inv) =
      simplicialJoinInl (B m) One := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hab]
    apply (cancel_mono (fullCone m).ι).1
    rw [baseIn_ι, Category.assoc, show e.hom ≫ (fullCone m).ι = _ from rangeIso_ι _ _,
      simplicialJoinInl_naturality, Category.id_comp]
  have hb : boundaryUnionLeft m ≫ (Subcomplex.homOfLE sq.le₁₂ ≫ e.inv) =
      boundaryToFull₀ m := by
    apply (cancel_mono e.hom).1
    apply (cancel_mono (fullCone m).ι).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Subcomplex.homOfLE_ι,
      boundaryUnionLeft_ι, show e.hom ≫ (fullCone m).ι = _ from rangeIso_ι _ _]
    rw [boundaryToFull₀, joinPoint, ← CategoryTheory.Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
  have hc : boundaryUnionLeft m ≫ Subcomplex.homOfLE sq.le₁₃ = boundaryConeToCommon₀ m hm := by
    apply (cancel_mono (common m).ι).1
    rw [Category.assoc, Subcomplex.homOfLE_ι, boundaryUnionLeft_ι, boundaryConeToCommon₀_ι]
  exact ⟨_, _, po, ha, baseIn_comp _ _, hb, hc⟩

private abbrev unionBase (m : ℕ) := baseIn (U.{u} m)
  ((pureVirtual_le_common m).trans (le_sup_left : common m ≤ U m))

private abbrev closedUnion (m : ℕ) := collapse (unionBase.{u} m)

private abbrev aU (m : ℕ) : A.{u} m ⟶ closedUnion.{u} m :=
  map (𝟙 (B m)) (Subcomplex.homOfLE (le_sup_left : common m ≤ U m))
    ((baseIn_comp (pureVirtual_le_common m) le_sup_left).trans (Category.id_comp _).symm)

private abbrev eU (m : ℕ) : rightMappingCone (B.{u} m) ⟶ closedUnion.{u} m :=
  map (𝟙 (B m)) (coneToUnion₀ m) ((coneToUnion₀_base m).trans (Category.id_comp _).symm)

private theorem closedUnionPushout (m : ℕ) (hm : 0 < m) :
    IsPushout (boundaryConeToCommon.{u} m hm) (rightMappingConeMap (c m)) (aU m) (eU m) := by
  obtain ⟨f,g,po,hf,hg,h₁,h₂⟩ := unionUncollapsed.{u} m hm
  have he := isPushout_collapse_overlap_union (boundaryUnion m) (simplicialJoinInl (B m) One)
    (baseIn (common m) (pureVirtual_le_common m)) (unionBase m) po hf hg
    (coneToUnion₀_base m) (baseIn_comp _ _)
    (by rw [h₁, boundaryToFull₀_natural]) (by rw [h₂, boundaryConeToCommon₀_base])
  have e₁ : map (c m) (boundaryUnionLeft m ≫ f) (by rw [h₁, boundaryToFull₀_natural]) =
      rightMappingConeMap (c m) := by
    apply pushout.hom_ext
    · rw [inl_map, rightMappingCone_inl_map, h₁]
      rfl
    · rw [inr_map, rightMappingConeSource_map]
  have e₂ : map (c m) (boundaryUnionLeft m ≫ g) (by rw [h₂, boundaryConeToCommon₀_base]) =
      boundaryConeToCommon m hm := by
    apply pushout.hom_ext
    · rw [inl_map, boundaryConeToCommon, inl_map, h₂]
    · rw [inr_map, boundaryConeToCommon, inr_map]
  rw [e₁,e₂] at he
  exact he.flip

private theorem union_le_layout (m : ℕ) : U.{u} m ≤ layout m := sup_le inf_le_left (terminalCone_le m)

private def unionToLayout (m : ℕ) : closedUnion.{u} m ⟶ L.{u} m :=
  map (𝟙 (B m)) (Subcomplex.homOfLE (union_le_layout m))
    ((baseIn_comp _ _).trans (Category.id_comp _).symm)

private theorem innerAnodyne_unionToLayout (m : ℕ) : innerAnodyneExtensions (unionToLayout.{u} m) := by
  apply innerAnodyne_map_fixed
  · exact baseIn_comp _ _
  · have he := innerAnodyne_common_to_layout.{u} m (rightAnodyne_facets m)
    have e : U.{u} m = common m ⊔ piece m (m+1) := congrArg (common m ⊔ ·) (fullCone_eq m)
    exact innerAnodyneExtensions.comp_mem (Subcomplex.homOfLE e.le) _
      (innerAnodyneExtensions.of_isIso (Subcomplex.eqToIso e).hom) he

/-- After the collapse, the union of the common boundary and the actual
terminal cone includes by an inner-anodyne map. -/
theorem gluedAnodyne (m : ℕ) (hm : 0 < m) :
    innerAnodyneExtensions (pushout.desc (commonToLayout.{u} m) (coneToLayout m)
      (boundaryCone_agrees m hm)) := by
  let po := closedUnionPushout.{u} m hm
  have hu : pushout.inl (unionBase.{u} m) (tp.from (B.{u} m)) ≫ unionToLayout.{u} m =
      Subcomplex.homOfLE (union_le_layout.{u} m) ≫ pushout.inl (baseIn (layout.{u} m) (pureVirtual_le_layout m))
        (tp.{u}.from (B.{u} m)) := inl_map ..
  have he : pushout.desc (commonToLayout.{u} m) (coneToLayout m) (boundaryCone_agrees m hm) =
      po.isoPushout.inv ≫ unionToLayout m := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc, ← Category.assoc, po.inl_isoPushout_inv]
      apply pushout.hom_ext
      · rw [commonToLayout, aU, inl_map, ← Category.assoc, inl_map, Category.assoc,
          hu,
          ← Category.assoc]
        rfl
      · rw [commonToLayout, aU, inr_map, ← Category.assoc, inr_map]
        exact (inr_map ..).symm
    · rw [pushout.inr_desc, ← Category.assoc, po.inr_isoPushout_inv]
      apply pushout.hom_ext
      · rw [coneToLayout, eU, inl_map, ← Category.assoc, inl_map, Category.assoc,
          hu, ← Category.assoc]
        congr 1
      · rw [coneToLayout, eU, inr_map, ← Category.assoc, inr_map]
        exact (inr_map ..).symm
  rw [he]
  exact innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso _)
    (innerAnodyne_unionToLayout m)

end

end BoundedJoinCommonCone
