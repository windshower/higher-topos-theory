module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinLayout
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinLabel
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedChartBoundary
import all HigherToposTheory.Chapter5.RawCoherentBoundary.JoinObjectPredicates

open CategoryTheory EnrichedCategory Limits Opposite SSet
open HigherToposTheory hiding simplicialJoinBifunctor terminalAugmentation
open HigherToposTheory.CoherentBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace BoundedJoinGeometry

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BoundedJoinLayout

private abbrev Mask (m : ℕ) := BoundedJoinLabel.Mask.{u} m
private abbrev Physical (m : ℕ) := BoundedJoinLabel.Physical.{u} m
private abbrev Label (m : ℕ) := BoundedJoinLabel.Label.{u} m
private abbrev Color {m : ℕ} := BoundedJoinLabel.color (m := m)
private abbrev Marks {m : ℕ} := BoundedJoinLabel.marks (m := m)

private abbrev compare (m : ℕ) : nerve (Label.{u} m) ≅ ambient.{u} m :=
  nerveJoinIso _ _ ≪≫ simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (stdSimplex.isoNerve m).symm)

private def coordinateProperty (m j : ℕ) : ObjectProperty (Mask.{u} m) :=
  fun s ↦ ∀ k ∈ s, k.down.val+1 ≤ j

private def tailProperty (m j : ℕ) : ObjectProperty (Physical.{u} m) :=
  fun k ↦ j ≤ color k.down

private theorem coordinates_eq (m j : ℕ) :
    coordinates.{u} m j = JoinObjectPredicates.subcomplex (coordinateProperty m j) := by
  ext d s
  exact ⟨fun h l k hk ↦ h k (leOfHom (s.map (homOfLE (Fin.le_last l))) hk),
    fun h ↦ h (Fin.last _)⟩

private theorem tail_eq (m j : ℕ) :
    tail.{u} m j = (JoinObjectPredicates.subcomplex (tailProperty m j)).preimage
      (stdSimplex.isoNerve m).hom := by
  ext d s
  obtain ⟨⟨d⟩⟩ := d
  exact mem_tail s

set_option backward.isDefEq.respectTransparency false in
private theorem compare_join_range {m : ℕ}
    (P : ObjectProperty (Mask.{u} m)) (Q : ObjectProperty (Physical.{u} m))
    {d : SimplexCategoryᵒᵖ} (σ : (nerve (Label.{u} m)).obj d) :
    (compare m).hom.app d σ ∈ (JoinRangeCells.range (JoinObjectPredicates.subcomplex P)
      ((JoinObjectPredicates.subcomplex Q).preimage (stdSimplex.isoNerve m).hom)).obj d ↔
    ∀ k, match σ.obj k with
      | .left c => P c
      | .right c => Q c := by
  let e := (stdSimplex.isoNerve.{u} m).hom
  let E := simplicialJoinBifunctor.map (𝟙 (cube.{u} m) ×ₘ e)
  let A := JoinObjectPredicates.subcomplex P
  let Q' := JoinObjectPredicates.subcomplex Q
  have hpre : (JoinRangeCells.range A Q').preimage E =
      JoinRangeCells.range A (Q'.preimage e) := by
    ext d z
    obtain ⟨⟨i, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv (cube m) (right m) d).surjective z
    change E.app d (simplicialJoinDegreeEquiv (cube m) (right m) d ⟨i,p⟩) ∈
      (JoinRangeCells.range A Q').obj d ↔ _
    rw [show E.app d _ = _ from simplicialJoinDegreeEquiv_map (𝟙 (cube m)) e d i p,
      JoinRangeCells.mem_range_iff, JoinRangeCells.mem_range_iff]
    have hi : (terminalAugmentation.map (𝟙 (cube m))).app
      (joinCutObject (.of d.unop) i).left.1 p.1 = p.1 := by
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
        rfl
    rw [hi]
    apply and_congr_right'
    have h {q : AugmentedSimplexCategoryᵒᵖ}
        (s : (terminalAugmentation.obj (right.{u} m)).obj q) :
        JoinRangeCells.augMem Q' ((terminalAugmentation.map e).app q s) ↔
          JoinRangeCells.augMem (Q'.preimage e) s := by
      obtain ⟨q⟩ := q
      cases q with
      | star => exact iff_of_true (JoinRangeCells.augMem_empty _ _) (JoinRangeCells.augMem_empty _ _)
      | of b =>
        exact (JoinRangeCells.augMem_of Q' b _).trans
          (JoinRangeCells.augMem_of (Q'.preimage e) b _).symm
    exact h p.2
  have hh : (compare m).hom ≫ E = (nerveJoinIso (Mask m) (Physical m)).hom := by
    change ((nerveJoinIso (Mask m) (Physical m)).hom ≫
      simplicialJoinBifunctor.map (𝟙 (cube m) ×ₘ (stdSimplex.isoNerve m).inv)) ≫ E = _
    rw [Category.assoc]
    change _ ≫ (((simplicialJoinBifunctor.mapIso
      ((Iso.refl (cube m)).prod (stdSimplex.isoNerve m).symm)).hom) ≫
        ((simplicialJoinBifunctor.mapIso
      ((Iso.refl (cube m)).prod (stdSimplex.isoNerve m).symm)).inv)) = _
    rw [Iso.hom_inv_id, Category.comp_id]
  rw [← hpre]
  change E.app d ((compare m).hom.app d σ) ∈ (JoinRangeCells.range A Q').obj d ↔ _
  have hf := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) (NatTrans.congr_app hh d) σ
  change E.app d ((compare m).hom.app d σ) = _ at hf
  rw [hf]
  dsimp only [A, Q']
  convert JoinObjectPredicates.join_range_iff.{u} P Q σ using 1
  apply forall_congr'
  intro k
  cases σ.obj k <;> rfl

private theorem compare_piece {m j : ℕ} {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (Label.{u} m)).obj d) :
    (compare m).hom.app d σ ∈ (piece m j).obj d ↔
    ∀ k, match σ.obj k with
      | .left s => coordinateProperty m j s
      | .right p => tailProperty m j p := by
  rw [piece, coordinates_eq, tail_eq, compare_join_range]

/-- Every simplex of the join layout defines a bounded chart on the
actual coherent simplex, including its cubical long Hom. -/
def layoutToBounded (m : ℕ) : (layout.{u} m : SSet.{u}) ⟶ BoundedJoinLabel.bounded m :=
  (BoundedJoinLabel.bounded m).lift ((layout m).ι ≫ (compare m).inv) (by
    rintro d _ ⟨σ, rfl⟩
    let z := (compare m).inv.app d σ.val
    have hz : (compare m).hom.app d z = σ.val :=
      ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
        (NatTrans.congr_app (compare m).inv_hom_id d) σ.val
    obtain ⟨j, hj⟩ : ∃ j : {k : ℕ // 1 ≤ k ∧ k ≤ m+1}, σ.val ∈ (piece m j.val).obj d := by
      simpa only [layout, stage, Subfunctor.iSup_obj, Set.mem_iUnion] using σ.prop
    have hg := (compare_piece (j := j.val) z).1 (hz.symm ▸ hj)
    change z ∈ (BoundedJoinLabel.bounded m).obj d
    intro v k hv w hw
    cases hv₀ : z.obj v with
    | right c =>
      rw [hv₀] at hv
      exact hv.elim
    | left s =>
      rw [hv₀] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      have hs := hg v
      rw [hv₀] at hs
      cases hw₀ : z.obj w with
      | left s' =>
        rw [hw₀] at hw
        exact (lt_irrefl _ hw).elim
      | right l =>
        have ht := hg w
        rw [hw₀] at ht
        change i.down.val + 1 ≤ l.down.val + 1
        exact (hs i hi).trans ht)

private theorem bounded_lies_layout {m : ℕ} {d : SimplexCategoryᵒᵖ}
    (σ : (BoundedJoinLabel.bounded.{u} m).obj d) :
    (compare m).hom.app d σ.val ∈ (layout m).obj d := by
  classical
  let z := σ.val
  let S : Finset (Fin (d.unop.len+1)) := Finset.univ.filter fun v ↦ ∃ p, z.obj v = Join.right p
  have hS (v) : v ∈ S ↔ ∃ p, z.obj v = Join.right p := by simp [S]
  simp only [layout, stage, Subfunctor.iSup_obj, Set.mem_iUnion]
  by_cases h : S.Nonempty
  · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S (fun v ↦ (Color (z.obj v)).down.val) h
    obtain ⟨p,hp⟩ := (hS v).1 hv
    let j := p.down.val + 1
    refine ⟨⟨j, by dsimp [j]; omega, Nat.succ_le_of_lt p.down.isLt⟩, (compare_piece z).2 ?_⟩
    intro k
    cases hk : z.obj k with
    | left M =>
      change coordinateProperty m j M
      intro i hi
      have hm : Color (z.obj k) < Color (z.obj v) := by
        rw [hk, hp]
        change 0 < p.down.val + 1
        omega
      have hmark : interiorVertex i ∈ Marks (z.obj k) := hk.symm ▸ (show interiorVertex i ∈ Marks (Join.left M) from ⟨i,hi,rfl⟩)
      have he := σ.prop k (interiorVertex i) hmark v (show ⊥ < Color (z.obj v) from (BoundedJoinLabel.marks_source hmark) ▸ hm)
      rw [hp] at he
      exact he
    | right q =>
      change j ≤ q.down.val + 1
      have he := hmin k ((hS k).2 ⟨q,hk⟩)
      rw [hp, hk] at he
      exact he
  · refine ⟨⟨m+1, by omega, le_rfl⟩, (compare_piece z).2 ?_⟩
    intro k
    cases hk : z.obj k with
    | left M =>
      change coordinateProperty m (m+1) M
      intro i hi
      exact Nat.succ_le_of_lt (i.down.isLt.trans (Nat.lt_succ_self m))
    | right q =>
      exact (h ⟨k,(hS k).2 ⟨q,hk⟩⟩).elim

/-- The bounded nerve and the layout expressed with actual simplicial
joins are the same subcomplex under the canonical join comparison. -/
def layoutBoundedIso (m : ℕ) : (layout.{u} m : SSet.{u}) ≅ BoundedJoinLabel.bounded m where
  hom := layoutToBounded m
  inv := (layout m).lift ((BoundedJoinLabel.bounded m).ι ≫ (compare m).hom) (by
    rintro d _ ⟨σ,rfl⟩
    exact bounded_lies_layout σ)
  hom_inv_id := by
    apply (cancel_mono (layout m).ι).1
    rw [Category.assoc]
    rw [Subcomplex.lift_ι, ← Category.assoc, show layoutToBounded m ≫ (BoundedJoinLabel.bounded m).ι =
      (layout m).ι ≫ (compare m).inv from Subcomplex.lift_ι .., Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (BoundedJoinLabel.bounded m).ι).1
    rw [Category.assoc]
    rw [show layoutToBounded m ≫ (BoundedJoinLabel.bounded m).ι =
      (layout m).ι ≫ (compare m).inv from Subcomplex.lift_ι .., ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]


private def avoidPhysical {m : ℕ} (k : Fin (m+1)) : ObjectProperty (Physical.{u} m) :=
  fun x ↦ x.down ≠ k

private theorem oppositeFace_eq {m : ℕ} (k : Fin (m+1)) :
    oppositeFace.{u} k = (JoinObjectPredicates.subcomplex (avoidPhysical k)).preimage
      (stdSimplex.isoNerve m).hom := by
  ext d s
  obtain ⟨⟨d⟩⟩ := d
  exact mem_omit k s

private def present {m : ℕ} (k : Fin m) : ObjectProperty (Mask.{u} m) := fun s ↦ ULift.up k ∈ s
private def absent {m : ℕ} (k : Fin m) : ObjectProperty (Mask.{u} m) := fun s ↦ ULift.up k ∉ s

private theorem upper_eq {m : ℕ} (k : Fin m) :
    simplicialCubeUpperFace.{u} k = JoinObjectPredicates.subcomplex (present k) := by
  ext d σ
  exact ⟨fun h i ↦ leOfHom (σ.map (homOfLE (Fin.zero_le i))) h, fun h ↦ h 0⟩

private theorem lower_eq {m : ℕ} (k : Fin m) :
    simplicialCubeLowerFace.{u} k = JoinObjectPredicates.subcomplex (absent k) := by
  ext d σ
  exact ⟨fun h i hi ↦ h (leOfHom (σ.map (homOfLE (Fin.le_last i))) hi), fun h ↦ h (Fin.last _)⟩

private theorem top_eq_nerve {X : Type u} [Category.{u} X] :
    (⊤ : (nerve X).Subcomplex) = JoinObjectPredicates.subcomplex (fun _ ↦ True) := by
  ext d s
  exact iff_of_true trivial (fun _ ↦ trivial)

private theorem bot_eq_nerve {X : Type u} [Category.{u} X] :
    (⊥ : (nerve X).Subcomplex) = JoinObjectPredicates.subcomplex (fun _ ↦ False) := by
  ext d s
  exact ⟨False.elim, fun h ↦ h 0⟩

private theorem real_top_eq (m : ℕ) :
    (⊤ : (right.{u} m).Subcomplex) =
      (JoinObjectPredicates.subcomplex (fun _ : Physical.{u} m ↦ True)).preimage
        (stdSimplex.isoNerve m).hom := by
  ext d s
  exact iff_of_true trivial (fun _ ↦ trivial)

private def boundaryToBounded (m : ℕ) : (common.{u} m : SSet) ⟶ BoundedJoinLabel.bounded m :=
  Subcomplex.homOfLE (inf_le_left : common m ≤ layout m) ≫ layoutToBounded m

/-- The common subcomplex is labelled through the exact boundary model. -/
theorem common_chart_takesBoundary {m d : ℕ} (hm : 0 < m) (σ : (common.{u} m : SSet) _⦋d⦌) :
    BoundedChartBoundary.TakesBoundary
      (BoundedJoinLabel.chart ((boundaryToBounded m).app _ σ)) := by
  let z := (compare m).inv.app (op ⦋d⦌) σ.val
  have hz : (compare m).hom.app (op ⦋d⦌) z = σ.val :=
    ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app (compare m).inv_hom_id (op ⦋d⦌)) σ.val
  have hσ : (compare m).hom.app (op ⦋d⦌) z ∈ (boundaryPart m).obj (op ⦋d⦌) := hz.symm ▸ σ.prop.2
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have he : JoinRangeCells.range (⨆ k : Fin m, simplicialCubeUpperFace.{u} k) (⊤ : (right m).Subcomplex) =
      ⨆ k : Fin m, JoinRangeCells.range (simplicialCubeUpperFace k) ⊤ :=
    JoinRangeCells.range_iSup_left _ _
  rw [boundaryPart, he] at hσ
  simp only [Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion] at hσ
  intro x y hx hy
  change Color (z.obj x.down) = ⊥ at hx
  change Color (z.obj y.down) = ⊤ at hy
  rcases hσ with ((hEnd | hStart) | ⟨k, hUpper⟩) | ⟨k, hLower⟩
  · rw [top_eq_nerve, oppositeFace_eq] at hEnd
    have he := (compare_join_range _ _ z).1 hEnd y.down
    cases hy' : z.obj y.down with
    | left S =>
      rw [hy'] at hy
      exact (bot_ne_top hy).elim
    | right p =>
      rw [hy'] at he hy
      have hp : p.down = Fin.last m := by
        apply Fin.ext
        rw [Fin.val_last]
        have hh := congrArg (fun k : Vertices.{u} m ↦ k.down.val) hy
        change p.down.val + 1 = m + 1 at hh
        omega
      exact (he hp).elim
  · rw [bot_eq_nerve, real_top_eq] at hStart
    have he := (compare_join_range _ _ z).1 hStart x.down
    cases hx' : z.obj x.down with
    | left S => rw [hx'] at he; exact he.elim
    | right p =>
      rw [hx'] at hx
      have hh := congrArg (fun k : Vertices.{u} m ↦ k.down.val) hx
      change p.down.val + 1 = 0 at hh
      omega
  · rw [upper_eq, real_top_eq] at hUpper
    let i : ULift.{u} (Fin m) := ⟨k⟩
    refine Or.inl ⟨interiorVertex i, (interiorVertex_bounds i).1, (interiorVertex_bounds i).2, ?_⟩
    have he := (compare_join_range _ _ z).1 hUpper x.down
    change interiorVertex i ∈ Marks (z.obj x.down)
    cases hx' : z.obj x.down with
    | left S =>
      rw [hx'] at he
      exact ⟨i, he, rfl⟩
    | right p =>
      rw [hx'] at hx
      have hh := congrArg (fun k : Vertices.{u} m ↦ k.down.val) hx
      change p.down.val + 1 = 0 at hh
      omega
  · rw [lower_eq, oppositeFace_eq] at hLower
    let i : ULift.{u} (Fin m) := ⟨k⟩
    refine Or.inr ⟨interiorVertex i, (interiorVertex_bounds i).1, (interiorVertex_bounds i).2,
      ?_, ?_⟩
    · intro v h
      change Color (z.obj v.down) = interiorVertex i at h
      have he := (compare_join_range _ _ z).1 hLower v.down
      cases hv : z.obj v.down with
      | left S =>
        rw [hv] at h
        exact (interiorVertex_bounds i).1.ne' h.symm
      | right p =>
        rw [hv] at h he
        have hp : p.down = k.castSucc := by
          apply Fin.ext
          have hh := congrArg (fun v : Vertices.{u} m ↦ v.down.val) h
          change p.down.val + 1 = k.val+1 at hh
          change p.down.val = k.val
          omega
        exact he hp
    · intro v h
      change interiorVertex i ∈ Marks (z.obj v.down) at h
      have he := (compare_join_range _ _ z).1 hLower v.down
      cases hv : z.obj v.down with
      | left S =>
        rw [hv] at h he
        obtain ⟨k', hk', hki⟩ := h
        have hi : k' = i := interiorVertex_injective hki
        exact he (show i ∈ S by rwa [← hi])
      | right p =>
        rw [hv] at h
        exact h.elim

end

end BoundedJoinGeometry
