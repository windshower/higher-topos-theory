module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinLabel
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.StandardFatPointJoinEquivalence
import all HigherToposTheory.Chapter5.RawCoherentBoundary.CollapsedJoinProjection

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (fst snd lift comp_lift)
open scoped Simplicial

namespace BoundedColorDeformation

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Mask (m : ℕ) := BoundedJoinLabel.Mask.{u} m
private abbrev Physical (m : ℕ) := BoundedJoinLabel.Physical.{u} m
private abbrev Label (m : ℕ) := BoundedJoinLabel.Label.{u} m
private abbrev bounded (m : ℕ) := BoundedJoinLabel.bounded.{u} m
private abbrev I := (Δ[1] : SSet.{u})

private abbrev fromBottom (m : ℕ) : Mask.{u} m ⥤ Mask.{u} m :=
  (CategoryTheory.Functor.const _).obj ∅

private def bottomToId (m : ℕ) : fromBottom.{u} m ⟶ 𝟭 (Mask.{u} m) where
  app _ := homOfLE (Set.empty_subset _)

private abbrev K₀ (m : ℕ) := Join.mapPair (fromBottom.{u} m) (𝟭 (Physical.{u} m))
private abbrev K₁ (m : ℕ) := Join.mapPair (𝟭 (Mask.{u} m)) (𝟭 (Physical.{u} m))
private abbrev α (m : ℕ) := Join.mapWhiskerRight (bottomToId.{u} m) (𝟭 (Physical.{u} m))
private abbrev H (m : ℕ) : nerve (Label.{u} m) ⊗ I.{u} ⟶ nerve (Label.{u} m) :=
  nerveNatTransCylinder (α m)

private instance label_isThin (m : ℕ) : Quiver.IsThin (Label.{u} m) := fun x y ↦ by
  cases x <;> cases y
  · exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
  · exact ⟨fun _ _ ↦ Subsingleton.elim (α := PUnit) _ _⟩
  · exact ⟨fun f _ ↦ f.elim⟩
  · exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩

private theorem K₁_eq (m : ℕ) : K₁.{u} m = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) ?_
  rintro (x | x) (y | y) f
  · apply ULift.ext
    apply Subsingleton.elim
  · exact @Subsingleton.elim PUnit inferInstance _ _
  · exact f.elim
  · apply ULift.ext
    apply Subsingleton.elim

private theorem H_obj {m d : ℕ} (x : (nerve (Label.{u} m)) _⦋d⦌) (t : I.{u} _⦋d⦌)
    (k : Fin (d+1)) :
    ((H m).app _ (x,t)).obj k = if t k = 0 then (K₀ m).obj (x.obj k) else x.obj k := by
  have he := nerveNatTransCylinder_eq (α.{u} m)
  change ((nerveNatTransCylinder (α.{u} m)).app _ (x,t)).obj k = _
  rw [he]
  simp only [NatTrans.comp_app]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, nerveProdComparison_app]
  change (natTransCylinderFunctor (α m)).obj (x.obj k, ⟨t k⟩) = _
  generalize t k = l
  fin_cases l
  · exact natTransCylinderFunctor_obj_zero (α m) _
  · change (natTransCylinderFunctor (α m)).obj (x.obj k, ULift.up 1) =
      if (1 : Fin 2) = 0 then _ else _
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact (natTransCylinderFunctor_obj_one (α m) (x.obj k)).trans
      (congrArg (fun F : Label m ⥤ Label m ↦ F.obj (x.obj k)) (K₁_eq m))

private theorem K₀_color {m : ℕ} (x : Label.{u} m) :
    BoundedJoinLabel.color ((K₀ m).obj x) = BoundedJoinLabel.color x := by
  cases x <;> rfl

private theorem K₀_marks {m : ℕ} (x : Label.{u} m) :
    BoundedJoinLabel.marks ((K₀ m).obj x) = ∅ := by
  cases x with
  | left s =>
    change HigherToposTheory.CoherentBoundary.interiorVertex '' (∅ : Mask.{u} m) = _
    exact Set.image_empty _
  | right p => rfl

private theorem H_bounded {m d : ℕ}
    (x : (bounded.{u} m : SSet.{u}) _⦋d⦌) (t : I.{u} _⦋d⦌) :
    (H m).app _ (x.val,t) ∈ (bounded m).obj (op ⦋d⦌) := by
  intro v k hk w hw
  rw [H_obj] at hk hw ⊢
  have hcolor : BoundedJoinLabel.color
      (if t w = 0 then (K₀ m).obj (x.val.obj w) else x.val.obj w) =
      BoundedJoinLabel.color (x.val.obj w) := by split <;> simp only [K₀_color]
  rw [hcolor] at hw ⊢
  split at hk
  · rw [K₀_marks] at hk
    exact hk.elim
  · exact x.prop v k hk w hw

/-- Contract only the virtual masks to the empty mask. This is a
simplicial homotopy through bounded charts. -/
def deformation (m : ℕ) : (bounded.{u} m : SSet.{u}) ⊗ I ⟶ bounded m :=
  (bounded m).lift (((bounded m).ι ⊗ₘ 𝟙 _) ≫ H m) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨x,t⟩, rfl⟩
    exact H_bounded x t)

private def virtualBase (m : ℕ) : simplicialCube.{u} m ⟶ (bounded m : SSet.{u}) :=
  (bounded m).lift (nerveMap (Join.inclLeft (Mask.{u} m) (Physical.{u} m))) (by
    rintro d _ ⟨σ, rfl⟩
    intro v k hv w hw
    exact (lt_irrefl _ hw).elim)

private theorem virtualBase_ι (m : ℕ) :
    virtualBase.{u} m ≫ (bounded m).ι = nerveMap (Join.inclLeft (Mask.{u} m) (Physical.{u} m)) :=
  Subcomplex.lift_ι ..

private abbrev closed (m : ℕ) := CollapsedJoinProjection.collapse (virtualBase.{u} m)

private abbrev q (m : ℕ) : (bounded.{u} m : SSet.{u}) ⟶ closed.{u} m := pushout.inl _ _

private abbrev src (m : ℕ) : (Δ[0] : SSet.{u}) ⟶ closed.{u} m := pushout.inr _ _

private abbrev tp := SSet.stdSimplex.isTerminalObj₀.{u}

/-- The deformation induces a pointwise constant homotopy after the
virtual block is collapsed. This is the raw reason for the color
projection being a categorical equivalence. -/
def closedDeformation (m : ℕ) : closed.{u} m ⊗ I ⟶ closed.{u} m := by
  let F := tensorRight (I : SSet.{u})
  letI : PreservesColimits F := preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight I)
  let po := (IsPushout.of_hasPushout (virtualBase.{u} m) (tp.from (simplicialCube m))).map F
  refine po.desc (deformation m ≫ q m) (fst _ _ ≫ src m) ?_
  let baseH : simplicialCube.{u} m ⊗ I ⟶ simplicialCube.{u} m :=
    nerveNatTransCylinder (bottomToId m)
  have hn : (virtualBase m ▷ I) ≫ deformation m = baseH ≫ virtualBase m := by
    apply (cancel_mono (bounded m).ι).1
    have hLift : deformation.{u} m ≫ (bounded m).ι = ((bounded m).ι ⊗ₘ 𝟙 _) ≫ H m :=
      Subcomplex.lift_ι ..
    have hwh : (virtualBase m ▷ I) ≫ ((bounded m).ι ⊗ₘ 𝟙 I) =
        ((virtualBase m ≫ (bounded m).ι) ▷ I) := by
      change (virtualBase m ⊗ₘ 𝟙 I) ≫ ((bounded m).ι ⊗ₘ 𝟙 I) = _
      rw [tensorHom_comp_tensorHom, Category.id_comp]
      rfl
    rw [Category.assoc, hLift, ← Category.assoc, hwh, virtualBase_ι,
      Category.assoc baseH, virtualBase_ι]
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t⟩
    change (nerve (Mask.{u} m)) _⦋d⦌ at x
    apply nerve.ext_of_isThin (C := Label.{u} m)
    funext k
    change ((H m).app _ (x ⋙ Join.inclLeft (Mask m) (Physical m),t)).obj k =
      Join.left ((baseH.app _ (x,t)).obj k)
    rw [H_obj (x := x ⋙ Join.inclLeft (Mask m) (Physical m)) (t := t) (k := k)]
    dsimp only [baseH]
    rw [nerveNatTransCylinder_eq]
    simp only [NatTrans.comp_app]
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, nerveProdComparison_app]
    change (if t k = 0 then _ else _) = Join.left
      ((natTransCylinderFunctor (bottomToId m)).obj (x.obj k, ⟨t k⟩))
    generalize t k = l
    fin_cases l
    · exact congrArg Join.left (natTransCylinderFunctor_obj_zero (bottomToId m) _).symm
    · change (if (1 : Fin 2) = 0 then _ else _) = _
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      exact congrArg Join.left (natTransCylinderFunctor_obj_one (bottomToId m) _).symm
  change (virtualBase m ▷ I) ≫ deformation m ≫ q m = _
  rw [← Category.assoc, hn, Category.assoc, pushout.condition, ← Category.assoc]
  rw [← Category.assoc]
  exact congrArg (fun x : simplicialCube.{u} m ⊗ I ⟶ (Δ[0] : SSet.{u}) ↦ x ≫ src m) (tp.hom_ext _ _)

private abbrev Unit := ULift.{u} (Fin 1)
private abbrev ColorLabel (m : ℕ) := Join Unit.{u} (Physical.{u} m)
private abbrev forgetMask (m : ℕ) : Mask.{u} m ⥤ Unit.{u} :=
  (CategoryTheory.Functor.const _).obj ⟨0⟩
private abbrev insertMask (m : ℕ) : Unit.{u} ⥤ Mask.{u} m :=
  (CategoryTheory.Functor.const _).obj ∅
private abbrev F (m : ℕ) := Join.mapPair (forgetMask.{u} m) (𝟭 (Physical.{u} m))
private abbrev G (m : ℕ) := Join.mapPair (insertMask.{u} m) (𝟭 (Physical.{u} m))

private instance colorLabel_isThin (m : ℕ) : Quiver.IsThin (ColorLabel.{u} m) := fun x y ↦ by
  cases x <;> cases y
  · exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
  · exact ⟨fun _ _ ↦ Subsingleton.elim (α := PUnit) _ _⟩
  · exact ⟨fun f _ ↦ f.elim⟩
  · exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩

private def p₀ (m : ℕ) : (bounded.{u} m : SSet.{u}) ⟶ nerve (ColorLabel.{u} m) :=
  (bounded m).ι ≫ nerveMap (F m)

private def s₀ (m : ℕ) : nerve (ColorLabel.{u} m) ⟶ (bounded.{u} m : SSet.{u}) :=
  (bounded m).lift (nerveMap (G m)) (by
    rintro d _ ⟨σ, rfl⟩
    intro v k hk
    change k ∈ BoundedJoinLabel.marks ((G m).obj (σ.obj v)) at hk
    cases h : σ.obj v with
    | left a =>
      rw [h] at hk
      exact (K₀_marks (Join.left (∅ : Mask m)) ▸ hk).elim
    | right a =>
      rw [h] at hk
      exact hk.elim)

private theorem G_F (m : ℕ) : G.{u} m ⋙ F m = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  cases x with
  | left c => exact congrArg Join.left (Subsingleton.elim _ _)
  | right c => rfl

private theorem F_G (m : ℕ) : F.{u} m ⋙ G m = K₀ m := by
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private def sourceColor (m : ℕ) : (Δ[0] : SSet.{u}) ⟶ nerve (ColorLabel.{u} m) :=
  SSet.const ((CategoryTheory.Functor.const _).obj (Join.left ⟨0⟩))

private theorem sourceColor_app {m d : ℕ} (x : (Δ[0] : SSet.{u}) _⦋d⦌) :
    (sourceColor m).app _ x = (CategoryTheory.Functor.const _).obj (Join.left ⟨0⟩) := by
  apply nerve.ext_of_isThin
  rfl

/-- Projection of the collapsed bounded join to its two color blocks. -/
def projection (m : ℕ) : closed.{u} m ⟶ nerve (ColorLabel.{u} m) :=
  pushout.desc (p₀ m) (sourceColor m) (by
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext k
    change (F m).obj (Join.left (x.obj k)) = ((sourceColor m).app _ ((tp.from (simplicialCube m)).app (op ⦋d⦌) x)).obj k
    rw [sourceColor_app]
    rfl)

private abbrev sectionMap (m : ℕ) : nerve (ColorLabel.{u} m) ⟶ closed.{u} m := s₀ m ≫ q m

private theorem section_projection (m : ℕ) :
    sectionMap.{u} m ≫ projection m = 𝟙 _ := by
  change (s₀ m ≫ q m) ≫ projection m = _
  rw [Category.assoc, show q.{u} m ≫ projection m = p₀ m from pushout.inl_desc ..]
  change s₀ m ≫ (bounded m).ι ≫ nerveMap (F m) = _
  rw [← Category.assoc, show s₀ m ≫ (bounded m).ι = nerveMap (G m) from Subcomplex.lift_ι .., ← show nerveMap (G m ⋙ F m) = nerveMap (G m) ≫ nerveMap (F m) from rfl, G_F]
  rfl

private theorem H_end₀ (m : ℕ) :
    SSet.ι₀ ≫ deformation.{u} m = p₀ m ≫ s₀ m := by
  apply (cancel_mono (bounded m).ι).1
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply nerve.ext_of_isThin
  funext k
  change ((H m).app _ (x.val, stdSimplex.const 1 0 _)).obj k = (G m).obj ((F m).obj (x.val.obj k))
  rw [H_obj]
  change (K₀ m).obj (x.val.obj k) = (G m).obj ((F m).obj (x.val.obj k))
  exact congrArg (fun K : Label m ⥤ Label m ↦ K.obj (x.val.obj k)) (F_G m).symm

private theorem H_end₁ (m : ℕ) :
    SSet.ι₁ ≫ deformation.{u} m = 𝟙 _ := by
  apply (cancel_mono (bounded m).ι).1
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply nerve.ext_of_isThin
  funext k
  change ((H m).app _ (x.val, stdSimplex.const 1 1 _)).obj k = x.val.obj k
  rw [H_obj]
  change (if (1 : Fin 2) = 0 then _ else _) = _
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

theorem cubeTerminal_epi (m : ℕ) : Epi (tp.{u}.from (simplicialCube.{u} m)) := by
  let s : (Δ[0] : SSet.{u}) ⟶ simplicialCube.{u} m :=
    SSet.const ((CategoryTheory.Functor.const _).obj (∅ : Mask m))
  exact epi_of_epi_fac (f := s) (tp.hom_ext (s ≫ tp.from _) (𝟙 _))

private theorem q_epi (m : ℕ) : Epi (q.{u} m) :=
  (IsPushout.of_hasPushout (virtualBase.{u} m) (tp.{u}.from (simplicialCube.{u} m))).epi_inl_of_epi
    (by exact cubeTerminal_epi m)

@[reassoc]
private theorem q_whisker_H (m : ℕ) : (q.{u} m ▷ I) ≫ closedDeformation m = deformation m ≫ q m :=
  IsPushout.inl_desc ..

@[reassoc]
private theorem src_whisker_H (m : ℕ) : (src.{u} m ▷ I) ≫ closedDeformation m = fst _ _ ≫ src m :=
  IsPushout.inr_desc ..

private theorem closedEnd₀ (m : ℕ) :
    SSet.ι₀ ≫ closedDeformation.{u} m = projection m ≫ sectionMap m := by
  have := q_epi.{u} m
  apply (cancel_epi (q m)).1
  rw [← SSet.ι₀_comp_assoc, q_whisker_H, ← Category.assoc, H_end₀, ← Category.assoc]
  change (p₀ m ≫ s₀ m) ≫ q m = (q m ≫ projection m) ≫ (s₀ m ≫ q m)
  rw [show q.{u} m ≫ projection m = p₀ m from pushout.inl_desc .., Category.assoc]

private theorem closedEnd₁ (m : ℕ) :
    SSet.ι₁ ≫ closedDeformation.{u} m = 𝟙 _ := by
  have := q_epi.{u} m
  apply (cancel_epi (q m)).1
  rw [← SSet.ι₁_comp_assoc, q_whisker_H, ← Category.assoc, H_end₁,
    Category.id_comp, Category.comp_id]

private abbrev atVertex {A : SSet.{u}} (a : A _⦋0⦌) : I.{u} ⟶ A ⊗ I.{u} :=
  lift (SSet.const a) (𝟙 I)

private theorem closedPoint (m : ℕ) (a : (closed.{u} m) _⦋0⦌) :
    atVertex a ≫ closedDeformation m = SSet.const a := by
  have := q_epi.{u} m
  have hs := (CategoryTheory.epi_iff_surjective ((q m).app (op ⦋0⦌))).1 inferInstance
  obtain ⟨x,hx⟩ := hs a
  rw [← hx]
  have hw : atVertex ((q m).app _ x) =
      atVertex x ≫ (q m ▷ I) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [atVertex]
    · simp [atVertex]
  rw [hw, Category.assoc, q_whisker_H, ← Category.assoc, ← SSet.const_comp]
  cases hx' : x.val.obj 0 with
  | left S =>
    let v : simplicialCube.{u} m _⦋0⦌ := (CategoryTheory.Functor.const (Fin 1)).obj S
    have h : (virtualBase m).app (op ⦋0⦌) v = x := by
      apply Subtype.ext
      apply nerve.ext_of_isThin
      funext k
      change Fin 1 at k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      exact hx'.symm
    have he : SSet.const x ≫ q m = (tp.from (I : SSet.{u})) ≫ src m := by
      rw [← h, ← SSet.const_comp, Category.assoc, pushout.condition, ← Category.assoc]
      exact congrArg (· ≫ src m) (tp.hom_ext _ _)
    rw [← h]
    have hl : atVertex ((virtualBase m).app _ v) =
        atVertex v ≫ (virtualBase m ▷ I) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [atVertex]
      · simp [atVertex]
    rw [hl, h, Category.assoc, Category.assoc, ← q_whisker_H,
      ← Category.assoc (virtualBase m ▷ I)]
    have hr : (virtualBase.{u} m ▷ I.{u}) ≫ q.{u} m ▷ I.{u} =
        (tp.{u}.from (simplicialCube.{u} m) ▷ I.{u}) ≫ src.{u} m ▷ I.{u} := by
      rw [← comp_whiskerRight, pushout.condition, comp_whiskerRight]
    rw [hr, Category.assoc (tp.{u}.from (simplicialCube.{u} m) ▷ I.{u}), src_whisker_H, he]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ src m) (tp.hom_ext _ _)
  | right S =>
    have h : atVertex x ≫ deformation m = SSet.const x := by
      apply (cancel_mono (bounded m).ι).1
      apply SSet.hom_ext
      rintro ⟨⟨d⟩⟩
      apply ConcreteCategory.hom_ext
      intro t
      apply nerve.ext_of_isThin
      funext k
      change ((H m).app _ ((CategoryTheory.Functor.const _).obj (x.val.obj 0),t)).obj k =
        x.val.obj 0
      rw [H_obj, hx']
      exact ite_self _
    rw [h]

theorem projection_categorical (m : ℕ) : categoricalEquivalences (projection.{u} m) := by
  let A := closed.{u} m
  let H : I.{u} ⊗ A ⟶ A := (β_ I A).hom ≫ closedDeformation m
  have flipTwice : (β_ A I).hom ≫ (β_ I A).hom = 𝟙 _ := SymmetricCategory.symmetry A I
  refine (categoricalEquivalences_of_vertex_constant_deformation (section_projection m) H ?_ ?_ ?_).1
  · dsimp only [H]
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, reassoc_of% flipTwice]
    exact closedEnd₀ m
  · dsimp only [H]
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, reassoc_of% flipTwice]
    exact closedEnd₁ m
  · intro a
    let t : (Δ[0] : SSet.{u}) ⟶ A := SSet.const a
    have h : (I ◁ t) ≫ (β_ I A).hom = fst _ _ ≫ atVertex a := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [atVertex, t]
      · simp [atVertex]
        exact (CartesianMonoidalCategory.lift_snd _ _).symm
    dsimp only [H]
    rw [← Category.assoc, h, Category.assoc, closedPoint, SSet.comp_const, SSet.comp_const]

end

end BoundedColorDeformation
