module

import all LeanFormalizations.Quasicategories.NerveJoin
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import all HigherToposTheory.Chapter5.RawCoherentBoundary.JoinRangeCells

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace JoinObjectPredicates

universe u

noncomputable section

variable {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]

def subcomplex (P : ObjectProperty C) : (nerve C).Subcomplex where
  obj _ := {σ | ∀ k, P (σ.obj k)}
  map f _ h := fun k ↦ h (f.unop.toOrderHom k)

theorem mem_range_iff (F : C ⥤ D) [F.Full] [F.Faithful] {d : SimplexCategoryᵒᵖ}
    (σ : (nerve D).obj d) :
    σ ∈ (Subcomplex.range (nerveMap F)).obj d ↔ ∀ k, ∃ x, F.obj x = σ.obj k := by
  constructor
  · rintro ⟨τ, rfl⟩ k
    exact ⟨τ.obj k, rfl⟩
  · intro h
    exact LeanFormalizations.Quasicategories.lift_chain F σ h

theorem range_ι (P : ObjectProperty C) : Subcomplex.range (nerveMap P.ι) = subcomplex P := by
  ext d σ
  rw [mem_range_iff]
  exact ⟨fun h k ↦ let ⟨x, hx⟩ := h k; hx ▸ x.property, fun h k ↦ ⟨⟨σ.obj k, h k⟩, rfl⟩⟩

private instance mapPair_full (F : C ⥤ D) {G₀ G₁ : Type u} [Category.{u} G₀] [Category.{u} G₁]
    (G : G₀ ⥤ G₁) [F.Full] [G.Full] : (Join.mapPair F G).Full where
  map_surjective := by
    rintro (x | x) (y | y) h
    · obtain ⟨f, hf⟩ := F.map_surjective h.down
      exact ⟨ULift.up f, congrArg ULift.up hf⟩
    · exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
    · exact h.elim
    · obtain ⟨f, hf⟩ := G.map_surjective h.down
      exact ⟨ULift.up f, congrArg ULift.up hf⟩

private instance mapPair_faithful (F : C ⥤ D) {G₀ G₁ : Type u}
    [Category.{u} G₀] [Category.{u} G₁] (G : G₀ ⥤ G₁) [F.Faithful] [G.Faithful] :
    (Join.mapPair F G).Faithful where
  map_injective := by
    rintro (x | x) (y | y) f g h
    · exact ULift.ext (F.map_injective (congrArg ULift.down h))
    · exact Subsingleton.elim _ _
    · exact f.elim
    · exact ULift.ext (G.map_injective (congrArg ULift.down h))

private theorem mapPair_obj_range (P : ObjectProperty C) (Q : ObjectProperty D) (x : Join C D) :
    (∃ y, (Join.mapPair P.ι Q.ι).obj y = x) ↔
      match x with
      | .left c => P c
      | .right d => Q d := by
  cases x with
  | left c =>
    constructor
    · rintro ⟨(x | x), h⟩
      · exact Join.left.inj h ▸ x.property
      · cases h
    · intro h
      exact ⟨Join.left ⟨c, h⟩, rfl⟩
  | right d =>
    constructor
    · rintro ⟨(x | x), h⟩
      · cases h
      · exact Join.right.inj h ▸ x.property
    · intro h
      exact ⟨Join.right ⟨d, h⟩, rfl⟩

private theorem augMem_subcomplex {A : Type u} [Category.{u} A] (P : ObjectProperty A)
    {d : AugmentedSimplexCategoryᵒᵖ} (p : (terminalAugmentation.obj (nerve A)).obj d) :
    JoinRangeCells.augMem (subcomplex P) p ↔
      p ∈ Set.range ((terminalAugmentation.map (nerveMap P.ι)).app d) := by
  obtain ⟨d⟩ := d
  cases d with
  | star =>
    exact iff_of_true (JoinRangeCells.augMem_empty _ _) ⟨p, rfl⟩
  | of d =>
    refine (JoinRangeCells.augMem_of (subcomplex P) d p).trans ?_
    rw [← range_ι]
    rfl

/-- A joined face cut out by object predicates is read on the objects of
the actual ordinal chain in the ordinary categorical join. -/
theorem join_range_iff (P : ObjectProperty C) (Q : ObjectProperty D) {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (Join C D)).obj d) :
    (nerveJoinIso C D).hom.app d σ ∈
      (JoinRangeCells.range (subcomplex P) (subcomplex Q)).obj d ↔
    ∀ k, match σ.obj k with
      | .left c => P c
      | .right c => Q c := by
  obtain ⟨⟨c, p⟩, hp⟩ := (simplicialJoinDegreeEquiv (nerve C) (nerve D) d).surjective
    ((nerveJoinIso C D).hom.app d σ)
  rw [← hp, JoinRangeCells.mem_range_iff, augMem_subcomplex, augMem_subcomplex]
  have h := simplicialJoin_map_mem_range_iff (nerveMap P.ι) (nerveMap Q.ι) d c p
  rw [← h, hp]
  have he : (nerveJoinIso C D).hom.app d σ ∈
      Set.range ((simplicialJoinBifunctor.map (nerveMap P.ι ×ₘ nerveMap Q.ι)).app d) ↔
        σ ∈ (Subcomplex.range (nerveMap (Join.mapPair P.ι Q.ι))).obj d := by
    have hn := NatTrans.congr_app (nerveJoinIso_naturality P.ι Q.ι) d
    constructor
    · rintro ⟨τ, hτ⟩
      let τ' := (nerveJoinIso P.FullSubcategory Q.FullSubcategory).inv.app d τ
      refine ⟨τ', ?_⟩
      apply injective_of_mono ((nerveJoinIso C D).hom.app d)
      have H := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) hn τ'
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at H
      have Hτ : (nerveJoinIso P.FullSubcategory Q.FullSubcategory).hom.app d τ' = τ :=
        ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
          (NatTrans.congr_app (Iso.inv_hom_id (nerveJoinIso P.FullSubcategory Q.FullSubcategory)) d) τ
      rw [Hτ] at H
      exact H.trans hτ
    · rintro ⟨τ, rfl⟩
      refine ⟨(nerveJoinIso P.FullSubcategory Q.FullSubcategory).hom.app d τ, ?_⟩
      exact (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) hn τ).symm
  rw [he, mem_range_iff]
  exact forall_congr' fun k ↦ mapPair_obj_range P Q (σ.obj k)

end

end JoinObjectPredicates
