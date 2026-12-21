module

import LeanFormalizations.Quasicategories.CofinalRestriction
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CubeFaceDeformation

universe u

noncomputable section

private abbrev Mask (m : ℕ) := Set (ULift.{u} (Fin m))
private abbrev cube (m : ℕ) := simplicialCube.{u} m
private abbrev interval := (Δ[1] : SSet.{u})

private def unionFunctor {m : ℕ} (K : Mask.{u} m) : Mask.{u} m ⥤ Mask.{u} m where
  obj S := S ∪ K
  map f := homOfLE (Set.union_subset_union_left _ (leOfHom f))

private def add {m : ℕ} (K : Mask.{u} m) : 𝟭 (Mask.{u} m) ⟶ unionFunctor K where
  app _ := homOfLE Set.subset_union_left

private abbrev H {m : ℕ} (K : Mask.{u} m) : cube.{u} m ⊗ interval ⟶ cube.{u} m :=
  nerveNatTransCylinder (add K)

private theorem eval {m : ℕ} (K : Mask.{u} m) {d : SimplexCategoryᵒᵖ}
    (p : (cube.{u} m).obj d) (t : interval.{u}.obj d) (l : Fin (d.unop.len + 1)) :
    ((H K).app d (p,t)).obj l =
      if stdSimplex.asOrderHom t l = 0 then p.obj l else p.obj l ∪ K := by
  have hH := nerveNatTransCylinder_eq (add K)
  change ((nerveNatTransCylinder (add K)).app d (p,t)).obj l = _
  rw [hH]
  simp only [NatTrans.comp_app]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, nerveProdComparison_app]
  change (natTransCylinderFunctor (add K)).obj (p.obj l,
      ((stdSimplex.isoNerve 1).hom.app d t).obj l) = _
  have h : ((stdSimplex.isoNerve.{u} 1).hom.app d t).obj l = ⟨stdSimplex.asOrderHom t l⟩ := rfl
  rw [h]
  generalize stdSimplex.asOrderHom t l = i
  fin_cases i
  · exact natTransCylinderFunctor_obj_zero (add K) _
  · change _ = if (1 : Fin 2) = 0 then _ else _
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact natTransCylinderFunctor_obj_one (add K) _

/-- Cubical masks containing only coordinates from the indicated set. -/
def supported {m : ℕ} (M : Mask.{u} m) : (cube.{u} m).Subcomplex where
  obj _ := {p | ∀ l, p.obj l ⊆ M}
  map f _ h := fun l ↦ h (f.unop.toOrderHom l)

private theorem stable_supported {m : ℕ} {M K : Mask.{u} m} (hK : K ⊆ M)
    {d : SimplexCategoryᵒᵖ} {p : (cube.{u} m).obj d} (hp : p ∈ (supported M).obj d)
    (t : interval.{u}.obj d) : (H K).app d (p,t) ∈ (supported M).obj d := by
  intro l
  rw [eval]
  split
  · exact hp l
  · exact Set.union_subset (hp l) hK

private def allUpper {m : ℕ} (M : Mask.{u} m) : (cube.{u} m).Subcomplex :=
  ⨆ k : { k : Fin m // ULift.up k ∈ M }, simplicialCubeUpperFace k.val

private def someLower {m : ℕ} (N : Mask.{u} m) : (cube.{u} m).Subcomplex :=
  ⨆ k : { k : Fin m // ULift.up k ∈ N }, simplicialCubeLowerFace k.val

/-- The set of facets used to attach a bounded join cell. -/
def attachmentFacets {m : ℕ} (M N : Mask.{u} m) : (cube.{u} m).Subcomplex :=
  supported M ⊓ (allUpper M ⊔ someLower N)

private theorem stable_attachmentFacets {m : ℕ} {M N : Mask.{u} m} {j : Fin m}
    (hj : ULift.up j ∈ M) (hj' : ULift.up j ∉ N) {d : SimplexCategoryᵒᵖ}
    {p : (cube.{u} m).obj d} (hp : p ∈ (attachmentFacets M N).obj d)
    (t : interval.{u}.obj d) :
    (H ({ULift.up j} : Mask.{u} m)).app d (p,t) ∈ (attachmentFacets M N).obj d := by
  simp only [attachmentFacets, Subfunctor.min_obj, Subfunctor.max_obj, allUpper, someLower,
    Subfunctor.iSup_obj, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion] at hp ⊢
  refine ⟨stable_supported (Set.singleton_subset_iff.mpr hj) hp.1 t, ?_⟩
  rcases hp.2 with ⟨⟨k, hk⟩, hp'⟩ | ⟨⟨k, hk⟩, hp'⟩
  · left
    refine ⟨⟨k,hk⟩, ?_⟩
    change ULift.up k ∈ ((H ({ULift.up j} : Mask.{u} m)).app d (p,t)).obj 0
    rw [eval]
    split
    · exact hp'
    · exact Or.inl hp'
  · right
    refine ⟨⟨k,hk⟩, ?_⟩
    change ULift.up k ∉ ((H ({ULift.up j} : Mask.{u} m)).app d (p,t)).obj (Fin.last _)
    rw [eval]
    split
    · exact hp'
    · rintro (h | h)
      · exact hp' h
      · exact hj' ((Set.mem_singleton_iff.mp h) ▸ hk)

private theorem end_attachmentFacets {m : ℕ} {M N : Mask.{u} m} {j : Fin m}
    (hj : ULift.up j ∈ M) {d : SimplexCategoryᵒᵖ}
    {p : (cube.{u} m).obj d} (hp : p ∈ (supported M).obj d) :
    (nerveMap (unionFunctor ({ULift.up j} : Mask.{u} m))).app d p ∈
      (attachmentFacets M N).obj d := by
  refine ⟨fun l ↦ Set.union_subset (hp l) (Set.singleton_subset_iff.mpr hj), Or.inl ?_⟩
  simp only [allUpper, Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨⟨j, hj⟩, Set.mem_union_right _ rfl⟩

private theorem rightAnodyne_of_union {m : ℕ} {A B : (cube.{u} m).Subcomplex}
    (h : A ≤ B) (K : Mask.{u} m)
    (hA : ∀ {d : SimplexCategoryᵒᵖ} {p : (cube.{u} m).obj d}, p ∈ A.obj d →
      ∀ t : interval.{u}.obj d, (H K).app d (p,t) ∈ A.obj d)
    (hB : ∀ {d : SimplexCategoryᵒᵖ} {p : (cube.{u} m).obj d}, p ∈ B.obj d →
      ∀ t : interval.{u}.obj d, (H K).app d (p,t) ∈ B.obj d)
    (hEnd : ∀ {d : SimplexCategoryᵒᵖ} {p : (cube.{u} m).obj d}, p ∈ B.obj d →
      (nerveMap (unionFunctor K)).app d p ∈ A.obj d) :
    rightAnodyneExtensions (Subcomplex.homOfLE h) := by
  let i : (A : SSet) ⟶ B := Subcomplex.homOfLE h
  let r : (B : SSet) ⟶ A :=
    A.lift (B.ι ≫ nerveMap (unionFunctor K)) (by
      rintro d _ ⟨p, rfl⟩
      exact hEnd p.prop)
  let a : (A : SSet) ⊗ interval ⟶ A := A.lift ((A.ι ⊗ₘ 𝟙 _) ≫ H K) (by
      rintro d _ ⟨⟨p,t⟩, rfl⟩
      exact hA p.prop t)
  let b : (B : SSet) ⊗ interval ⟶ B := B.lift ((B.ι ⊗ₘ 𝟙 _) ≫ H K) (by
      rintro d _ ⟨⟨p,t⟩, rfl⟩
      exact hB p.prop t)
  have ai : a ≫ A.ι = (A.ι ⊗ₘ 𝟙 _) ≫ H K := Subcomplex.lift_ι ..
  have bi : b ≫ B.ι = (B.ι ⊗ₘ 𝟙 _) ≫ H K := Subcomplex.lift_ι ..
  have ri : r ≫ A.ι = B.ι ≫ nerveMap (unionFunctor K) := Subcomplex.lift_ι ..
  have ia : i ≫ B.ι = A.ι := Subcomplex.homOfLE_ι h
  have h₀ := ι₀_nerveNatTransCylinder (add K)
  have h₁ := ι₁_nerveNatTransCylinder (add K)
  refine rightAnodyneExtensions_of_deformation i r b a ?_ ?_ ?_
  · apply (cancel_mono B.ι).1
    rw [Category.assoc, bi, Category.id_comp, ← Category.assoc]
    change (SSet.ι₀ ≫ B.ι ▷ interval) ≫ H K = _
    rw [SSet.ι₀_comp, Category.assoc, h₀]
    rfl
  · apply (cancel_mono B.ι).1
    rw [Category.assoc, bi, Category.assoc r, ia, ri, ← Category.assoc]
    change (SSet.ι₁ ≫ B.ι ▷ interval) ≫ H K = _
    rw [SSet.ι₁_comp, Category.assoc, h₁]
  · apply (cancel_mono B.ι).1
    rw [Category.assoc, bi, Category.assoc a, ia, ai, ← Category.assoc]
    change ((i ⊗ₘ 𝟙 interval) ≫ (B.ι ⊗ₘ 𝟙 interval)) ≫ H K = _
    rw [MonoidalCategory.tensorHom_comp_tensorHom, ia, Category.id_comp]


/-- Fill the free terminal coordinate. The other facial conditions persist
through the deformation, including lower conditions on any other coordinate. -/
theorem rightAnodyne_attachmentFacets {m : ℕ} {M N : Mask.{u} m} {j : Fin m}
    (hj : ULift.up j ∈ M) (hj' : ULift.up j ∉ N) :
    rightAnodyneExtensions (Subcomplex.homOfLE
      (inf_le_left : attachmentFacets M N ≤ supported M)) :=
  rightAnodyne_of_union inf_le_left {ULift.up j}
    (fun hp t ↦ stable_attachmentFacets hj hj' hp t)
    (fun hp t ↦ stable_supported (Set.singleton_subset_iff.mpr hj) hp t)
    (fun hp ↦ end_attachmentFacets hj hp)


end

end CubeFaceDeformation
