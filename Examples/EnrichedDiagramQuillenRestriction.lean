module

import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
import Mathlib.CategoryTheory.Presentable.Type

/-! Restrict a growing finite-set diagram along the nonidentity inclusion `[1] → [2]`. -/

open CategoryTheory Category MonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.Examples.EnrichedDiagramQuillenRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false

private local instance : EnrichedOrdinaryCategory (Type 0) (Type 0) where
  toEnrichedCategory := enrichedCategoryTypeOfCategory (Type 0)
  homEquiv :=
    { toFun := fun f ↦ ↾fun _ ↦ f
      invFun := fun f ↦ f PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext ⟨⟩; rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

private local instance : EnrichedCategory (Type 0) (Fin 2) :=
  enrichedCategoryTypeOfCategory (Fin 2)

private local instance : EnrichedCategory (Type 0) (Fin 3) :=
  enrichedCategoryTypeOfCategory (Fin 3)

private def tensors : EnrichedTensors (Type 0) (Type 0) where
  tensor X K := K × X
  unit X K := ↾fun k ↦ (show X ⟶ (K × X) from ↾fun x ↦ (k, x))
  represents X Y K L := (show (L ⟶ ((K × X) ⟶ Y)) ≃ ((K × L) ⟶ (X ⟶ Y)) from
    { toFun := fun f ↦ ↾fun kl ↦ (show X ⟶ Y from ↾fun x ↦ f kl.2 (kl.1, x))
      invFun := fun g ↦ ↾fun l ↦ (show (K × X) ⟶ Y from ↾fun kx ↦ g (kx.1, l) kx.2)
      left_inv := by intro f; ext l ⟨k, x⟩; rfl
      right_inv := by intro g; ext ⟨k, l⟩ x; rfl }).bijective

private def cotensors : EnrichedCotensors (Type 0) (Type 0) where
  cotensor Y K := K → Y
  counit Y K := ↾fun k ↦ (show (K → Y) ⟶ Y from ↾fun g ↦ g k)
  represents Y X K L := (show (L ⟶ (X ⟶ (K → Y))) ≃ ((L × K) ⟶ (X ⟶ Y)) from
    { toFun := fun f ↦ ↾fun lk ↦ (show X ⟶ Y from ↾fun x ↦ f lk.1 x lk.2)
      invFun := fun g ↦ ↾fun l ↦ (show X ⟶ (K → Y) from ↾fun x k ↦ g (l, k) x)
      left_inv := by intro f; ext l x k; rfl
      right_inv := by intro g; ext ⟨l, k⟩ x; rfl }).bijective

private abbrev inclusion : Fin 2 ⥤ Fin 3 where
  obj := Fin.succ
  map e := homOfLE (Nat.succ_le_succ (leOfHom e))

private abbrev stages : Fin 3 ⥤ Type where
  obj j := Fin (j.val + 1)
  map e := ↾Fin.castLE (Nat.succ_le_succ (leOfHom e))
  map_id _ := by ext j; rfl
  map_comp _ _ := by ext j; rfl

private abbrev index : EnrichedFunctor (Type 0) (Fin 2) (Fin 3) :=
  enrichedFunctorTypeEquivFunctor.symm inclusion

private abbrev diagram : EnrichedFunctorCategory (Type 0) (Fin 3) (Type 0) :=
  of (enrichedFunctorTypeEquivFunctor.symm stages)

private abbrev zeroTransformation : diagram ⟶ diagram :=
  homOfOrdinaryComponents
    (fun j ↦ show Fin (j.val + 1) ⟶ Fin (j.val + 1) from ↾fun _ ↦ 0) (by
      intro x y
      apply ConcreteCategory.hom_ext
      intro e
      apply ConcreteCategory.hom_ext
      intro j
      apply Fin.ext
      rfl)

private abbrev step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- Restriction sends the original moving edge to the inclusion of the
second finite set into the third, carrying its element of value one. -/
example :
    ((show Fin 2 ⟶ Fin 3 from (((restriction (Type 0) index).obj diagram).toEnrichedFunctor.map
      (0 : Fin 2) 1) step) 1).val = 1 := rfl

/-- The left mate recovers the actual restricted zero transformation by the
unit formula, sending the element of value one to the distinct value zero. -/
example :
    let R := restriction (Type 0) index
    let adj := extensionLeftAdjunction tensors cotensors index
    let b := (adj.homEquiv (R.obj diagram) diagram).symm (R.map zeroTransformation)
    (show Fin 2 ⟶ Fin 2 from component (adj.unit.app (R.obj diagram) ≫ R.map b) (0 : Fin 2)) 1 = 0 := by
  intro R adj b
  have h : adj.unit.app (R.obj diagram) ≫ R.map b = R.map zeroTransformation := by
    exact (adj.homEquiv_unit _ _ b).symm.trans
      ((adj.homEquiv (R.obj diagram) diagram).apply_symm_apply (R.map zeroTransformation))
  erw [h, restriction_map_component, component_homOfOrdinaryComponents]
  rfl

/-- The right mate recovers the same actual component at the other end of the
moving edge by the counit formula on the three-element set. -/
example :
    let R := restriction (Type 0) index
    let adj := extensionRightAdjunction tensors cotensors index
    let b := (adj.homEquiv diagram (R.obj diagram)) (R.map zeroTransformation)
    (show Fin 3 ⟶ Fin 3 from component (R.map b ≫ adj.counit.app (R.obj diagram)) (1 : Fin 2)) 1 = 0 := by
  intro R adj b
  have h : R.map b ≫ adj.counit.app (R.obj diagram) = R.map zeroTransformation := by
    exact (adj.homEquiv_counit _ _ b).symm.trans
      ((adj.homEquiv diagram (R.obj diagram)).symm_apply_apply (R.map zeroTransformation))
  erw [h, restriction_map_component, component_homOfOrdinaryComponents]
  rfl

end

end HigherToposTheory.Examples.EnrichedDiagramQuillenRestriction
