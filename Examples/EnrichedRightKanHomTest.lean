module

import HigherToposTheory.Chapter1.EnrichedRightKanHomTest
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! Represented Hom along the transposition of a two-object discrete index. -/

open CategoryTheory Category MonoidalCategory MonoidalClosed
open scoped MonoidalClosed
open HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.Examples.EnrichedRightKanHomTest

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def typeTensors : EnrichedTensors (Type 0) (Type 0) where
  tensor X K := X × K
  unit X K := ↾fun k ↦ (show X ⟶ X × K from ↾fun x ↦ (x, k))
  represents X Y K L := (show (L ⟶ ((X × K) ⟶ Y)) ≃ ((K × L) ⟶ (X ⟶ Y)) from
    { toFun := fun f ↦ ↾fun kl ↦ (show X ⟶ Y from ↾fun x ↦ f kl.2 (x, kl.1))
      invFun := fun g ↦ ↾fun l ↦ (show X × K ⟶ Y from ↾fun xk ↦ g (xk.2, l) xk.1)
      left_inv := by intro f; ext l ⟨x, k⟩; rfl
      right_inv := by intro g; ext ⟨k, l⟩ x; rfl }).bijective

private abbrev Idx := Discrete Bool

private local instance : EnrichedCategory (Type 0) Idx := enrichedCategoryTypeOfCategory Idx

private def swap : EnrichedFunctor (Type 0) Idx Idx :=
  enrichedFunctorTypeEquivFunctor.symm (Discrete.functor (fun b ↦ Discrete.mk (!b)))

private abbrev Diagrams := EnrichedFunctorCategory (Type 0) Idx (Type 0)

private abbrev restrict : Diagrams ⥤ Diagrams := homTestRestriction (Type 0) swap

private theorem swap_obj_involutive (x : Idx) : swap.obj (swap.obj x) = x := by
  rcases x with ⟨b⟩
  cases b <;> rfl

private theorem restricted_twice_obj (F : Diagrams) : (restrict ⋙ restrict).obj F = F := by
  have e : swap.comp (Type 0) (swap.comp (Type 0) F.toEnrichedFunctor) = F.toEnrichedFunctor := by
    refine EnrichedFunctor.ext (Type 0)
      (fun x ↦ congrArg F.toEnrichedFunctor.obj (swap_obj_involutive x)) ?_
    intro x y
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    cases x <;> cases y
    · rfl
    · apply ConcreteCategory.hom_ext
      intro k
      exact (Bool.false_ne_true k.eq).elim
    · apply ConcreteCategory.hom_ext
      intro k
      exact (Bool.false_ne_true k.eq.symm).elim
    · rfl
  exact congrArg of e

private theorem component_eqToHom {P Q : Diagrams} (h : P = Q) (x : Idx) :
    component (eqToHom h) x = eqToHom (congrArg (fun P ↦ P.toEnrichedFunctor.obj x) h) := by
  subst Q
  rw [eqToHom_refl, component_id, eqToHom_refl]

private def restrictedTwice : restrict ⋙ restrict ≅ 𝟭 Diagrams :=
  NatIso.ofComponents (fun F ↦ eqToIso (restricted_twice_obj F)) (by
    intro F G η
    apply ordinaryComponent_ext
    intro x
    simp only [Functor.comp_map, Functor.id_map, component_comp, eqToIso.hom,
      component_homTestRestriction_map, component_eqToHom]
    rcases x with ⟨b⟩
    cases b
    · change component η ⟨false⟩ ≫ 𝟙 _ = 𝟙 _ ≫ component η ⟨false⟩
      rw [Category.id_comp, Category.comp_id]
    · change component η ⟨true⟩ ≫ 𝟙 _ = 𝟙 _ ≫ component η ⟨true⟩
      rw [Category.id_comp, Category.comp_id])

private def swapAdjunction : restrict ⊣ restrict :=
  (CategoryTheory.Equivalence.mk restrict restrict restrictedTwice.symm restrictedTwice).toAdjunction

private def points : Idx ⥤ Type := Discrete.functor (fun b ↦ if b then Fin 3 else Fin 2)

private def diagram : Diagrams := of (enrichedFunctorTypeEquivFunctor.symm points)

private def endomorphism : restrict.obj diagram ⟶ restrict.obj diagram :=
  homOfOrdinaryComponents
    (fun x ↦
      match x with
      | ⟨false⟩ => (show Fin 3 ⟶ Fin 3 from ↾fun _ ↦ 2)
      | ⟨true⟩ => (show Fin 2 ⟶ Fin 2 from ↾fun _ ↦ 1))
    (by
      intro x y
      rcases x with ⟨x⟩
      rcases y with ⟨y⟩
      cases x <;> cases y <;> ext e
      · cases e; rfl
      · exact (Bool.false_ne_true e.eq).elim
      · exact (Bool.false_ne_true e.eq.symm).elim
      · cases e; rfl)

/-- The actual transformation on Hom diagrams uses the value at the transposed
object and moves a function with value zero to one with value two. -/
example :
    let φ := representedHomKanTransformation Bool endomorphism
    (show (Bool ⟶ Fin 3) ⟶ (Bool ⟶ Fin 3) from component φ (Discrete.mk false))
      (↾fun _ ↦ 0) true = 2 := by
  intro φ
  dsimp only [φ, representedHomKanTransformation]
  rw [component_comp, component_representedHomRestrictionIso]
  erw [Category.id_comp, component_representedHom_map, enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
  change (show (Bool ⟶ Fin 3) ⟶ (Bool ⟶ Fin 3) from
    (ihom Bool).map (component endomorphism (Discrete.mk false))) (↾fun _ ↦ 0) true = 2
  rw [endomorphism, component_homOfOrdinaryComponents]
  rfl

example :
    swapAdjunction.homEquiv _ _
        (representedHomKanTransformation Bool endomorphism) =
      (representedHom Bool).map (swapAdjunction.homEquiv _ _ endomorphism) ≫
        (representedHomKanIso typeTensors Bool swapAdjunction swapAdjunction).hom.app
          (restrict.obj diagram) :=
  representedHomKanIso_homEquiv typeTensors Bool swapAdjunction swapAdjunction endomorphism

end

end HigherToposTheory.Examples.EnrichedRightKanHomTest
