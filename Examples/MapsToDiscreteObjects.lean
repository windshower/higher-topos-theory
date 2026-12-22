module

import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.SpacesPointClasses

/-!
# Effective epimorphisms between discrete spaces

Let `φ : A → B` be a function of sets, regarded as a morphism of discrete spaces. If it is an
effective epimorphism, then `φ` is surjective: the predicate "`b` is in the image of `φ`" and the
predicate "true" are two maps from `B` to the discrete space of truth values with the same composite
with `φ`, so they are equal by `IsEffectiveEpimorphism.injective_homMk_comp`. In particular the
inclusion of a point into the discrete space with two points is not an effective epimorphism, so the
hypothesis of that theorem cannot be omitted.
-/

open CategoryTheory HigherToposTheory SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.MapsToDiscreteObjects

/-- A function as a morphism of discrete spaces. -/
noncomputable abbrev discreteEdge {A B : Type u} (φ : A ⟶ B) :
    Edge (spaces.ofKan (discreteKan A)) (spaces.ofKan (discreteKan B)) :=
  spacesEdgeOfHom (discreteKanFunctor.map φ)

theorem homMk_discreteEdge_comp {A B C : Type u} (φ : A ⟶ B) (ψ : B ⟶ C) :
    homMk (discreteEdge φ) ≫ homMk (discreteEdge ψ) = homMk (discreteEdge (φ ≫ ψ)) :=
  (homMk_spacesEdgeOfHom_comp (discreteKanFunctor.map φ) (discreteKanFunctor.map ψ)).symm

/-- Functions with the same class in the homotopy category are equal. -/
theorem eq_of_homMk_discreteEdge_eq {A B : Type u} {φ ψ : A ⟶ B}
    (h : homMk (discreteEdge φ) = homMk (discreteEdge ψ)) : φ = ψ := by
  ext a
  have hπ := congrFun (mapπ₀_spacesHom_eq_of_homMk_eq h)
    (π₀.mk (show (discreteKan A).obj _⦋0⦌ from a))
  have key (φ : A ⟶ B) : π₀DiscreteKanEquiv B (mapπ₀ (spacesHom (discreteEdge φ)).hom
      (π₀.mk (show (discreteKan A).obj _⦋0⦌ from a))) = φ a :=
    congrArg (fun f : discreteKan A ⟶ discreteKan B ↦ π₀DiscreteKanEquiv B (mapπ₀ f.hom
      (π₀.mk (show (discreteKan A).obj _⦋0⦌ from a))))
        (spacesHom_spacesEdgeOfHom (discreteKanFunctor.map φ))
  exact (key φ).symm.trans ((congrArg _ hπ).trans (key ψ))

/-- An effective epimorphism between discrete spaces is surjective. -/
theorem surjective_of_isEffectiveEpimorphism {A B : Type u} {φ : A ⟶ B}
    (h : IsEffectiveEpimorphism (discreteEdge φ)) : Function.Surjective φ := by
  let R : B ⟶ ULift.{u} Prop := ↾fun b ↦ ⟨b ∈ Set.range φ⟩
  let S : B ⟶ ULift.{u} Prop := ↾fun _ ↦ ⟨True⟩
  have hRS : φ ≫ R = φ ≫ S := by
    ext a
    exact iff_of_true (Set.mem_range_self a) trivial
  have := eq_of_homMk_discreteEdge_eq (h.injective_homMk_comp
    (isTruncatedObject_ofKan_discreteKan (ULift.{u} Prop)) (a₁ := homMk (discreteEdge R))
    (a₂ := homMk (discreteEdge S)) (by
      dsimp only
      rw [homMk_discreteEdge_comp, homMk_discreteEdge_comp, hRS]))
  exact fun b ↦ of_eq_true (congrArg ULift.down (ConcreteCategory.congr_hom this b))

/-- The inclusion of a point into the two-point space is not an effective epimorphism. -/
example : ¬ IsEffectiveEpimorphism (discreteEdge (A := Unit) (B := Bool) (↾fun _ ↦ true)) :=
  fun h ↦ by
    obtain ⟨a, ha⟩ := surjective_of_isEffectiveEpimorphism h false
    exact Bool.false_ne_true ha.symm

end HigherToposTheory.Examples.MapsToDiscreteObjects
