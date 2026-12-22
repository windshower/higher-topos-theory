module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u v

example : List Lean.Name := [
  ``coherentCorepresentableFamily,
  ``coherentCorepresentableLimitCone,
  ``coherentCorepresentableLimitCone_base,
  ``isLimitDiagram_coherentCorepresentableLimitCone,
  ``isKappaFiltered_of_preservesKappaSmallSpaceLimits_spaceColimitFunctor,
  ``isKappaFiltered_iff_preservesKappaSmallSpaceLimits_spaceColimitFunctor]

example {I K : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] {κ : Cardinal.{u}}
    (h : PreservesKappaSmallSpaceLimits (spaceColimitFunctor I) κ)
    (hK : HasCardinalLT K.N κ) (q : simplicialLeftCone K ⟶ functorSimplicialSet I spaces.{u})
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ spaceColimitFunctor I) :=
  h hK q hq

example {C : SSet.{u + 1}} {F : C ⟶ spaces.{u}} {κ : Cardinal.{v}}
    (h : ∀ ⦃K : SSet.{u + 1}⦄, HasCardinalLT K.N κ →
      ∀ q : simplicialLeftCone K ⟶ C, IsLimitDiagram q → IsLimitDiagram (q ≫ F)) :
    PreservesKappaSmallSpaceLimits F κ := by
  rw [PreservesKappaSmallSpaceLimits]
  exact h
