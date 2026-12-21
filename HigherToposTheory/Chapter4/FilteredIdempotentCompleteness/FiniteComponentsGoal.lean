module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteComponentsReindex

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The outstanding comparison, restricted to the actual three-skeleton
and to lifted nerves of small filtered posets. -/
@[expose] def ThreeSkeletonComponentsOnFilteredPosets : Prop :=
  ∀ (P : Type u) [PartialOrder P] [CategoryTheory.IsFiltered P]
    (c : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve P)) ⟶
      filteredColimitCatInfinity.{u}), IsColimitDiagram c →
    CatInfinityCoconeComponents (filteredIdempotentThreeSkeleton : SSet.{u})
      (catInfinityOppositeCocone c)

/-- Given the three-skeleton comparison on lifted small filtered posets,
the supplied small filtered cocone in Cat∞ has idempotent-complete apex.
The three-skeleton factors through an original vertex and original leg. -/
theorem isIdempotentComplete_of_smallFilteredCatInfinityCocone_of_threeSkeletonComponents
    (h : ThreeSkeletonComponentsOnFilteredPosets.{u})
    {J : SSet.{u+1}} [FunctorToTypes.Small.{u} J]
    (hJ : IsKappaFiltered J Cardinal.aleph0.{u})
    (c : simplicialRightCone J ⟶ filteredColimitCatInfinity.{u})
    (hc : IsColimitDiagram c)
    (hStage : ∀ j : J.op _⦋0⦌, IsIdempotentComplete
      (catInfinityUnderlying ((simplicialLeftConeDiagram.app J.op ≫
        catInfinityOppositeCocone c).app _ j))) :
    IsIdempotentComplete (catInfinityUnderlying (catInfinityCoconeApex (catInfinityOppositeCocone c))) := by
  exact isIdempotentComplete_of_catInfinityCocone_finiteComponents _ hStage
    (catInfinityCoconeComponents_of_smallFilteredPosets _ h hJ c hc)

end HigherToposTheory
