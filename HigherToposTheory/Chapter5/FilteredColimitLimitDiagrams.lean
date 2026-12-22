module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
public import HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import all HigherToposTheory.Chapter5.FilteredSpaceColimits

/-!
# Filtered colimits of functors that preserve a small limit diagram

[HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412) says that the
colimit functor `Fun(K, 𝒮) ⟶ 𝒮` of a `κ`-filtered simplicial set `K` preserves `κ`-small limits.
This module puts the statement in the form needed for sheaf conditions.

* `spaceColimitDiagramSection`: the colimit cones that define `spaceColimitFunctor K` form a section
  of the restriction from colimit diagrams to their bases, whose colimit functor is
  `spaceColimitFunctor K`.
* `IsKappaFiltered.isLimitDiagram_comp_of_pointwise_colimitDiagram`: let `c` be a `κ`-small cone in
  `A`, and let `q : K▹ ⟶ Fun(A, 𝒮)` be a pointwise colimit diagram. If every functor in the
  base of `q` sends `c` to a limit diagram, then so does the functor at the cone point.
* `IsKappaFiltered.isPullbackSquare_comp_of_pointwise_colimitDiagram`: the case of a square in `A`.

The last two results are the case of spaces in `isLimitDiagram_comp_of_colimitFunctorFromSection`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open FunctorFilteredColimits

variable {A K L : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

set_option backward.isDefEq.respectTransparency false in
private theorem range_transposeFamily_spaceColimitCone_le (K : SSet.{u + 1})
    [FunctorToTypes.Small.{u} K] :
    Subcomplex.range (transposeFamily (spaceColimitCone K)) ≤ colimitDiagrams K spaces.{u} := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  change IsColimitDiagram (functorSimplicialSetVertexEquiv (simplicialRightCone K) spaces.{u}
    ((transposeFamily (spaceColimitCone K)).app (op ⦋0⦌) x))
  rw [diagramVertexEquiv_eq, ← transposeFamily_apply, transposeFamily_twice]
  exact (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_spaceColimitCone K) x

/-- The chosen colimit cones of spaces, as a map from diagrams to colimit diagrams. -/
def spaceColimitDiagramSection (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    functorSimplicialSet K spaces.{u} ⟶ (colimitDiagrams K spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift (transposeFamily (spaceColimitCone K))
    (range_transposeFamily_spaceColimitCone_le K)

set_option backward.isDefEq.respectTransparency false in
/-- The chosen colimit cone of a diagram of spaces has that diagram as its base. -/
theorem spaceColimitDiagramSection_restriction (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    spaceColimitDiagramSection K ≫ colimitDiagramRestriction K spaces.{u} = 𝟙 _ := by
  rw [colimitDiagramRestriction_eq, ← Category.assoc, spaceColimitDiagramSection,
    Subcomplex.lift_ι]
  have h := transposeFamily_pre (simplicialRightConeDiagram.app K) (spaceColimitCone K)
  rw [spaceColimitCone_base] at h
  exact h.symm.trans (transposeFamily_twice (𝟙 ((ihom K).obj spaces.{u})))

set_option backward.isDefEq.respectTransparency false in
/-- The colimit functor of the chosen colimit cones of spaces is `spaceColimitFunctor K`. -/
theorem colimitFunctorFromSection_spaceColimitDiagramSection (K : SSet.{u + 1})
    [FunctorToTypes.Small.{u} K] :
    colimitFunctorFromSection (spaceColimitDiagramSection K) = spaceColimitFunctor K := by
  rw [colimitFunctor_eq_apex, ← Category.assoc, spaceColimitDiagramSection, Subcomplex.lift_ι]
  refine (transposeFamily_apply _ _).trans ?_
  rw [← colimitConeApex_eq_app_coneApex]
  rfl

/-- **A `κ`-filtered colimit of functors preserves the `κ`-small limit diagrams that all the
functors preserve.** Let `c` be a cone in `A` over a `κ`-small diagram, and let
`q : K▹ ⟶ Fun(A, 𝒮)` be a cone of functors whose values at the objects of `c` are colimit diagrams.
If every functor in the base of `q` sends `c` to a limit diagram, then so does the functor at the
cone point of `q`. -/
theorem IsKappaFiltered.isLimitDiagram_comp_of_pointwise_colimitDiagram {κ : Cardinal.{u}}
    (hK : IsKappaFiltered K κ) (hL : HasCardinalLT L.N κ) (c : simplicialLeftCone L ⟶ A)
    (q : simplicialRightCone K ⟶ (ihom A).obj spaces.{u})
    (hq : ∀ x : (simplicialLeftCone L) _⦋0⦌,
      IsColimitDiagram (q ≫ evalAtVertex (c.app (op ⦋0⦌) x) spaces.{u}))
    (hc : ∀ k : K _⦋0⦌, IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A spaces.{u}).symm
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A spaces.{u}).symm (colimitConeApex q)) :=
  isLimitDiagram_comp_of_colimitFunctorFromSection
    (spaceColimitDiagramSection_restriction K) (fun t ht ↦ by
      rw [colimitFunctorFromSection_spaceColimitDiagramSection]
      exact hK.isLimitDiagram_spaceColimitFunctor hL t ht) c q hq hc

/-- A `κ`-filtered colimit of functors sends a square to a pullback square if each functor in the
diagram does. The colimit has to be computed pointwise. -/
theorem IsKappaFiltered.isPullbackSquare_comp_of_pointwise_colimitDiagram {κ : Cardinal.{u}}
    (hK : IsKappaFiltered K κ) (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ A)
    (q : simplicialRightCone K ⟶ (ihom A).obj spaces.{u})
    (hq : ∀ x : A _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex x spaces.{u}))
    (hs : ∀ k : K _⦋0⦌, IsPullbackSquare (s ≫ (functionSpaceVertexEquiv A spaces.{u}).symm
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsPullbackSquare (s ≫ (functionSpaceVertexEquiv A spaces.{u}).symm (colimitConeApex q)) :=
  hK.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (L := (horn 2 (2 : Fin 3) : SSet.{u + 1}))
    (hasCardinalLT_of_finite _ κ hK.2.1.aleph0_le) (horn22LeftConeIsoSquare.hom ≫ s) q
    (fun _ ↦ hq _) hs

end

end HigherToposTheory
