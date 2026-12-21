module

import HigherToposTheory

/-!
Import regression test for `HigherToposTheory.Chapter6.SpacesSubobjectClassifierFinality` and
`HigherToposTheory.Chapter6.SpacesEdgeHomotopy` (HTT Example 6.1.6.2). This file is itself a
module, so it sees only what the root import exports. The example is stated for `spaces.{u}` in
`SSet.{u + 1}`, the homotopy discreteness of the fibers of `O^(mono)` for any ∞-category with
pullbacks, and the two facts about edges of `spaces` that the proof reads off.
-/

open CategoryTheory Limits SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace SpacesSubobjectClassifierFinalityImportTests

example : IsSubobjectClassifier (spaces.ofKan (discreteKan (ULift.{u} Bool))) :=
  isSubobjectClassifier_spaces

example : SimplicialMap.IsHFinal spacesTrueVertex.{u} :=
  isHFinal_spacesTrueVertex

example {C : SSet.{u}} [C.Quasicategory]
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) (d : C _⦋0⦌) :
    IsHomotopyTruncated 0 (pullback (arrowClassPullbackTarget (monomorphismArrows C))
      (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) :=
  isHomotopyTruncated_zero_monomorphismFiber hX d

example {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (g : X ⟶ Y) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (spacesEdge g).edge) ↔
      HasSimplicialHomotopyInverse g :=
  isEquivalenceEdge_spacesEdge_iff g

example {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {f f' : X ⟶ Y}
    (h : SSet.HomotopyCategory.homMk (spacesEdge f) =
      SSet.HomotopyCategory.homMk (spacesEdge f')) :
    mapπ₀ f = mapπ₀ f' :=
  mapπ₀_eq_of_homMk_spacesEdge_eq h

example : List Lean.Name :=
  [ ``HigherToposTheory.isSubobjectClassifier_spaces
  , ``HigherToposTheory.isHFinal_spacesTrueVertex
  , ``HigherToposTheory.isHomotopyTruncated_zero_monomorphismFiber
  , ``HigherToposTheory.isEquivalenceEdge_spacesEdge_iff
  , ``HigherToposTheory.mapπ₀_eq_of_homMk_spacesEdge_eq ]

end SpacesSubobjectClassifierFinalityImportTests
