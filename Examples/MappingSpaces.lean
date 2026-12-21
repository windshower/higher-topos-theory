import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
Examples for HTT Definition 1.2.2.1, Warning 1.2.2.2 and Remark 1.2.2.4
(hub issue #3126).

* The inner horn `Λ[2, 1]` is not an ∞-category, but its inclusion into `Δ[2]` is a categorical
  equivalence. So `Map_{Λ[2,1]}(0, 2)` is isomorphic in `H` to `Map_{Δ[2]}(0, 2)`, which the right
  mapping space `Hom^R_{Δ[2]}(0, 2)` of the ∞-category `Δ[2]` represents.
* Over the point, `Map_{Δ⁰}(X, Y)` of Warning 1.2.2.2 has every map `X ⟶ Y` as a vertex.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace MappingSpacesExamples

noncomputable section

/-- `Map_{Λ[2,1]}(0, 2)` is represented by the right mapping space of the ∞-category `Δ[2]`. -/
example :
    homotopyMappingSpace (Λ[2, 1] : SSet.{u}) (innerHornTwoOneVertex 0) (innerHornTwoOneVertex 2) ≅
      toSimplicialGeometricHomotopyCategory.obj
        (rightMappingSpace (C := (Δ[2] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
          (stdSimplex.obj₀Equiv.symm 2)) :=
  have := SimplicialMap.isCategoricalEquivalence_horn_two_one.isIso_homotopyMappingSpaceMap
    (innerHornTwoOneVertex.{u} 0) (innerHornTwoOneVertex 2)
  asIso (homotopyMappingSpaceMap Λ[2, 1].ι (innerHornTwoOneVertex 0) (innerHornTwoOneVertex 2)) ≪≫
    (rightMappingSpaceIsoHomotopyMappingSpace _ _).symm

/-- Over the point every map is a map over the base, so the vertices of `Map_{Δ⁰}(X, Y)` are all
the maps `X ⟶ Y`. -/
example (X Y : SSet.{u}) :
    (overMappingSpace (Over.mk (stdSimplex.isTerminalObj₀.from X))
      (Over.mk (stdSimplex.isTerminalObj₀.from Y))) _⦋0⦌ ≃ (X ⟶ Y) :=
  (overMappingSpaceVertexEquiv _ _).trans
    { toFun := fun g ↦ g.left
      invFun := fun g ↦ Over.homMk g (stdSimplex.isTerminalObj₀.hom_ext _ _)
      left_inv := fun _ ↦ Over.OverMorphism.ext rfl
      right_inv := fun _ ↦ rfl }

end

end MappingSpacesExamples
