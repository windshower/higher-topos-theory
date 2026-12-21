module

import HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.SpaceTensor.ofSmallColimits,
    ``HigherToposTheory.SpaceTensor.mappingSpaceIso,
    ``HigherToposTheory.SpaceTensor.mappingSpaceIso_hom,
    ``HigherToposTheory.SpaceTensor.constantConeMappingSpaceComposition_factor,
    ``HigherToposTheory.SpaceTensor.apexIso,
    ``HigherToposTheory.SpaceTensor.extensions_trivialKanFibrations,
    ``HigherToposTheory.SpaceTensor.map,
    ``HigherToposTheory.SpaceTensor.isIso_map_of_weakEquivalence,
    ``HigherToposTheory.SpaceTensor.homotopyFunctor,
    ``HigherToposTheory.SpaceTensor.homotopyFunctorFactors,
    ``HigherToposTheory.SpaceTensor.inputFunctor_map_homMk,
    ``HigherToposTheory.SpaceTensor.map_input_naturality,
    ``HigherToposTheory.SpaceTensor.smallShapeHomotopyActionFactors,
    ``HigherToposTheory.SpaceTensor.enrichedMappingSpaceIso,
    ``HigherToposTheory.SpaceTensor.enrichedMappingSpaceIso_comp,
    ``HigherToposTheory.cotensorPostcomposition_restrictShape ]

open CategoryTheory SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

example {A K C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}
    (t : SpaceTensor C x K) (k : A ⟶ K) (hk : simplicialGeometricWeakEquivalences k) :
    (t.restrictOfWeakEquivalence k hk).apex = t.apex :=
  t.restrictOfWeakEquivalence_apex k hk

example {A K C : SSet.{u}} (h : HasSmallColimits C) (x : C _⦋0⦌) (k : A ⟶ K) :
    HEq ((SpaceTensor.ofSmallColimitsFunctor h x).map k)
      ((SpaceTensor.ofSmallColimits h x A).map (SpaceTensor.ofSmallColimits h x K) k) :=
  SpaceTensor.ofSmallColimitsFunctor_map h x k

noncomputable example {C : SSet.{max u v}} [C.Quasicategory]
    (h : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C) (x : C _⦋0⦌) :
    toKanHomotopyCategory.{u} ⋙ SpaceTensor.smallShapeHomotopyFunctor h x ≅
      SpaceTensor.smallShapeFunctor h x :=
  SpaceTensor.smallShapeHomotopyFunctorFactors h x

noncomputable example {C : SSet.{max u v}} [C.Quasicategory]
    (h : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C) :
    toKanHomotopyCategory.{u} ⋙ SpaceTensor.smallShapeHomotopyAction h ≅
      SpaceTensor.smallShapeAction h :=
  SpaceTensor.smallShapeHomotopyActionFactors h
