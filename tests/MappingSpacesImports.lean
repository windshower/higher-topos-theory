module

import HigherToposTheory.Chapter1.MappingSpaces

/-!
Narrow-import witnesses for HTT Definition 1.2.2.1, Warning 1.2.2.2 and Remarks 1.2.2.4 and
1.2.2.5. Run with `lake env lean -DwarningAsError=true tests/MappingSpacesImports.lean` after
building the Book.

The module alone exposes `Map_S(x, y)` as the class in `H` of the coherent hom, the relative
mapping object `Map_S(X, Y)` as the strict fibre of the function space, and the three mapping
spaces of Remark 1.2.2.5 with their comparisons. This file is itself a module, so the checks by
`rfl` use only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (sectionSpace leftMappingSpaceOpIso)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)
open scoped Simplicial

universe u

namespace MappingSpacesImportTests

-- `Map_S(x, y)` is, by definition, the hom object of the H-enriched homotopy category.
example (S : SSet.{u}) (x y : S _⦋0⦌) :
    homotopyMappingSpace S x y =
      (SimplicialMap.homotopyEnrichmentVertex S x ⟶[SimplicialGeometricHomotopyCategory.{u}]
        SimplicialMap.homotopyEnrichmentVertex S y) :=
  rfl

-- It is the localization of the coherent hom.
example (S : SSet.{u}) (x y : S _⦋0⦌) :
    homotopyMappingSpace S x y = toSimplicialGeometricHomotopyCategory.obj
      (realizedHom coherentRealization coherentRealizationObjectsIso x y) :=
  rfl

-- The induced map is exposed: it is the localized action on coherent homs.
example {S T : SSet.{u}} (f : S ⟶ T) (x y : S _⦋0⦌) :
    homotopyMappingSpaceMap f x y = toSimplicialGeometricHomotopyCategory.map
      (realizedHomMap coherentRealization coherentRealizationObjectsIso f rfl rfl) :=
  rfl

-- The left mapping space comparison is exposed: the shared duality isomorphism followed by the
-- Book identification of right mapping spaces.
example {C : SSet.{u}} (x y : C _⦋0⦌) :
    leftMappingSpaceIsoOpRightMappingSpace x y =
      (SSet.opFunctorCompOpFunctorIso.app _).symm ≪≫
        SSet.opFunctor.mapIso (leftMappingSpaceOpIso x y ≪≫ (rightMappingSpaceIso _ _).symm) :=
  rfl

-- The relative mapping object is the shared strict fibre of the function space.
example {S : SSet.{u}} (X Y : Over S) : overMappingSpace X Y = sectionSpace Y.hom X.hom :=
  rfl

-- Over an ∞-category, the zigzag maps to `H` are invertible, found by instance search.
example {S : SSet.{u}} [S.Quasicategory] (x y : S _⦋0⦌) :
    IsIso (toSimplicialGeometricHomotopyCategory.map (rightMappingComparison x y)) :=
  inferInstance

end MappingSpacesImportTests

/-! Resolve the remaining names to check that the module exports them. -/
example : List Lean.Name := [
  ``HigherToposTheory.homotopyMappingSpace,
  ``HigherToposTheory.homotopyMappingSpace_eq,
  ``HigherToposTheory.homotopyMappingSpaceMap,
  ``HigherToposTheory.isFullyFaithful_iff_isIso_homotopyMappingSpaceMap,
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.isIso_homotopyMappingSpaceMap,
  ``HigherToposTheory.isIso_localized_coherentRightMappingProjection,
  ``HigherToposTheory.isIso_localized_rightMappingComparison,
  ``HigherToposTheory.rightMappingSpaceIsoHomotopyMappingSpace,
  ``HigherToposTheory.rightMappingSpaceIsoHomotopyMappingSpace_hom,
  ``HigherToposTheory.overMappingSpace,
  ``HigherToposTheory.overMappingSpace_fiberPoint_vertex,
  ``HigherToposTheory.overMappingSpace_isPullback,
  ``HigherToposTheory.overMappingSpaceHomEquiv,
  ``HigherToposTheory.overMappingSpaceVertexEquiv,
  ``HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply,
  ``HigherToposTheory.leftMappingSpaceIsoOpRightMappingSpace,
  ``HigherToposTheory.leftMappingSpaceStdSimplexEquiv,
  ``HigherToposTheory.leftMappingSpaceStdSimplexEquiv_val,
  ``HigherToposTheory.cylinderMappingFiberOpIso,
  ``HigherToposTheory.cylinderMappingFiberOpIso_computation,
  ``HigherToposTheory.rightMappingSpaceCylinderInclusion_naturality,
  ``HigherToposTheory.exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace,
  ``HigherToposTheory.exists_isEmpty_iso_rightMappingSpace_op,
  ``HigherToposTheory.exists_isEmpty_iso_leftMappingSpace_rightMappingSpace,
  ``HigherToposTheory.exists_isEmpty_iso_rightMappingSpace_op_op]
