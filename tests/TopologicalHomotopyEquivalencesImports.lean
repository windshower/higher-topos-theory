module

import HigherToposTheory

/-! The root import exposes the topological categories of HTT Example 1.2.4.2. A client
sees that the hom spaces are the compactly generated function spaces and that the
object of a CW complex carries the space itself. -/

open CategoryTheory HigherToposTheory Topology

universe u

example : List Lean.Name := [
  ``cgTopologicalCategory,
  ``cgTopologicalSubcategory,
  ``cgFunctionSpace_joined_iff_homotopic,
  ``cgTopologicalCategory.hom_eq,
  ``cgTopologicalCategory.cgFunction_identityPoint,
  ``cgTopologicalCategory.cgFunction_composePoints,
  ``cgTopologicalCategory.isIso_classOf_iff_homotopyEquiv,
  ``cgTopologicalCategory.nonempty_iso_iff_homotopyEquiv,
  ``cgTopologicalSubcategory.hom_eq,
  ``cgTopologicalSubcategory.cgFunction_identityPoint,
  ``cgTopologicalSubcategory.cgFunction_composePoints,
  ``cgTopologicalSubcategory.isIso_classOf_iff_homotopyEquiv,
  ``cgTopologicalSubcategory.nonempty_iso_iff_homotopyEquiv,
  ``compactlyGeneratedSpace_of_cwComplex,
  ``IsClassicalCWSpace,
  ``cwTopologicalCategory,
  ``cwTopologicalCategory.of,
  ``cwTopologicalCategory.exists_eq_of,
  ``cwTopologicalCategory.nonempty_iso_iff_homotopyEquiv]

-- The full subcategory enrichment unfolds to the ambient function space.
example (X Y : cwTopologicalCategory.{u}) :
    (X ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y) = cgFunctionSpace X.obj Y.obj := rfl

-- The object of a CW complex is the space with its own topology.
example (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] :
    (cwTopologicalCategory.of X).obj.obj.toTop = TopCat.of X := rfl
