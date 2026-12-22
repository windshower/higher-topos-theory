module

import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups

/-!
Import and exposure check for `HigherToposTheory.Chapter7.LocalFillersHomotopyGroups`.
-/

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``hasTrivialHomotopyGroup_of_local_boundary_fillers,
  ``hasTrivialHomotopyGroup_overcategoryVertex_of_local_boundary_fillers,
  ``isNConnective_of_local_boundary_fillers,
  ``isNConnective_iff_local_boundary_fillers,
  ``IsNConnective.exists_nonempty_sheafSections,
  ``IsTruncatedMorphism.mem_range_mapπ₀_of_local,
  ``isIso_homMk_of_surjective_mapπ₀,
  ``isTruncatedMorphism_spaces_iff,
  ``isTruncatedObject_sheafValue,
  ``isFinal_of_isTruncatedObject_neg_one,
  ``hasTrivialHomotopyGroup_of_forall_isIso,
  ``hasTrivialHomotopyGroup_of_forall_exists_comp_eq,
  ``exists_monomorphism_of_isTruncatedObject,
  ``isCartesianFibration_arrowTarget_simplicialOvercategory,
  ``isTruncatedMorphism_neg_one_of_isFinal,
  ``infSheaves,
  ``sheafValue_infSheaves,
  ``nonempty_vertex_of_isCartesianEdge]

variable {X : Type (u + 1)} [TopologicalSpace X]

-- An `∞`-connective sheaf has trivial homotopy groups in every degree, seen from the narrow
-- import: the forward direction gives fillers in degree `j + 1`, which kill the `j`-th group.
example {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : Edge F t) (hf : IsNConnective ⊤ f) (j : ℕ) : HasTrivialHomotopyGroup F j :=
  hasTrivialHomotopyGroup_of_local_boundary_fillers fun V g _ hx ↦
    (isNConnective_iff_local_boundary_fillers ht f).1 hf (j + 1) (WithBot.coe_le_coe.2 le_top) V
      g _ hx
