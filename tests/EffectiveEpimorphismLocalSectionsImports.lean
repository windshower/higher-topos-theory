module

import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-!
Import and exposure check for `HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``IsEffectiveEpimorphism.exists_nonempty_sheafSections,
  ``IsEffectiveEpimorphism.isCoveringSieve_nonempty_sheafSections,
  ``IsEffectiveEpimorphism.exists_nonempty_sheafSections_of_isFinal,
  ``IsNConnective.exists_nonempty_sheafSections_of_isFinal,
  ``IsEffectiveEpimorphism.exists_nonempty_obj_of_isFinal,
  ``IsEffectiveEpimorphism.exists_cover_boundary_zero_extension,
  ``isTruncatedObject_openSubterminal]

variable {X : Type (u + 1)} [TopologicalSpace X]

-- The value of a sheaf unfolds to the value of its diagram.
example (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (V : Opens X) :
    sheafSections F V = (spaces.vertexEquiv
      (((functionSpaceVertexEquiv _ _).symm F.val).app (op ⦋0⦌) (posetOpVertex V))).obj :=
  rfl

-- Sections on `V` are the morphisms from the point, seen from the narrow import.
example (W V : Opens X) (h : V ≤ W) :
    Nonempty (SSet.Edge (spaces.ofKan onePointSpace) (sheafValue (openSubterminal W) V)) :=
  (nonempty_sheafSections_iff _ _).1 (nonempty_sheafSections_openSubterminal_iff.2 h)
