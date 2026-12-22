module

import HigherToposTheory.Chapter7.HypercompleteSheaves

/-!
A `module` import of `HigherToposTheory.Chapter7.HypercompleteSheaves` exposes the theorems on
hypercompleteness and is enough to use them.
-/

open HigherToposTheory LocalEquivalences SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsNConnective.isIso_homMk_sheavesOfSpace, ``isEquivalenceEdge_of_forall_isNConnective,
    ``HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top,
    ``HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace,
    ``IsNConnective.isIso_homMk_sheafValueMap,
    ``isFinal_sheafValue_of_local_boundary_fillers, ``isNConnective_top_iff]

variable {X : Type u} [TopologicalSpace X] [∀ U : Opens X, NormalSpace U]
  [∀ U : Opens X, ParacompactSpace U]

-- Every sheaf of spaces is local for the infinitely connective morphisms.
example (hX : ∀ U : Opens X, ∃ n, HasCoveringDimLE U n)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsLocal (infinityConnectiveEdges (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
      F := by
  rw [← mem_hypercompletion_vertex_iff, hypercompletion_sheavesOfSpace_eq_top hX]
  trivial

-- The terminal case: an infinitely connective sheaf is equivalent to the final sheaf.
example (hX : ∀ U : Opens X, ∃ n, HasCoveringDimLE U n)
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F t)
    (hf : IsNConnective ⊤ f) :
    Nonempty (HomotopyCategory.mk F ≅ HomotopyCategory.mk t) :=
  have := hf.isIso_homMk_sheavesOfSpace hX
  ⟨CategoryTheory.asIso (homMk f)⟩

-- On a paracompact Hausdorff space nothing is assumed about the open subsets, and the connectivity
-- hypothesis is only needed in finite degrees.
example {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {n : ℕ}
    (hY : HasCoveringDimLE Y n)
    {F G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)
    (hf : ∀ k : ℕ, IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    CategoryTheory.IsIso (homMk f) :=
  hY.isIso_homMk_of_isNConnective_top (isNConnective_top_iff.2 hf)

example {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {n : ℕ}
    (hY : HasCoveringDimLE Y n) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  hY.hypercompletion_eq_top_of_paracompactSpace
