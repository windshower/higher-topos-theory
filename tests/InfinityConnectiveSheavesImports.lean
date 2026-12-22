module

import HigherToposTheory.Chapter7.InfinityConnectiveSheaves
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Metrizable.Basic

/-!
A `module` import of `HigherToposTheory.Chapter7.InfinityConnectiveSheaves` exposes its public
declarations and is enough to apply the theorems on infinitely connective sheaves.
-/

open HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``isFinal_of_forall_isNConnective, ``IsNConnective.isFinal_of_hasCoveringDimLE,
    ``IsNConnective.isFinal_of_metrizableSpace, ``IsNConnective.of_top,
    ``isFinal_ofKan_of_rlp_monomorphisms,
    ``HasCoveringDimLE.isFinal_of_isNConnective_top,
    ``HasCoveringDimLE.isFinal_of_isNConnective_top_of_metrizableSpace]

-- A discrete space satisfies the hypotheses of the theorem for metrizable spaces.
example {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : Edge F t) (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) F :=
  hf.isFinal_of_metrizableSpace (fun U ↦ hasCoveringDimLE_zero_of_discrete U) ht
