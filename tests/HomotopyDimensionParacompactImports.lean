module

import HigherToposTheory.Chapter7.HomotopyDimensionParacompact

/-!
A `module` import of `HigherToposTheory.Chapter7.HomotopyDimensionParacompact` exposes its public
declarations and is enough to use HTT Theorem 7.2.3.6 by unfolding the definition of homotopy
dimension.
-/

open HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``hasHomotopyDimensionLE_sheavesOfSpace,
    ``HasCoveringDimLE.hasHomotopyDimensionLE_sheavesOfSpace,
    ``hasHomotopyDimensionLE_sheavesOfSpace_iff_strict,
    ``hasHomotopyDimensionLE_bot_sheavesOfSpace_of_isEmpty,
    ``hasHomotopyDimensionLE_sheavesOfSpace_of_coveringDim_le]

-- The connectivity bound is the image of the natural number `n`, and `F` is an arbitrary object.
example {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n)
    {t F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : Edge F t) (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    Nonempty (Edge t F) :=
  (hasHomotopyDimensionLE_sheavesOfSpace X hX).2 t ht F f hf

-- A finite covering dimension gives a finite homotopy dimension.
example {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hX : ∃ n, HasCoveringDimLE X n)
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    HasFiniteHomotopyDimension (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t :=
  hX.imp fun _ h ↦ h.hasHomotopyDimensionLE_sheavesOfSpace ht
