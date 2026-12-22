module

import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.InfinityConnectiveSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Regular

/-!
# Infinitely connective sheaves on the Cantor space, the rationals and the interval

Let `X` be a second countable Hausdorff space with a basis of clopen subsets. Every subspace of `X`
has the same properties, and such a space has covering dimension at most `0`: an open cover has a
countable refinement by clopen subsets, which can be made disjoint. So
`IsNConnective.isFinal_of_metrizableSpace` applies to `X`, for example to the Cantor space `ℕ →
Bool` and to the space of rational numbers.

For the Cantor space the bound for the open subsets also follows from the bound for the space, by
`HasCoveringDimLE.opens`. It does not follow from the theorem on compact totally disconnected spaces
alone, because the complement of a point is not compact.

In positive dimension we consider the unit interval. It has covering dimension `1`, and the bound
for its open subsets is `HasCoveringDimLE.opens`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.InfinityConnectiveSheaves

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ZeroDimensionalSpace X]

omit [T2Space X] in
/-- Every open subset of `X` has covering dimension at most `0`. -/
theorem hasCoveringDimLE_zero_opens (U : Opens X) : HasCoveringDimLE U 0 :=
  have : ZeroDimensionalSpace U := .of_isTopologicalBasis
    (by rintro _ ⟨s, hs, rfl⟩; exact IsClopen.preimage hs continuous_subtype_val)
    ((isTopologicalBasis_isClopen (X := X)).induced Subtype.val)
  hasCoveringDimLE_zero_of_zeroDimensionalSpace U

/-- Infinitely connective sheaves on `X` are final. -/
theorem isFinal_of_isNConnective_top
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) F :=
  hf.isFinal_of_metrizableSpace hasCoveringDimLE_zero_opens ht

/-- Infinitely connective sheaves on the Cantor space are final. -/
example {F t : (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) _⦋0⦌}
    (ht : IsFinal _ t) {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) F :=
  isFinal_of_isNConnective_top ht hf

/-- Infinitely connective sheaves on the space of rational numbers are final. This space is neither
locally compact nor discrete. -/
example {F t : (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) F :=
  isFinal_of_isNConnective_top ht hf

/-- Infinitely connective sheaves on the unit interval are final. -/
example {F t : (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) _⦋0⦌}
    (ht : IsFinal _ t) {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) F :=
  hasCoveringDimLE_one_unitInterval.isFinal_of_isNConnective_top_of_metrizableSpace ht hf

/-- The open interval has covering dimension at most `1`. It is not closed in the unit interval. -/
example : HasCoveringDimLE (Set.Ioo (0 : unitInterval) 1) 1 :=
  have := paracompactSpace_opens_of_metrizableSpace unitInterval ⟨Set.Ioo 0 1, isOpen_Ioo⟩
  hasCoveringDimLE_one_unitInterval.of_isOpen isOpen_Ioo

/-- The open complement of the zero sequence in the Cantor space is not compact. -/
example : ¬ IsCompact ({fun _ ↦ false}ᶜ : Set (ℕ → Bool)) := fun h ↦ by
  have hlim : Filter.Tendsto (fun n k : ℕ ↦ decide (k = n)) Filter.atTop
      (nhds fun _ ↦ false) := by
    refine tendsto_pi_nhds.2 fun k ↦ tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_gt_atTop k] with n hn
    exact decide_eq_false hn.ne
  obtain ⟨n, hn⟩ := (hlim.eventually_mem
    ((isClosed_compl_iff.1 h.isClosed).mem_nhds rfl)).exists
  exact absurd (congrFun hn n) (by simp)

end HigherToposTheory.Examples.InfinityConnectiveSheaves
