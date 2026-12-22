module

import HigherToposTheory.Chapter7.LocalCoveringDimension

/-!
A `module` import of `HigherToposTheory.Chapter7.LocalCoveringDimension` exposes the locally finite
sum theorem and the bound for open subsets.
-/

open HigherToposTheory Set

universe u

example : List Lean.Name :=
  [``HasSphereExtensionProperty.of_locallyFinite_isClosed, ``HasCoveringDimLE.opens,
    ``hasCoveringDimLE_zero_of_zeroDimensionalSpace, ``hasCoveringDimLE_one_real,
    ``coveringDim_real]

-- The sum theorem holds for infinite families, here a cover by countably many closed subsets.
example {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {K : ℕ → Set X}
    (hK : LocallyFinite K) (hc : ∀ i, IsClosed (K i)) (hcov : ⋃ i, K i = univ)
    (h : ∀ i, HasCoveringDimLE (K i) 2) : HasCoveringDimLE X 2 :=
  .of_locallyFinite_isClosed hK hc hcov h

-- Only the open subset has to be paracompact.
example {X : Type u} [TopologicalSpace X] [T3Space X] (hX : HasCoveringDimLE X 1) {U : Set X}
    (hU : IsOpen U) [ParacompactSpace U] : HasCoveringDimLE U 1 :=
  hX.of_isOpen hU
