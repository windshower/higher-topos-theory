module

import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Hypercompleteness of sheaves on the interval, the real line and the rational numbers

The infinity-topos `Shv(X)` is hypercomplete for every metrizable space `X` of finite covering
dimension. We apply this to the unit interval and the real line, which have covering dimension `1`,
and to the space of rational numbers and the Cantor space, which have covering dimension `0`. The
real line and the rational numbers are not compact, and the rational numbers are not even locally
compact.
-/

open HigherToposTheory SSet TopologicalSpace

namespace HigherToposTheory.Examples.HypercompleteSheaves

/-- `Shv([0, 1])` is hypercomplete. -/
example : hypercompletion (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) = ⊤ :=
  hasCoveringDimLE_one_unitInterval.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace

/-- `Shv(ℝ)` is hypercomplete. -/
example : hypercompletion (sheavesOfSpace (ULift.{1} ℝ) spaces.{0} : SSet.{1}) = ⊤ :=
  hasCoveringDimLE_one_real.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace

/-- `Shv(ℚ)` is hypercomplete. -/
example : hypercompletion (sheavesOfSpace (ULift.{1} ℚ) spaces.{0} : SSet.{1}) = ⊤ :=
  (hasCoveringDimLE_zero_of_zeroDimensionalSpace
    ℚ).hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace

/-- Sheaves on the Cantor space form a hypercomplete infinity-topos. -/
example : hypercompletion (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) = ⊤ :=
  (hasCoveringDimLE_zero_of_zeroDimensionalSpace
    (ℕ → Bool)).hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace

end HigherToposTheory.Examples.HypercompleteSheaves
