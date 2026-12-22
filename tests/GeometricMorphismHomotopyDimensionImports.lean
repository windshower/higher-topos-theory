module

import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension

/-!
Import and exposure check for `HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension` and
the modules on connectivity which it uses.
-/

open HigherToposTheory

example : List Lean.Name := [
  ``connectivityDegree,
  ``LowersConnectivityByLE,
  ``GeometricMorphism.HasHomotopyDimensionLE,
  ``lowersConnectivityByLE_coe_iff,
  ``lowersConnectivityByLE_bot_iff,
  ``lowersConnectivityByLE_iff_of_areHomotopic,
  ``GeometricMorphism.hasHomotopyDimensionLE_iff_of_areHomotopic,
  ``LowersConnectivityByLE.hasHomotopyDimensionLE,
  ``HasHomotopyDimensionLE.lowersConnectivityByLE,
  ``GeometricMorphism.hasHomotopyDimensionLE_iff,
  ``IsInfinityTopos.connectivityAmbient,
  ``functorSpaces_hasSmallUniversalColimits,
  ``isEffectiveEpimorphism_functorSpaces_of_forall,
  ``ConnectivityAmbient.isNConnective_succ_iff,
  ``ConnectivityAmbient.isNConnective_functor,
  ``IsConstantConeMorphism.exists_iterated]

-- The degree `k = n + m` for `n = 2`, and for `n = -1` with `m = 0`, `m = 1` and `m = ∞`. There is
-- no truncation at `n = -1`: the target degree `0` belongs to `k = -1`, not to `k = 0`.
example : connectivityDegree 2 3 = 5 ∧ connectivityDegree 2 ⊤ = ⊤ ∧ connectivityDegree ⊥ 0 = ⊥ ∧
    connectivityDegree ⊥ 1 = 0 ∧ connectivityDegree ⊥ ⊤ = ⊤ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
