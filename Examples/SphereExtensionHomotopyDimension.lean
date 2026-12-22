module

import HigherToposTheory.Chapter7.SphereExtensionHomotopyDimension

/-!
# Examples for HTT Corollary 7.2.3.7: the unit interval

- `Shv([0, 1])` has homotopy dimension exactly `1`, at every final object, and it has a final
  object. The bound `≤ 1` is HTT Theorem 7.2.3.6 for the covering dimension `1` of `[0, 1]`. The
  bound fails for `0` because, by HTT Corollary 7.2.3.7, homotopy dimension `≤ 0` would give
  covering dimension `≤ 0`, which a connected space with two points does not have. This is the
  first `∞`-topos of sheaves in the library whose homotopy dimension is known to be positive.
- Every continuous map from a closed subset of `[0, 1]` to `Sᵐ` with `m ≥ 1` extends to `[0, 1]`,
  by the implication (1) ⇒ (3), passing through the homotopy dimension of `Shv([0, 1])`.
-/

open HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)

namespace HigherToposTheory.Examples.SphereExtensionHomotopyDimension

/-- **`Shv([0, 1])` has homotopy dimension exactly `1`.** -/
theorem homotopyDim_sheavesOfSpace_unitInterval :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) t) ∧
      ∀ t, IsFinal (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) t →
        HasHomotopyDimensionLE (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) t
            ((1 : ℕ) : WithBot ℕ) ∧
          ¬ HasHomotopyDimensionLE (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1})
            t ((0 : ℕ) : WithBot ℕ) := by
  obtain ⟨hex, h₁⟩ :=
    hasHomotopyDimensionLE_sheavesOfSpace (hX := hasCoveringDimLE_one_unitInterval)
  refine ⟨hex, fun t ht ↦ ⟨h₁ t ht, fun h₀ ↦ ?_⟩⟩
  have : Nontrivial unitInterval := ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  exact not_hasFiniteCoveringDimLE_zero unitInterval
    ((exists_hasHomotopyDimensionLE_sheavesOfSpace_iff 0).1 ⟨t, ht, h₀⟩).toFinite

/-- Maps from closed subsets of `[0, 1]` to `Sᵐ` with `m ≥ 1` extend to `[0, 1]`. -/
theorem hasSphereExtensionProperty_unitInterval {m : ℕ} (hm : 1 ≤ m) :
    HasSphereExtensionProperty unitInterval m := by
  have e := (coveringDim_homotopyDim_sphereExtension_tfae (X := unitInterval) 1).out 1 3
  exact e.1 hasCoveringDimLE_one_unitInterval m hm

end HigherToposTheory.Examples.SphereExtensionHomotopyDimension
