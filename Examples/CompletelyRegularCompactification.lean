module

import HigherToposTheory.Chapter7.CompletelyRegularCompactification
import Mathlib.Topology.Instances.Nat

/-!
The Stone–Čech compactification of the infinite discrete natural numbers
has a proper dense copy of `ℕ`. The continuous parity map extends to
the compactification and distinguishes two points of that original subspace.
-/

open Set Topology
open HigherToposTheory.CompletelyRegularCompactification

namespace CompletelyRegularCompactificationExamples

noncomputable section

private abbrev Two := TopCat.discrete.obj Bool

private instance : Finite Two := inferInstanceAs (Finite Bool)

private def parity (n : ℕ) : Two :=
  n % 2 == 1

private theorem parity_continuous : Continuous parity :=
  continuous_of_discreteTopology

private def compactifiedParity : StoneCech ℕ → Two :=
  stoneCechExtend parity_continuous

private theorem stoneCech_nat_not_surjective :
    ¬ Function.Surjective (stoneCechUnit : ℕ → StoneCech ℕ) := by
  intro h
  let e := (isEmbedding_stoneCechUnit (X := ℕ)).toHomeomorphOfSurjective h
  have hCompact : CompactSpace ℕ := ⟨by
    have hImage := isCompact_univ.image e.symm.continuous
    simpa only [image_univ, e.symm.surjective.range_eq] using hImage⟩
  have : Finite ℕ := finite_of_compact_of_discrete
  exact Infinite.not_finite (α := ℕ) ‹Finite ℕ›

example :
    IsCompletelyRegular ℕ ∧
      DenseRange (stoneCechUnit : ℕ → StoneCech ℕ) ∧
      ¬ Function.Surjective (stoneCechUnit : ℕ → StoneCech ℕ) ∧
      compactifiedParity (stoneCechRangeHomeomorph (0 : ℕ)) = (false : Two) ∧
      compactifiedParity (stoneCechRangeHomeomorph (1 : ℕ)) = (true : Two) ∧
      stoneCechRangeHomeomorph (0 : ℕ) ≠ stoneCechRangeHomeomorph (1 : ℕ) := by
  have hX : IsCompletelyRegular ℕ :=
    isCompletelyRegular_of_subspace_homeomorph (K := CompHaus.of (StoneCech ℕ))
      stoneCechRangeHomeomorph
  refine ⟨hX, denseRange_stoneCechUnit, stoneCech_nat_not_surjective, ?_, ?_, ?_⟩
  · rw [stoneCechRangeHomeomorph_apply_coe]
    exact stoneCechExtend_stoneCechUnit parity_continuous 0
  · rw [stoneCechRangeHomeomorph_apply_coe]
    exact stoneCechExtend_stoneCechUnit parity_continuous 1
  · exact fun h ↦ Nat.zero_ne_one (stoneCechRangeHomeomorph.injective h)

end

end CompletelyRegularCompactificationExamples
