module

import HigherToposTheory.Chapter7.HomotopyDimensionParacompact
import HigherToposTheory.Chapter7.StrictSheafGlobalSections
import Mathlib.Topology.Instances.Nat

/-!
# Sheaves of spaces on zero-dimensional spaces

Let `X` be nonempty, paracompact and Hausdorff, of covering dimension `0`. By HTT Theorem 7.2.3.6
every sheaf of spaces on `X` whose map to the final sheaf is an effective epimorphism has a global
section. We apply this to the discrete space of natural numbers and to the Cantor space `ℕ → Bool`.

The Cantor space is compact and not discrete, so there the local sections cannot be taken on single
points: they have to be found on a finite partition into open subsets.

The homotopy dimension of `Shv(X)` is exactly `0` for these spaces. The sheaf with no section on any
nonempty open subset has no global section, so the connectivity hypothesis cannot be dropped.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.HomotopyDimensionParacompact

noncomputable section

/-- The empty sheaf shows that homotopy dimension at most `-1` fails on a nonempty space. -/
theorem not_hasHomotopyDimensionLE_bot {X : Type (u + 1)} [TopologicalSpace X] [Nonempty X]
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    ¬ HasHomotopyDimensionLE (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) t ⊥ := by
  intro h
  have h' := (nonempty_edge_iff_nonempty_sheafSections_top ht _).1
    ((hasHomotopyDimensionLE_bot_iff ht).1 h (openSubterminal ⊥))
  obtain ⟨x⟩ := ‹Nonempty X›
  exact nonempty_sheafSections_openSubterminal_iff.1 h' (Opens.mem_top x)

section DimensionZero

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]

/-- In covering dimension `0`, a sheaf which covers the final sheaf has a global section. -/
theorem nonempty_sheafSections_top_of_isEffectiveEpimorphism (hX : HasCoveringDimLE X 0)
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F t)
    (hf : IsEffectiveEpimorphism f) : Nonempty ((sheafSections F ⊤) _⦋0⦌) :=
  (nonempty_edge_iff_nonempty_sheafSections_top ht F).1
    ((hasHomotopyDimensionLE_sheavesOfSpace X hX).2 t ht F f ((isNConnective_zero_iff f).2 hf))

/-- If moreover `X` is nonempty, then the homotopy dimension of `Shv(X)` is exactly `0`. -/
theorem exists_isFinal_homotopyDimension_zero [Nonempty X] (hX : HasCoveringDimLE X 0) :
    ∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ∧
      HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t 0 ∧
        ¬ HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ⊥ :=
  have ⟨⟨t, ht⟩, h⟩ := hasHomotopyDimensionLE_sheavesOfSpace X hX
  ⟨t, ht, h t ht, not_hasHomotopyDimensionLE_bot ht⟩

end DimensionZero

/-- On the discrete space of natural numbers. -/
example {t : (sheavesOfSpace (ULift.{1} ℕ) spaces.{0} : SSet.{1}) _⦋0⦌} (ht : IsFinal _ t)
    {F : (sheavesOfSpace (ULift.{1} ℕ) spaces.{0} : SSet.{1}) _⦋0⦌} (f : Edge F t)
    (hf : IsEffectiveEpimorphism f) : Nonempty ((sheafSections F ⊤) _⦋0⦌) :=
  nonempty_sheafSections_top_of_isEffectiveEpimorphism (hasCoveringDimLE_zero_of_discrete ℕ) ht f hf

/-- The Cantor space has covering dimension `0`. -/
theorem hasCoveringDimLE_cantor : HasCoveringDimLE (ℕ → Bool) 0 :=
  hasCoveringDimLE_zero_of_compact_t2_totallyDisconnected _

/-- The Cantor space is not discrete. -/
example : ¬ DiscreteTopology (ℕ → Bool) := fun _ ↦
  not_finite_iff_infinite.2 inferInstance (finite_of_compact_of_discrete (X := ℕ → Bool))

/-- On the Cantor space, a sheaf which covers the final sheaf has a global section. -/
example {t : (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) _⦋0⦌}
    (ht : IsFinal _ t) {F : (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) _⦋0⦌}
    (f : Edge F t) (hf : IsEffectiveEpimorphism f) : Nonempty ((sheafSections F ⊤) _⦋0⦌) :=
  nonempty_sheafSections_top_of_isEffectiveEpimorphism hasCoveringDimLE_cantor ht f hf

/-- The infinity-topos of sheaves on the Cantor space has homotopy dimension exactly `0`. -/
example : ∃ t, IsFinal (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) t ∧
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) t 0 ∧
      ¬ HasHomotopyDimensionLE (sheavesOfSpace (ULift.{1} (ℕ → Bool)) spaces.{0} : SSet.{1}) t ⊥ :=
  exists_isFinal_homotopyDimension_zero hasCoveringDimLE_cantor

/-- On the empty space the same sheaf has a global section, and the bound improves to `-1`. -/
example {t : (sheavesOfSpace (ULift.{1} Empty) spaces.{0} : SSet.{1}) _⦋0⦌} (ht : IsFinal _ t) :
    Nonempty (Edge t (openSubterminal ⊥)) :=
  (hasHomotopyDimensionLE_bot_iff ht).1
    (hasHomotopyDimensionLE_sheavesOfSpace_of_coveringDim_le
      ((coveringDim_eq_bot_iff Empty).2 inferInstance).le ht) _

end

end HigherToposTheory.Examples.HomotopyDimensionParacompact
