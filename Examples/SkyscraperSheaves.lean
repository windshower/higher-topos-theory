module

import HigherToposTheory.Chapter7.SkyscraperSheaves
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Skyscraper sheaves on the real line, or its lift to the next universe.

1. The skyscraper sheaf at `0` with values in `Bool` has two components of sections on the whole
   line, and one component on the open subset of positive numbers.
2. For every sheaf of spaces `F` on a space `X` and every `a : A`, there is a morphism from `F` to a
   skyscraper sheaf which takes all sections near `x` to `a`.
3. The final sheaf on the real line has at least two homotopy classes of morphisms to the skyscraper
   sheaf at `0` with values in `Bool`. So this sheaf, which is `0`-truncated, is not subterminal.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open scoped Simplicial

universe u

namespace SkyscraperSheavesExamples

noncomputable section

/-- The real line in `Type 1`. -/
abbrev Line : Type 1 := ULift.{1} ℝ

/-- The open subset of positive numbers. -/
def positive : Opens Line := ⟨{y | 0 < y.down}, isOpen_lt continuous_const continuous_uliftDown⟩

abbrev skyscraper : (sheavesOfSpace Line spaces.{0} : SSet.{1}) _⦋0⦌ :=
  skyscraperSheaf (ULift.up 0) Bool

/-- 1. There are two components of global sections. -/
def globalComponents : π₀ (sheafSections skyscraper ⊤) ≃ Bool :=
  (skyscraperSectionsEquiv _ _ _).trans
    { toFun s := s ⟨trivial⟩
      invFun b := fun _ ↦ b
      left_inv _ := rfl
      right_inv _ := rfl }

/-- 1. There is one component of sections away from the point. -/
theorem subsingleton_components_positive : Subsingleton (π₀ (sheafSections skyscraper positive)) :=
  have : IsEmpty (PLift (ULift.up (0 : ℝ) ∈ positive)) := ⟨fun h ↦ lt_irrefl (0 : ℝ) h.down⟩
  (skyscraperSectionsEquiv _ _ _).subsingleton

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- 2. Constant families give morphisms to a skyscraper sheaf. -/
theorem exists_constant_edge (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (x : X)
    {A : Type u} (a : A) : ∃ f : SSet.Edge F (skyscraperSheaf x A), ∀ (V : Opens X) (hx : x ∈ V)
      (c : π₀ (sheafSections F V)),
        skyscraperSectionsEquiv x A V (mapπ₀ (sheafSectionsMap f V) c) ⟨hx⟩ = a :=
  exists_edge_skyscraperSheaf F x A (fun _ _ _ ↦ a) fun _ _ _ _ _ ↦ rfl

/-- 3. The final sheaf has two different morphisms to the skyscraper sheaf. -/
theorem exists_edges_ne : ∃ f f' : SSet.Edge (openSubterminal (⊤ : Opens Line)) skyscraper,
    HomotopyCategory.homMk f ≠ HomotopyCategory.homMk f' := by
  obtain ⟨f, hf⟩ := exists_constant_edge (openSubterminal (⊤ : Opens Line)) (ULift.up 0) true
  obtain ⟨f', hf'⟩ := exists_constant_edge (openSubterminal (⊤ : Opens Line)) (ULift.up 0) false
  refine ⟨f, f', fun h ↦ ?_⟩
  obtain ⟨s⟩ := (nonempty_sheafSections_openSubterminal_iff (W := (⊤ : Opens Line))
    (V := ⊤)).2 le_rfl
  have h₁ := hf ⊤ trivial (π₀.mk s)
  rw [mapπ₀_sheafSectionsMap_eq_of_homMk_eq h ⊤, hf' ⊤ trivial (π₀.mk s)] at h₁
  exact Bool.false_ne_true h₁

end

end SkyscraperSheavesExamples
