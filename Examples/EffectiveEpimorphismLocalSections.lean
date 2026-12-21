module

import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import Mathlib.Logic.Small.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Maps to the final sheaf which are not effective epimorphisms

For an open subset `W` of `X` the map from the subterminal sheaf `s_W` to the final sheaf is an
effective epimorphism only if `W = X`. We give two cases with `W ≠ X`: the complement of the origin
in the real line, which is dense, and a proper open subset of a discrete space which is not
homeomorphic to a space in the smaller universe.
-/

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.EffectiveEpimorphismLocalSections

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- If `s_W` covers a final sheaf, then `W` is the whole space. -/
theorem eq_top_of_isEffectiveEpimorphism {W : Opens X}
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : SSet.Edge (openSubterminal W) t} (hf : IsEffectiveEpimorphism f) : W = ⊤ := by
  refine top_le_iff.1 fun x hx ↦ ?_
  obtain ⟨V, hxV, -, hV⟩ := hf.exists_nonempty_sheafSections_of_isFinal ht hx
  exact nonempty_sheafSections_openSubterminal_iff.1 hV hxV

/-- The map from `s_W` to a final sheaf exists for every `W`. For `W = X` the identity is an
effective epimorphism, and for `W ≠ X` no map is. -/
theorem exists_edge_not_isEffectiveEpimorphism {W : Opens X} (hW : W ≠ ⊤) :
    ∃ f : SSet.Edge (openSubterminal W) (openSubterminal (⊤ : Opens X)),
      ¬ IsEffectiveEpimorphism f := by
  obtain ⟨e, h₁, h₀⟩ := (isFinal_openSubterminal_top (X := X)).exists_hom (openSubterminal W)
  exact ⟨SSet.Edge.mk e h₁ h₀, fun h ↦
    hW (eq_top_of_isEffectiveEpimorphism isFinal_openSubterminal_top h)⟩

example : IsEffectiveEpimorphism (SSet.Edge.id (openSubterminal (⊤ : Opens X))) :=
  isEffectiveEpimorphism_id _

/-- The complement of the origin in the real line. -/
def puncturedLine : Opens (ULift.{1} ℝ) :=
  ⟨{x | x.down ≠ 0}, isOpen_ne.preimage continuous_uliftDown⟩

/-- The sheaf `s_W` of the punctured line has a section on the dense open subset `W`, but it does
not cover the final sheaf, since no neighborhood of the origin has a section. -/
theorem puncturedLine_not_isEffectiveEpimorphism :
    Nonempty ((sheafSections (openSubterminal.{0} puncturedLine) puncturedLine) _⦋0⦌) ∧
      ∃ f : SSet.Edge (openSubterminal.{0} puncturedLine) (openSubterminal ⊤),
        ¬ IsEffectiveEpimorphism f :=
  ⟨nonempty_sheafSections_openSubterminal_iff.2 le_rfl,
    exists_edge_not_isEffectiveEpimorphism fun h ↦
      (h ▸ trivial : (ULift.up 0 : ULift.{1} ℝ) ∈ puncturedLine) rfl⟩

section Large

local instance : TopologicalSpace (Type u) := ⊥

/-- The class of types in `Type u`, with the discrete topology, is a space in `Type (u + 1)` which
is not homeomorphic to one in `Type u`. The empty sheaf on it does not cover the final sheaf. -/
theorem large_not_isEffectiveEpimorphism :
    (¬ ∃ (Y : Type u) (_ : TopologicalSpace Y), Nonempty (Type u ≃ₜ Y)) ∧
      ∃ f : SSet.Edge (openSubterminal.{u} (⊥ : Opens (Type u))) (openSubterminal ⊤),
        ¬ IsEffectiveEpimorphism f :=
  ⟨fun ⟨Y, _, ⟨e⟩⟩ ↦ not_small_type.{u, u} ⟨Y, ⟨e.toEquiv⟩⟩,
    exists_edge_not_isEffectiveEpimorphism bot_ne_top⟩

end Large

end HigherToposTheory.Examples.EffectiveEpimorphismLocalSections
