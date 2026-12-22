module

import HigherToposTheory.Chapter7.FibreLocalFillers

/-!
# Fibres of the subterminal sheaf of an open subset

Let `s_U` be the subterminal sheaf of an open subset `U` of `X`. Fillers for `k = 0` in the fibres
of an `n`-connective morphism `f : F ⟶ G` say that `F` has local sections wherever `G` has a
section. For `f : s_U ⟶ s_X` this forces `U = X`, so the connectivity hypothesis cannot be dropped.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.FibreLocalFillers

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The source of an `n`-connective morphism with `n ≥ 0` has local sections wherever the target has
a section, seen from the fibre. -/
theorem exists_nonempty_sheafSections {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {f : Edge F G} {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) (hn : 0 ≤ n) {U : Opens X}
    (s : (sheafSections G U) _⦋0⦌) {x : X} (hx : x ∈ U) :
    ∃ W ≤ U, x ∈ W ∧ Nonempty ((sheafSections F W) _⦋0⦌) := by
  obtain ⟨E, hE, hS⟩ := hf.exists_sheafFibre s
  let g : (∂Δ[0] : SSet.{u}) ⟶ sheafSections E U :=
    (SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot :
      Limits.IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).to _
  obtain ⟨W, hWU, hxW, φ, -⟩ := hE 0 hn U le_rfl g x hx
  obtain ⟨-, -, -, -, e, -⟩ := hS W hWU
  exact ⟨W, hWU, hxW, ⟨(spacesHom e).hom.app _ (SSet.yonedaEquiv φ)⟩⟩

/-- A `0`-connective morphism `s_U ⟶ s_X` exists only for `U = X`. -/
theorem eq_top_of_isNConnective {U : Opens X}
    {f : Edge (openSubterminal U) (openSubterminal (⊤ : Opens X))} (hf : IsNConnective 0 f) :
    U = ⊤ := by
  obtain ⟨s⟩ := nonempty_sheafSections_openSubterminal_iff.2 (le_refl (⊤ : Opens X))
  refine top_le_iff.1 fun x hx ↦ ?_
  obtain ⟨W, -, hxW, hW⟩ := exists_nonempty_sheafSections hf le_rfl s hx
  exact nonempty_sheafSections_openSubterminal_iff.1 hW hxW

end HigherToposTheory.Examples.FibreLocalFillers
