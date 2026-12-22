module

import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions

/-!
# Subterminal sheaves with local sections are ∞-connective

Let `F` be a `(-1)`-truncated sheaf of spaces on `X`. Its sections over `V` are empty or
contractible. If `F` has a section near every point, then the local boundary fillers hold in every
degree: in degree `0` by the local sections, in degree `k + 1` because a map from `∂Δ[k + 1]` to
`F(V)` has a vertex, so `F(V)` is contractible and the map extends to `Δ[k + 1]` over `V` itself.
Hence the map from `F` to a final sheaf is `∞`-connective.

For the open subterminal sheaf `s_U` this gives: the map `s_U ⟶ s_X` is `∞`-connective exactly when
`U = X`. The converse direction uses only degree `0`.
-/

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LocalFillersHomotopyGroups

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- Every map from the boundary of a simplex to a final object of `spaces` extends to the
simplex. -/
theorem exists_extension_of_isFinal {y : spaces.{u} _⦋0⦌} (hy : IsFinal spaces.{u} y) (m : ℕ)
    (g : (∂Δ[m] : SSet.{u}) ⟶ (spaces.vertexEquiv y).obj) :
    ∃ h : (Δ[m] : SSet.{u}) ⟶ (spaces.vertexEquiv y).obj, (SSet.boundary m).ι ≫ h = g := by
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  let : Y.obj.KanComplex := Y.property
  have h := (isTruncatedObject_neg_two_iff_isFinal _).2 hy
  change IsTruncatedObject (-2) (spaces.ofKan (KanCat.of Y.obj)) at h
  rw [isTruncatedObject_spaces_iff] at h
  exact (isHomotopyTruncated_iff_exists_simplex_extension (-2)).1 h m (by omega) g

/-- **Subterminal sheaves with local sections are `∞`-connective.** -/
theorem isNConnective_top_of_isTruncatedObject_neg_one
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) (f : Edge F t)
    (hF : IsTruncatedObject (-1) F)
    (hloc : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty ((sheafSections F V) _⦋0⦌)) :
    IsNConnective ⊤ f := by
  refine isNConnective_of_local_boundary_fillers ht f fun k _ V g x hx ↦ ?_
  cases k with
  | zero =>
    obtain ⟨W, hxW, ⟨s⟩⟩ := hloc x
    exact ⟨W ⊓ V, inf_le_right, ⟨hxW, hx⟩,
      SSet.yonedaEquiv.symm ((sheafSectionsRestriction F inf_le_left).app _ s), by ext⟩
  | succ k =>
    have hne : Nonempty ((sheafSections F V) _⦋0⦌) := ⟨g.app _ (boundaryLastVertex k)⟩
    obtain ⟨h, hh⟩ := exists_extension_of_isFinal
      (isFinal_of_isTruncatedObject_neg_one (isTruncatedObject_sheafValue hF V) hne) (k + 1)
      (g ≫ sheafSectionsRestriction F le_rfl)
    exact ⟨V, le_rfl, hx, h, hh⟩

/-- **The open subterminal sheaf `s_U` is `∞`-connective exactly when `U = X`.** -/
theorem isNConnective_top_openSubterminal_iff (U : Opens X)
    (f : Edge (openSubterminal U) (openSubterminal (⊤ : Opens X))) :
    IsNConnective ⊤ f ↔ U = ⊤ := by
  refine ⟨fun hf ↦ ?_, fun hU ↦ ?_⟩
  · refine top_le_iff.1 fun x _ ↦ ?_
    obtain ⟨V, hxV, hV⟩ := hf.exists_nonempty_sheafSections isFinal_openSubterminal_top
      (WithBot.coe_le_coe.2 bot_le) x
    exact nonempty_sheafSections_openSubterminal_iff.1 hV hxV
  · subst hU
    exact isNConnective_top_of_isTruncatedObject_neg_one isFinal_openSubterminal_top f
      (isTruncatedObject_openSubterminal ⊤) fun _ ↦
        ⟨⊤, trivial, nonempty_sheafSections_openSubterminal_iff.2 le_rfl⟩

/-- A map `s_X ⟶ s_X` exists, so `s_X` is an `∞`-connective sheaf. -/
example : ∃ f : Edge (openSubterminal (⊤ : Opens X)) (openSubterminal (⊤ : Opens X)),
    IsNConnective ⊤ f := by
  obtain ⟨e, h₁, h₀⟩ :=
    (isFinal_openSubterminal_top (X := X)).exists_hom (openSubterminal (⊤ : Opens X))
  exact ⟨Edge.mk e h₁ h₀, (isNConnective_top_openSubterminal_iff ⊤ _).2 rfl⟩

end HigherToposTheory.Examples.LocalFillersHomotopyGroups
