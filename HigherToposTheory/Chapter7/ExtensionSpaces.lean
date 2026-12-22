module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Topology.Category.TopCat.Opens

/-!
# The space of extensions of a map from a subset

Let `A` be a subset of a topological space `X` and `f₀ : A ⟶ Z` a continuous map. The pairs `(x, z)`
in `X × Z` with `z = f₀ x` whenever `x ∈ A` form a space over `X`. Its sections over an open subset
`V` are the continuous maps `V ⟶ Z` which agree with `f₀` on `A ∩ V`. The proof of
[HTT Corollary 7.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=758) (April 9, 2017,
printed pp. 740–741) studies the sheaf of these sections for `Z = Sᵐ`.

The universe of `Z` may be smaller than the one of `X`, so that `Z` can be a sphere in `Type` and
`X` a space in any universe. For `X : TopCat.{u + 1}` and `Z : Type u` the universes have to be
given explicitly, as in `extensionOver.{u + 1, u} A f₀`.

## Main definitions

- `ExtensionSpace A f₀`: the space of pairs, and `extensionOver A f₀`: the same space over `X`.
- `extensionOverSectionEquiv`: the maps `V × T ⟶ ExtensionSpace A f₀` over `V` are the maps
  `V × T ⟶ Z` which agree with `f₀` over `A`.
-/

public section

open CategoryTheory TopologicalSpace

universe u v w

namespace HigherToposTheory

noncomputable section

variable {X : TopCat.{max u v}} (A : Set X) {Z : Type v} [TopologicalSpace Z] (f₀ : C(A, Z))

/-- The pairs `(x, z)` with `z = f₀ x` whenever `x ∈ A`. This subspace of `X × Z` need not be closed
when `A` is not open. -/
abbrev ExtensionSpace : Type (max u v) := { q : X × Z // ∀ h : q.1 ∈ A, q.2 = f₀ ⟨q.1, h⟩ }

/-- The space `ExtensionSpace A f₀` over `X`. Its sections over an open subset `V` are the
continuous maps `V ⟶ Z` extending `f₀` on `A ∩ V`. -/
@[expose] def extensionOver : Over X :=
  Over.mk (TopCat.ofHom (X := TopCat.of (ExtensionSpace A f₀))
    (ContinuousMap.fst.comp ⟨Subtype.val, continuous_subtype_val⟩))

/-- The maps `V × T ⟶ ExtensionSpace A f₀` over `V` are the maps `V × T ⟶ Z` which agree with
`f₀` over `A`. For `T = |Δⁿ|` these are the relative singular `n`-simplices over `V`, and for
`T = |K|` with `K` finite the maps `K ⟶ Sing_X(V, ExtensionSpace A f₀)`
(`relativeSingularHomEquiv`). -/
def extensionOverSectionEquiv (V : Opens X) (T : Type w) [TopologicalSpace T] :
    { f : C(V × T, (extensionOver A f₀).left) // ∀ z, (extensionOver A f₀).hom (f z) = z.1 } ≃
      { g : C(V × T, Z) // ∀ z (h : (z.1 : X) ∈ A), g z = f₀ ⟨z.1, h⟩ } where
  toFun f := ⟨⟨fun z ↦ (show ExtensionSpace A f₀ from f.1 z).1.2,
      continuous_snd.comp (continuous_subtype_val.comp f.1.continuous)⟩,
    fun z h ↦ by
      let q : ExtensionSpace A f₀ := f.1 z
      have hp : q.1.1 = (z.1 : X) := f.2 z
      exact (q.2 (hp ▸ h)).trans (congrArg f₀ (Subtype.ext hp))⟩
  invFun g := ⟨⟨fun z ↦ ⟨((z.1 : X), g.1 z), fun h ↦ g.2 z h⟩, by fun_prop⟩, fun _ ↦ rfl⟩
  left_inv f :=
    Subtype.ext (ContinuousMap.ext fun z ↦ Subtype.ext (Prod.ext (f.2 z).symm rfl))
  right_inv g := rfl

end

end HigherToposTheory
