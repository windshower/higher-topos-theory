module

import HigherToposTheory.Chapter7.FibreLocalFillers

/-!
Import and exposure check for `HigherToposTheory.Chapter7.FibreLocalFillers`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``exists_edge_isFinal_infSheaves,
  ``sheafFibre,
  ``sheafFibreMap,
  ``IsNConnective.exists_local_boundary_filler_sheafFibre,
  ``exists_isPullbackSquare_sheafFibre,
  ``IsNConnective.exists_sheafFibre]

-- The fibre of an `∞`-connective morphism has fillers in every degree, seen from the narrow import.
example {X : Type (u + 1)} [TopologicalSpace X]
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective ⊤ f) {U : Opens X} (s : (sheafSections G U) _⦋0⦌) {x : X} (hx : x ∈ U) :
    ∃ E : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      ∀ (k : ℕ) (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections E U), ∃ (W : Opens X) (hWU : W ≤ U),
        x ∈ W ∧ ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections E W,
          (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction E hWU :=
  let ⟨E, hE, _⟩ := hf.exists_sheafFibre s
  ⟨E, fun k g ↦ hE k (WithBot.coe_le_coe.2 le_top) U le_rfl g x hx⟩

-- The morphism from the fibre is the upper side of the square given by the pullback functor.
example {X : Type (u + 1)} [TopologicalSpace X] {U : Opens X}
    {F G t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {h : Edge t ((infSheaves U spaces.{u}).app (op ⦋0⦌) G)}
    (P : SlicePullback (SSet.const t) (SSet.const ((infSheaves U spaces.{u}).app (op ⦋0⦌) G))
      (SSet.yonedaEquiv.symm h.edge)) (f : Edge F G) :
    sheafFibreMap P f =
      (P.edge _).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex _) := rfl
