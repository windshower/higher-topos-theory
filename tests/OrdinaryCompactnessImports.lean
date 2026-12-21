module

import HigherToposTheory

/-!
Public API regression for HTT Definition A.1.1.1 through the Book root. The order condition
unfolds in an importing module, and the size universe `w` is independent of the universes of a
large category such as `Type 1`.
-/

open CategoryTheory HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.IsPosetFiltered
  , ``HigherToposTheory.isPosetFiltered_iff_isCardinalFiltered
  , ``HigherToposTheory.isPosetCompact_iff_forall_isColimit
  , ``HigherToposTheory.IsPosetCompact.of_le
  , ``HigherToposTheory.IsPosetSmall
  , ``HigherToposTheory.IsPosetSmall.exists_forall_isPosetCompact
  , ``HigherToposTheory.isPosetSmall_iff_isPresentable
  , ``HigherToposTheory.IsOrdinaryPresentable.isPosetSmall
  , ``HigherToposTheory.forall_isPosetSmall_iff_of_colimitGenerators
  ]

/-- A preorder with a greatest element meets the order condition at every cardinal. -/
example {J : Type} [Preorder J] [OrderTop J] (κ : Cardinal.{0}) : IsPosetFiltered J κ :=
  fun _ _ ↦ ⟨⊤, fun _ _ ↦ le_top⟩

/-- Small sets in universe `0` test objects of the large category `Type 1`. -/
example (X : Type 1) {κ τ : Cardinal.{0}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (h : IsPosetCompact.{0} X κ) (hκτ : κ ≤ τ) : IsPosetSmall.{0} X :=
  ⟨τ, inferInstance, h.of_le hκτ⟩
