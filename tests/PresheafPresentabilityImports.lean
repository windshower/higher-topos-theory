module

import HigherToposTheory.Chapter5.PresheafPresentability

/-!
Narrow-import regression test for `HigherToposTheory.Chapter5.PresheafPresentability`
(HTT Example 5.4.2.7, Definition 5.5.0.1, and Example 5.5.1.8).
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

/-- Multi-step narrow-import check: every completely compact object in `printedPresheaves A` is
`κ`-compact for every `u`-small regular cardinal `κ`, and `printedPresheaves A` is presentable
together with its one-step universe lift. -/
example (A : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {x : (printedPresheaves A) _⦋0⦌} (hx : IsCompletelyCompact.{u, u + 1} x) :
    IsKappaCompactObject.{u + 1, u, u} κ x ∧
      IsPresentableQuasicategory.{u, u + 2}
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj (printedPresheaves A)) :=
  ⟨hx.isKappaCompactObject (isKappaAccessibleQuasicategory_printedPresheaves A hκ).1,
    isPresentableQuasicategory_printedPresheaves_ulift A⟩

example : List Lean.Name := [
  ``HigherToposTheory.isLocallySmallQuasicategory_printedPresheaves,
  ``HigherToposTheory.isLocallySmallQuasicategory_spaces,
  ``HigherToposTheory.admitsSmallColimits_printedPresheaves,
  ``HigherToposTheory.admitsSmallColimits_spaces,
  ``HigherToposTheory.IsCompletelyCompact.isKappaCompactObject,
  ``HigherToposTheory.isKappaAccessibleQuasicategory_printedPresheaves,
  ``HigherToposTheory.isAccessibleQuasicategory_printedPresheaves,
  ``HigherToposTheory.isKappaAccessibleQuasicategory_spaces,
  ``HigherToposTheory.isAccessibleQuasicategory_spaces,
  ``HigherToposTheory.isPresentableQuasicategory_printedPresheaves,
  ``HigherToposTheory.isPresentableQuasicategory_spaces,
  ``HigherToposTheory.isAccessibleQuasicategory_printedPresheaves_ulift,
  ``HigherToposTheory.isAccessibleQuasicategory_spaces_ulift,
  ``HigherToposTheory.isPresentableQuasicategory_printedPresheaves_ulift,
  ``HigherToposTheory.isPresentableQuasicategory_spaces_ulift]
