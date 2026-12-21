module

import HigherToposTheory.Chapter5.IdempotentCompleteness

/-!
# Idempotent diagrams in the terminal quasicategory

Both cone existence clauses apply to the same supplied idempotent diagram
in the terminal simplicial set.
-/

open CategoryTheory Limits SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (Idem)

namespace HigherToposTheory.Examples

example (F : Idempotent (Δ[0] : SSet.{1})) :
    ∃ c : simplicialRightCone Idem.{1} ⟶ (Δ[0] : SSet.{1}),
      ∃ l : simplicialJoin (Δ[0] : SSet.{1}) Idem.{1} ⟶ (Δ[0] : SSet.{1}),
        simplicialRightConeDiagram.app _ ≫ c = F ∧ IsColimitDiagram c ∧
          simplicialJoinInr _ _ ≫ l = F ∧ IsLimitDiagram l := by
  let : (Δ[0] : SSet.{1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  let h : IsIdempotentComplete (Δ[0] : SSet.{1}) := fun G ↦
    ⟨stdSimplex.isTerminalObj₀.from IdemPlus.{1}, stdSimplex.isTerminalObj₀.hom_ext _ G⟩
  let criterion := isIdempotentComplete_tfae (C := (Δ[0] : SSet.{1}))
  have colimits := (criterion.out 1 2).1 h
  have limits : ∀ G : Idempotent (Δ[0] : SSet.{1}),
      ∃ l : simplicialJoin (Δ[0] : SSet.{1}) Idem.{1} ⟶ (Δ[0] : SSet.{1}),
        simplicialJoinInr _ _ ≫ l = G ∧ IsLimitDiagram l :=
    (criterion.out 2 3).1 colimits
  obtain ⟨c, hc, hcolim⟩ := colimits F
  obtain ⟨l, hl, hlim⟩ := limits F
  exact ⟨c, l, hc, hcolim, hl, hlim⟩

end HigherToposTheory.Examples
