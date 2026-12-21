module

public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Opposites of terminal simplicial sets

The involution `X ↦ Xᵒᵖ` of simplicial sets is an equivalence of categories, so the opposite of
a terminal simplicial set is terminal (`isTerminalOpOfIsTerminal`). The module imports only
Mathlib.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

/-- The opposite of a terminal simplicial set is terminal. -/
noncomputable def isTerminalOpOfIsTerminal {X : SSet.{u}} (hX : IsTerminal X) : IsTerminal X.op :=
  letI : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  hX.isTerminalObj SSet.opFunctor

end HigherToposTheory
