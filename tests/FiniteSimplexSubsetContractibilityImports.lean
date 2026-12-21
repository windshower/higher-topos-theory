module

import HigherToposTheory

open CategoryTheory MonoidalCategory HigherToposTheory SSet
open scoped Simplicial

universe u

example {K : SSet.{u}} [K.KanComplex] (hK : IsWeaklyContractible K) {n : ℕ}
    (X : (finiteSimplexSubsets K ⊗ Δ[n]).Subcomplex) (hX : FiniteSimplexSubsets.IsUpperClosed X)
    (hp : ∀ d, Function.Surjective ((FiniteSimplexSubsets.projection X).app d)) :
    IsWeaklyContractible X.toSSet :=
  FiniteSimplexSubsets.isWeaklyContractible hK X hX hp
