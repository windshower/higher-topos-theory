module

import HigherToposTheory.Chapter5.FactorizationSystems

/-! `Chapter5/FactorizationSystems` re-exports the shared helpers of
`Chapter5/FactorizationHelpers`, so a caller that imports only `FactorizationSystems` sees them.
The interval maps unfold for such a caller: on `Δ¹ × {0}` the maximum is the identity and the
minimum is constant at `0`. -/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

example : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ intervalMax = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

example : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ intervalMin =
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

example : List Lean.Name :=
  [``edgeSource, ``edgeTarget, ``IsEquivalenceEdge, ``ordinalProductMap, ``intervalMin,
    ``intervalMax, ``curry_vertex, ``isIso_homMk_of_edge_eq, ``edgeIso_of_invStruct,
    ``isEquivalenceEdge_iff_pointwise]
