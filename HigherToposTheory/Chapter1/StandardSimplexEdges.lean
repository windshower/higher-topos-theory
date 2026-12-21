module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Edges of the standard simplices

The vertices of `Δ[n]` are the elements of `Fin (n + 1)`, and an edge of `Δ[n]` never goes
from a larger vertex to a smaller one (`stdSimplex_le_of_edge`). For instance `Δ[1]` has no edge
from `1` to `0` (`stdSimplex_one_false_of_edge`), so its nondegenerate edge has no inverse. The
module imports only Mathlib.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The source of an edge of `Δ[n]` is at most its target. -/
theorem stdSimplex_le_of_edge {n : ℕ} {a b : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge a b) :
    a 0 ≤ b 0 := by
  have hs : e.edge 0 = a 0 := congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ z 0) e.src_eq
  have ht : e.edge 1 = b 0 := congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ z 0) e.tgt_eq
  exact hs ▸ ht ▸ stdSimplex.monotone_apply e.edge (by decide : (0 : Fin 2) ≤ 1)

/-- The standard simplex `Δ[1]` has no edge from the vertex `1` to the vertex `0`. -/
theorem stdSimplex_one_false_of_edge {a b : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (ha : a 0 = 1) (hb : b 0 = 0) : False :=
  absurd (ha ▸ hb ▸ stdSimplex_le_of_edge e) (by decide)

end HigherToposTheory
