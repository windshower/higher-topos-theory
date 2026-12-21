module

import HigherToposTheory.Chapter1.StandardSimplexEdges
import HigherToposTheory.Chapter1.OppositeTerminal
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
Narrow-import checks for the light modules `HigherToposTheory.Chapter1.StandardSimplexEdges` and
`HigherToposTheory.Chapter1.OppositeTerminal`. This file is a module, so it sees only what they
export publicly.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

-- `Δ[1]` has no edge from the vertex `1` to the vertex `0`.
example : IsEmpty (Edge (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)) :=
  ⟨fun e ↦ stdSimplex_one_false_of_edge e rfl rfl⟩

-- In `Δ[2]`, an edge ending at the vertex `0` starts there.
example {a : (Δ[2] : SSet.{0}) _⦋0⦌} (e : Edge a (stdSimplex.obj₀Equiv.symm 0)) : a 0 = 0 :=
  Fin.le_zero_iff.1 (stdSimplex_le_of_edge e)

-- The opposite of the point and the opposite of the chosen terminal object are terminal.
noncomputable example : IsTerminal (Δ[0] : SSet.{0}).op :=
  isTerminalOpOfIsTerminal stdSimplex.isTerminalObj₀

noncomputable example : IsTerminal (⊤_ SSet.{0}).op := isTerminalOpOfIsTerminal terminalIsTerminal
