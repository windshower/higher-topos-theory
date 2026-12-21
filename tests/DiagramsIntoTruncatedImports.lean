module

import HigherToposTheory.Chapter5.DiagramsIntoTruncated

/-!
A `module` import of `HigherToposTheory.Chapter5.DiagramsIntoTruncated` exposes its public
declarations, including the defining equation of the value of a morphism of diagrams.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

example : List Lean.Name :=
  [``hasLift_ihom_map_of_lastVertex, ``isTruncatedObject_functionSpaceVertexEquiv,
    ``exists_edge_functionSpace_of_natural, ``homMk_eq_of_functionSpaceEdgeValue,
    ``homMk_functionSpaceEdgeValue_eq]

-- The identity of a diagram has degenerate values.
example {K C : SSet.{0}} (a : K ⟶ C) (x : K _⦋0⦌) :
    functionSpaceEdgeValue (Edge.id (functionSpaceVertexEquiv K C a)) x = Edge.id _ := by
  have h := (functionSpaceEdgeValue (Edge.id (functionSpaceVertexEquiv K C a)) x).src_eq
  ext
  rw [functionSpaceEdgeValue_edge, Edge.id_edge, SSet.σ_naturality_apply] at h ⊢
  rw [Edge.id_edge, ← h]
  exact congrArg _ (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).symm
