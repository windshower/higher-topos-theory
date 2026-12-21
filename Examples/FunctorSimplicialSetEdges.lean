module

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges

/-! The walking arrow, viewed as a homotopy between the two maps from the
point, gives an edge of `Fun(Δ⁰, Δ¹)` between two distinct vertices. The
degenerate edge at a vertex corresponds to the constant homotopy. -/

open CategoryTheory HigherToposTheory SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

private noncomputable abbrev vertex (i : Fin 2) : functorSimplicialSet (Δ[0] : SSet.{0}) Δ[1] _⦋0⦌ :=
  (functorSimplicialSetVertexEquiv _ _).symm (stdSimplex.δ i)

/-- The projection `Δ⁰ × Δ¹ ⟶ Δ¹` is a homotopy from the inclusion of the
initial vertex to the inclusion of the final vertex. -/
private noncomputable def arrowHomotopy :
    SSet.Homotopy (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) (stdSimplex.δ 0) where
  h := snd _ _
  h₀ := by
    change ι₀ ≫ snd _ _ = _
    rw [ι₀_snd, stdSimplex.δ_one_eq_const]
    rfl
  h₁ := by
    change ι₁ ≫ snd _ _ = _
    rw [ι₁_snd, stdSimplex.δ_zero_eq_const]
    rfl
  rel := ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{0}))).isInitialObj
    (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _

example : ∃ e : SSet.Edge (vertex 1) (vertex 0),
    (functorSimplicialSetEdgeEquiv _ _ e).h = snd _ _ ∧ vertex 1 ≠ vertex 0 := by
  refine ⟨(functorSimplicialSetEdgeEquiv _ _).symm arrowHomotopy, ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
    rfl
  · intro h
    -- Equal vertices would give equal coface maps `⦋0⦌ ⟶ ⦋1⦌`, since the standard
    -- simplex functor is faithful.
    have hδ : stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 2)) =
        stdSimplex.map (SimplexCategory.δ 0) :=
      (functorSimplicialSetVertexEquiv _ _).symm.injective h
    exact (by decide : SimplexCategory.δ (1 : Fin 2) ≠ SimplexCategory.δ 0)
      (stdSimplex.fullyFaithful.map_injective hδ)

/-- The degenerate edge at the vertex of a map is the constant homotopy. -/
example {K C : SSet.{0}} (f : K ⟶ C) :
    (functorSimplicialSetEdgeEquiv f f (SSet.Edge.id _)).h = fst K Δ[1] ≫ f := by
  have hf := functorSimplicialSetVertexEquiv_apply ((functorSimplicialSetVertexEquiv K C).symm f)
  rw [Equiv.apply_symm_apply] at hf
  rw [functorSimplicialSetEdgeEquiv_apply_h, SSet.Edge.id_edge]
  change functorSimplicialSetSimplexEquiv K C ⦋1⦌
    ((functorSimplicialSet K C).map (SimplexCategory.σ 0).op _) = _
  conv_rhs => rw [hf]
  rw [functorSimplicialSetSimplexEquiv_naturality, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
