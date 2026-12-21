module

import HigherToposTheory.Chapter3.RelativeMarkedPrism

/-! Two cases of HTT Lemma 3.2.1.9 on a standard simplex.

* With `K' = ∂Δⁿ` and `A = {n}` the hypothesis holds and the conclusion is Lemma 3.2.1.8, whose
  marking `finalVertexMarkedPrism n` has the same marked edges as `verticalMarkedPrism Δⁿ {n}`.
* With `K' = Λⁿ⁺¹ᵢ` for `i ≠ n + 1` and `A = {n + 1}` the hypothesis holds as well: the two
  nondegenerate simplices outside the horn, `Δⁿ⁺¹` and its `i`-th face, both end at `n + 1`. -/

open CategoryTheory MonoidalCategory HigherToposTheory SSet Opposite
open scoped Simplicial

namespace HigherToposTheory.Examples

open MarkedSSet

/-- The final vertex of a simplex of `Δᴺ`. -/
private theorem stdSimplex_finalVertex {N m : ℕ} (σ : (Δ[N] : SSet.{0}) _⦋m⦌) :
    (Δ[N] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op σ =
      stdSimplex.obj₀Equiv.symm (σ (Fin.last m)) := by
  ext j
  rfl

/-- A simplex of `Δᴺ` through the vertex `N` ends at `N`. -/
private theorem stdSimplex_finalVertex_of_mem_range {N m : ℕ} (σ : (Δ[N] : SSet.{0}) _⦋m⦌)
    (h : Fin.last N ∈ Set.range σ) :
    (Δ[N] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op σ ∈
      ({stdSimplex.obj₀Equiv.symm (Fin.last N)} : Set ((Δ[N] : SSet.{0}) _⦋0⦌)) := by
  obtain ⟨k, hk⟩ := h
  rw [stdSimplex_finalVertex, Set.mem_singleton_iff]
  congr 1
  exact le_antisymm (Fin.le_last _)
    (hk ▸ stdSimplex.monotone_apply σ (Fin.le_last k))

/-- Markings of the same simplicial set with the same marked edges give the same inclusions. -/
private theorem markedAnodyne_comapHom_of_marked_eq {X : SSet.{0}}
    {M M' : Set ((Δ[1] : SSet.{0}) ⟶ X)} (h h') (hM : M = M') (S : X.Subcomplex)
    (hS : markedAnodyne ((MarkedSSet.mk X M' h').comapHom S.ι)) :
    markedAnodyne ((MarkedSSet.mk X M h).comapHom S.ι) := by
  subst hM
  exact hS

/-- Lemma 3.2.1.8 is the case `K = Δⁿ`, `K' = ∂Δⁿ`, `A = {n}` of Lemma 3.2.1.9. -/
example (n : ℕ) : markedAnodyne (finalVertexMarkedPrismInclusion.{0} n) := by
  have h := markedAnodyne_relativeFinalVertexMarkedPrismInclusion (boundary n)
    {stdSimplex.obj₀Equiv.symm (Fin.last n)} (fun m σ _ ↦ by
      by_cases hσ : σ ∈ (boundary n).obj (op ⦋m⦌)
      · exact Or.inl hσ
      refine Or.inr (stdSimplex_finalVertex_of_mem_range σ ?_)
      by_contra hl
      exact hσ ((mem_boundary_iff_notMem_range σ).2 ⟨_, hl⟩))
  refine markedAnodyne_comapHom_of_marked_eq _ _ ?_ _ h
  ext e
  constructor
  · rintro (rfl | hx)
    · exact Or.inl ⟨_, rfl, rfl⟩
    · exact Or.inr hx
  · rintro (⟨a, rfl, rfl⟩ | hx)
    · exact Or.inl rfl
    · exact Or.inr hx

/-- The horn `Λⁿ⁺¹ᵢ` with `i ≠ n + 1` and `A = {n + 1}` satisfy the hypothesis of Lemma 3.2.1.9,
although the horn is smaller than the boundary. -/
example (n : ℕ) (i : Fin (n + 2)) (hi : i ≠ Fin.last (n + 1)) :
    markedAnodyne (relativeFinalVertexMarkedPrismInclusion.{0} Λ[n + 1, i]
      {stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))}) :=
  markedAnodyne_relativeFinalVertexMarkedPrismInclusion _ _ fun m σ _ ↦ by
    by_cases hσ : σ ∈ Λ[n + 1, i].obj (op ⦋m⦌)
    · exact Or.inl hσ
    refine Or.inr (stdSimplex_finalVertex_of_mem_range σ ?_)
    by_contra hl
    exact hσ ((mem_horn_iff_notMem_range σ i).2 ⟨_, hi.symm, hl⟩)

end HigherToposTheory.Examples
