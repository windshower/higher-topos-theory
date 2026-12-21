module

import HigherToposTheory.Chapter5.MixedSliceCartesian
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter1.StandardSimplexEdges

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open HigherToposTheory.MixedSliceCartesian
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev p : I ⊗ I ⟶ I := snd _ _
private abbrev q : I ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _
private abbrev good : I ⟶ I ⊗ I := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 I)
private abbrev bad : I ⟶ I ⊗ I := lift (𝟙 I) (𝟙 I)

private theorem productPullback : IsPullback (fst I I) p q q :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct I I) stdSimplex.isTerminalObj₀

private theorem not_cartesian_identity : ¬ IsCartesianEdge q (𝟙 I) := by
  intro h
  let f := Edge.mk' (SSet.yonedaEquiv (𝟙 I))
  have hf : SSet.yonedaEquiv.symm f.edge = 𝟙 I := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at h
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 h
  exact stdSimplex_one_false_of_edge inv.inv rfl rfl

-- For the product of two walking arrows, a constant first-coordinate edge
-- is final in its mixed slice, while the diagonal edge fails finality in its
-- own mixed slice. Both cover the same nondegenerate base edge.
example : IsFinal (sourceSlice p (edgeTarget good)) (edgeVertex p good (lift_snd _ _)) ∧
    ¬ IsFinal (sourceSlice p (edgeTarget bad)) (edgeVertex p bad (lift_snd _ _)) := by
  have hq := MarkedSSet.isCartesianFibration_toPoint I
  constructor
  · apply (isCartesianEdge_iff_isFinal_edgeVertex p good (lift_snd _ _)).1
    apply isCartesianEdge_of_isPullback productPullback
    rw [good, lift_fst]
    exact hq.isCartesianEdge_const _
  · intro hbad
    have hc := (isCartesianEdge_iff_isFinal_edgeVertex p bad (lift_snd _ _)).2 hbad
    have h := (hq.isCartesianEdge_iff_of_isPullback productPullback bad).1 hc
    rw [bad, lift_fst] at h
    exact not_cartesian_identity h
