module

import HigherToposTheory.Chapter2.InnerFibrationSimplexPullbacks
import HigherToposTheory.Chapter2.InitialFinalObjects

/-! A lifting problem over the whole nondegenerate 2-simplex, and an inner
horn inclusion whose strict vertex fibers are points. -/

open CategoryTheory HigherToposTheory Limits SSet
open scoped Simplicial

universe u

private abbrev projection : (Δ[3] : SSet.{u}) ⟶ Δ[2] :=
  stdSimplex.σ (0 : Fin 3)

private abbrev faceSection : (Δ[2] : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.δ (0 : Fin 4)

private theorem faceSection_comp_projection :
    (faceSection : (Δ[2] : SSet.{u}) ⟶ _) ≫ projection = 𝟙 _ := by decide

/-- Recover an inner-horn lift over the identity 2-simplex from the family of
simplex tests for the degeneracy projection. The corresponding simplex in
the pullback has the lifted simplex as first leg and the entire base simplex
as second leg. -/
example :
    ∃ (lifted : (Δ[2] : SSet.{u}) ⟶ Δ[3])
      (inPullback : (Δ[2] : SSet.{u}) ⟶ pullback projection (𝟙 (Δ[2] : SSet.{u}))),
      Λ[2, 1].ι ≫ lifted = Λ[2, 1].ι ≫ faceSection ∧
        lifted ≫ projection = 𝟙 _ ∧
        inPullback ≫ pullback.fst _ _ = lifted ∧
        inPullback ≫ pullback.snd _ _ = 𝟙 _ := by
  have tests := (innerFibration_iff_forall_quasicategory_simplexPullback projection).1
    ((innerFibration_iff_quasicategory_of_iso_nerve.{u, u} (stdSimplex.isoNerve 2) projection).2
      inferInstance)
  have hp := (innerFibration_iff_forall_quasicategory_simplexPullback projection).2 tests
  have := hp.mem _ (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  have sq : CommSq (Λ[2, 1].ι ≫ faceSection) Λ[2, 1].ι projection (𝟙 _) :=
    ⟨by rw [Category.assoc, faceSection_comp_projection]⟩
  refine ⟨sq.lift, pullback.lift sq.lift (𝟙 _) (by simp),
    sq.fac_left, sq.fac_right, pullback.lift_fst .., pullback.lift_snd ..⟩

private abbrev baseVertex (i : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private abbrev hornInclusion : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := Λ[2, 1].ι

/-- Every strict vertex fiber of the horn inclusion is a point, but its
pullback over the nondegenerate 2-simplex fails the quasicategory test. -/
example :
    (∀ i : Fin 3,
      IsIso (pullback.snd hornInclusion.{u} (baseVertex.{u} i))) ∧
      ¬ Quasicategory (pullback hornInclusion (𝟙 (Δ[2] : SSet.{u}))) := by
  constructor
  · intro i
    let vertexInHorn : (Δ[0] : SSet.{u}) ⟶ Λ[2, 1] :=
      SSet.const (innerHornTwoOneVertex i)
    have vertexOver : vertexInHorn ≫ hornInclusion.{u} = baseVertex.{u} i := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
      rfl
    have : IsSplitEpi (pullback.snd hornInclusion.{u} (baseVertex.{u} i)) :=
      IsSplitEpi.mk' ⟨pullback.lift vertexInHorn (𝟙 _) (by rw [Category.id_comp, vertexOver]), by simp⟩
    exact isIso_of_mono_of_isSplitEpi _
  · intro h
    let : Quasicategory (pullback hornInclusion (𝟙 (Δ[2] : SSet.{u}))) := h
    let f := pullback.fst hornInclusion (𝟙 (Δ[2] : SSet.{u}))
    let : InnerFibration (inv f) := ⟨innerFibrations.of_isIso (inv f)⟩
    exact not_quasicategory_horn_two_one (quasicategory_of_innerFibration (inv f))
