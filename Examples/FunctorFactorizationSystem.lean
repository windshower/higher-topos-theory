module

import all HigherToposTheory.Chapter5.FunctorFactorizationSystem
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter1.StandardSimplexEdges

open CategoryTheory MonoidalClosed CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

universe u v

namespace HigherToposTheory.Examples

noncomputable section

set_option quotPrecheck false
local notation "I" => (Δ[1] : SSet.{0})

private abbrev eqEdges : Set (I ⟶ I) := Set.ofPred IsEquivalenceEdge

private def varyingEdge : I ⟶ (ihom I).obj I :=
  curry intervalMin

private theorem varyingEdge_eval_zero :
    varyingEdge ≫ PointwiseIsomorphisms.evaluation I I (stdSimplex.obj₀Equiv.symm 0) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← restrict_uncurry, varyingEdge, uncurry_curry]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem varyingEdge_eval_one :
    varyingEdge ≫ PointwiseIsomorphisms.evaluation I I (stdSimplex.obj₀Equiv.symm 1) = 𝟙 I := by
  rw [← restrict_uncurry, varyingEdge, uncurry_curry]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem not_equivalence_id_interval : ¬ IsEquivalenceEdge (𝟙 I) := by
  intro h
  let f := Edge.mk' (SSet.yonedaEquiv (𝟙 I))
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 h
  exact stdSimplex_one_false_of_edge i.inv rfl rfl

/-- On the interval, the edge from the constant zero diagram to the identity diagram
evaluates to an equivalence at zero and to the noninvertible interval edge at one.
Its actual long edge factors through the pointwise system. -/
example :
    IsEquivalenceEdge
        (varyingEdge ≫ PointwiseIsomorphisms.evaluation I I (stdSimplex.obj₀Equiv.symm 0)) ∧
      varyingEdge ∉ pointwiseEdgeClass I eqEdges ∧
      ∃ σ : (Δ[2] : SSet.{0}) ⟶ (ihom I).obj I,
        stdSimplex.δ (1 : Fin 3) ≫ σ = varyingEdge ∧
        stdSimplex.δ (2 : Fin 3) ≫ σ ∈ pointwiseEdgeClass I eqEdges ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ ∈ pointwiseEdgeClass I Set.univ := by
  refine ⟨varyingEdge_eval_zero.symm ▸ isEquivalenceEdge_const _, ?_, ?_⟩
  · intro h
    exact not_equivalence_id_interval (varyingEdge_eval_one ▸ h (stdSimplex.obj₀Equiv.symm 1))
  · exact ((trivialFactorizationSystem I).pointwise I).exists_factorization varyingEdge

/-- An edge in the split-universe functor quasicategory is the actual long edge
of a triangle whose two short edges evaluate in the original classes. -/
example {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR) (K : SSet.{v})
    (f : (Δ[1] : SSet.{max u v}) ⟶
      (ihom ((SSet.uliftFunctor.{u, v}).obj K)).obj ((SSet.uliftFunctor.{v, u}).obj C)) :
    ∃ σ : (Δ[2] : SSet.{max u v}) ⟶ _,
      stdSimplex.δ (1 : Fin 3) ≫ σ = f ∧
      (∀ a : K _⦋0⦌, (uliftStdMapEquiv.{u, v} ⦋1⦌ C).symm
        ((stdSimplex.δ (2 : Fin 3) ≫ σ) ≫
          PointwiseIsomorphisms.evaluation ((SSet.uliftFunctor.{u, v}).obj K)
            ((SSet.uliftFunctor.{v, u}).obj C) (ULift.up a)) ∈ SL) ∧
      (∀ a : K _⦋0⦌, (uliftStdMapEquiv.{u, v} ⦋1⦌ C).symm
        ((stdSimplex.δ (0 : Fin 3) ≫ σ) ≫
          PointwiseIsomorphisms.evaluation ((SSet.uliftFunctor.{u, v}).obj K)
            ((SSet.uliftFunctor.{v, u}).obj C) (ULift.up a)) ∈ SR) :=
  (F.pointwise_in_ambient K).exists_factorization f

end

end HigherToposTheory.Examples
