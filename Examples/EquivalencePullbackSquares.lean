import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter5.FactorizationLocalization
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-! Squares whose parallel edges are equivalences.

* The square that is constant along the first factor at an edge `e` has identities as its two
  edges along the first factor, so it is a pullback and a pushout for every edge `e`.
* The square that is constant along the second factor at an equivalence `e` has `e` itself as
  both edges along the first factor, so it is a pullback and a pushout.
* Every edge of a Kan complex is an equivalence, so every square in a Kan complex is a pullback
  square and a pushout square. -/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace EquivalencePullbackSquaresExamples

/-- Restricting the projection `Δ¹ ⊗ Δ¹ ⟶ Δ¹` onto the second factor along an edge of the first
factor gives a constant edge. -/
private theorem ι_snd_comp_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ C) (j : Fin 2) :
    IsEquivalenceEdge (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  rw [lift_snd_assoc, SSet.const_comp]
  exact isEquivalenceEdge_const _

/-- The square that is constant along the first factor at an edge `e`, sending `(i, j)` to
`e(j)`, is a pullback square and a pushout square. Its edges along the first factor are
identities. -/
example {C : SSet.{u}} [C.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPullbackSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) ∧
      IsPushoutSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) :=
  ⟨isPullbackSquare_of_isEquivalenceEdge_ι _ (ι_snd_comp_isEquivalenceEdge e 0)
      (ι_snd_comp_isEquivalenceEdge e 1),
    isPushoutSquare_of_isEquivalenceEdge_ι _ (ι_snd_comp_isEquivalenceEdge e 0)
      (ι_snd_comp_isEquivalenceEdge e 1)⟩

/-- The square that is constant along the second factor at an equivalence `e`, sending `(i, j)`
to `e(i)`, is a pullback square and a pushout square. Both of its edges along the first factor
are `e`. -/
example {C : SSet.{u}} [C.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ C)
    (he : IsEquivalenceEdge e) :
    IsPullbackSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) ∧
      IsPushoutSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  have h₀ : IsEquivalenceEdge (SSet.ι₀ ≫ fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
    rwa [ι₀_fst_assoc]
  have h₁ : IsEquivalenceEdge (SSet.ι₁ ≫ fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
    rwa [ι₁_fst_assoc]
  exact ⟨isPullbackSquare_of_isEquivalenceEdge_ι _ h₀ h₁,
    isPushoutSquare_of_isEquivalenceEdge_ι _ h₀ h₁⟩

/-- Every edge of a Kan complex is an equivalence. -/
private theorem isEquivalenceEdge_of_kanComplex {K : SSet.{u}} [K.KanComplex]
    (e : (Δ[1] : SSet.{u}) ⟶ K) : IsEquivalenceEdge e :=
  (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (Edge.mk' (yonedaEquiv e))).1
    (SSet.range_le_equivalenceCore_of_kanComplex (𝟙 K)
      (op ⦋1⦌) ⟨yonedaEquiv e, rfl⟩)

/-- Every square in a Kan complex is a pullback square and a pushout square. -/
example {K : SSet.{u}} [K.KanComplex] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) :
    IsPullbackSquare σ ∧ IsPushoutSquare σ :=
  ⟨isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint σ
      (isEquivalenceEdge_of_kanComplex _) (isEquivalenceEdge_of_kanComplex _),
    isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint σ
      (isEquivalenceEdge_of_kanComplex _) (isEquivalenceEdge_of_kanComplex _)⟩

end EquivalencePullbackSquaresExamples
