module

public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences

/-!
# Detecting inner fibrations on simplex pullbacks

The criterion following HTT Proposition 2.3.1.5 (April 2017, printed p. 97)
tests quasicategories on the actual pullbacks along the simplices of the base.
In the converse, a horn lifting problem is transported to the pullback along
its given bottom simplex. The lift in that pullback projects to a lift of the
original problem.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A map of simplicial sets is an inner fibration exactly when its pullback
along every simplex of the base has quasicategorical total space. -/
theorem innerFibration_iff_forall_quasicategory_simplexPullback {X S : SSet.{u}} (p : X ⟶ S) :
    InnerFibration p ↔ ∀ (n : ℕ) (σ : Δ[n] ⟶ S), Quasicategory (pullback p σ) := by
  constructor
  · intro hp n σ
    let : InnerFibration (pullback.snd p σ) :=
      ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback p σ) hp.mem⟩
    exact quasicategory_of_innerFibration (pullback.snd p σ)
  · intro h
    constructor
    rintro _ _ _ ⟨i, h₀, hₙ⟩
    constructor
    intro top σ square
    have projectionFibration : InnerFibration (pullback.snd p σ) :=
      (innerFibration_iff_quasicategory_of_iso_nerve.{u, u} (stdSimplex.isoNerve _)
        (pullback.snd p σ)).2 (h _ σ)
    let := projectionFibration.mem _ (horn_ι_mem_innerHornInclusions h₀ hₙ)
    let top' := pullback.lift top (horn _ i).ι square.w
    have pulledBack : CommSq top' (horn _ i).ι (pullback.snd p σ) (𝟙 _) :=
      ⟨by simp [top']⟩
    refine CommSq.HasLift.mk' ⟨pulledBack.lift ≫ pullback.fst p σ, ?_, ?_⟩
    · rw [← Category.assoc, pulledBack.fac_left, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, ← Category.assoc, pulledBack.fac_right,
        Category.id_comp]

/-- Cartesian fibrations can be detected on all simplex pullbacks without
assuming a global inner fibration in advance. The all-dimensional tests
supply inner fibrancy, and Corollary 2.4.2.10 then applies in dimensions at
most two. -/
theorem isCartesianFibration_iff_forall_cartesian_simplexPullback {X S : SSet.{u}}
    (p : X ⟶ S) :
    IsCartesianFibration p ↔
      ∀ (n : ℕ) (σ : Δ[n] ⟶ S), IsCartesianFibration (pullback.snd p σ) := by
  constructor
  · intro hp n σ
    exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p σ) hp
  · intro h
    let : InnerFibration p :=
      (innerFibration_iff_forall_quasicategory_simplexPullback p).2 fun n σ ↦ by
        let : InnerFibration (pullback.snd p σ) := (h n σ).innerFibration
        exact quasicategory_of_innerFibration (pullback.snd p σ)
    exact (isCartesianFibration_iff_forall_stdSimplex p).2 fun n _ σ ↦ h n σ

end HigherToposTheory
