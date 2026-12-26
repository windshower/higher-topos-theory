import WielandEvaluation
import HigherToposTheory.Chapter6.HypercompleteMorphisms
import HigherToposTheory.Chapter7.WielandConstantSpaceSheaf
import HigherToposTheory.Chapter7.WielandCyclicInduction
import HigherToposTheory.Chapter7.PointedDeckDiagonal

open CategoryTheory Limits SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory HigherToposTheory.WielandProfiniteSite HigherToposTheory.PointedCompactOpen
open scoped Simplicial Topology

noncomputable section

namespace WielandFiberTest

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime] (K : CompactlyGeneratedWeakHausdorff.{0})
local notation "YK" => cgForgetToTop.obj K
local notation "B" => nerve (SingleObj (Multiplicative (ZMod p)))
local notation "b" => nerveVertex (SingleObj.star (Multiplicative (ZMod p)))

/-- The only mapping-space input is the pointed Sullivan test at one point
for the cyclic group of order p. -/
theorem constant_descent [PathConnectedSpace YK] (x : YK)
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (realizedVertex B b) x)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom) :
    ConstantDeckDiagonals p YK := by
  have : (TopCat.toSSet.obj YK).KanComplex := singularSet_kanComplex _
  have hf := (pointedMappingFiber_weaklyContractible_iff B K b x).2 hS
  have h1 := (constantDiagramMap_weak_iff_weaklyContractible_pointedMaps b
    (TopCat.toSSetObj₀Equiv.symm x)).2 (by
      rw [SSet.yonedaEquiv_symm_zero]
      exact hf)
  rw [constantDeckDiagonals_iff_cyclic]
  exact fun d _ ↦
    simplicialGeometricWeakEquivalences_constantDiagramMap_cyclicPrimePower p _ h1 d

/-- The projection stalk inverts the given edge. The sheaf category
nevertheless retains the non-equivalence at level zero. -/
theorem obstruction
    (ht : ∀ x : YK, ∀ j, ∀ γ : π_ (j + 1) YK x, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (hn : ¬ IsHomotopyTruncated 0 (TopCat.toSSet.obj YK))
    (hd : ConstantDeckDiagonals p YK) :
    IsNConnective ⊤ (circleLoopConstantSheafEdge p K hd) ∧
      ¬ IsIso (homMk (circleLoopConstantSheafEdge p K hd)) := by
  have he := circleLoopConstantSheafEdge_val p K hd
  exact ⟨isInfinityConnective_circleLoopConstant_of_colim p YK _ he
    (original_colimit_weak p K ht), fun h ↦ hn ((isIso_circleLoopConstantSheafEdge_iff p K _ he).mp h)⟩

theorem not_hypercomplete [PathConnectedSpace YK] (x : YK)
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (realizedVertex B b) x)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom)
    (ht : ∀ x : YK, ∀ j, ∀ γ : π_ (j + 1) YK x, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (hn : ¬ IsHomotopyTruncated 0 (TopCat.toSSet.obj YK)) :
    hypercompletion (wielandInfinitySheaves p : SSet.{1}) ≠ ⊤ := by
  obtain ⟨hc, hne⟩ := obstruction p K ht hn (constant_descent p K x hS)
  exact fun h ↦ hne (isIso_homMk_of_isNConnective_top_of_isHypercompleteMorphism hc
    (isHypercompleteMorphism_of_hypercompletion_eq_top h _))

end WielandFiberTest
