import WielandConclusion
import HigherToposTheory.Chapter1.SingularEvaluationComparison
import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete

open CategoryTheory Limits SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory HigherToposTheory.WielandProfiniteSite
open HigherToposTheory.PointedCompactOpen
open scoped Simplicial Topology

noncomputable section

namespace WielandReview

set_option backward.isDefEq.respectTransparency false

theorem discrete_iff (Y : TopCat.{0}) :
    IsHomotopyTruncated 0 (TopCat.toSSet.obj Y) ↔
      ∀ y : Y, ∀ j : ℕ, Subsingleton (π_ (j + 1) Y y) := by
  have H := singularEvaluationCounit_isWeakHomotopyEquivalence Y
  rw [IsHomotopyTruncated, ite_eq_right (by decide : ¬ (0 : ℤ) ≤ -2)]
  constructor
  · intro h y j
    obtain ⟨z, rfl⟩ := singularEvaluationCounit_surjective Y y
    exact (H.groupIso z j).toEquiv.subsingleton_congr.1 (h.2 j (by omega) z)
  · intro h
    refine ⟨fun hneg => False.elim ((by decide : ¬ (0 : ℤ) < 0) hneg), ?_⟩
    intro j _ z
    exact (H.groupIso z j).toEquiv.subsingleton_congr.2 (h _ j)

variable (p : ℕ) [Fact p.Prime] (K : CompactlyGeneratedWeakHausdorff.{0})
local notation "YK" => cgForgetToTop.obj K
local notation "B" => nerve (SingleObj (Multiplicative (ZMod p)))
local notation "b" => nerveVertex (SingleObj.star (Multiplicative (ZMod p)))

theorem pointed_iff [PathConnectedSpace YK] (x : YK) :
    IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex B b) x)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom ↔
    ConstantDeckDiagonals p YK := by
  refine ⟨WielandFiberTest.constant_descent p K x, fun hd => ?_⟩
  have : (TopCat.toSSet.obj YK).KanComplex := singularSet_kanComplex _
  have h1 := (constantDeckDiagonals_iff_cyclic p YK).1 hd 1 (by decide)
  rw [pow_one] at h1
  have hf := (constantDiagramMap_weak_iff_weaklyContractible_pointedMaps b
    (TopCat.toSSetObj₀Equiv.symm x)).1 h1
  rw [SSet.yonedaEquiv_symm_zero] at hf
  exact (pointedMappingFiber_weaklyContractible_iff B K b x).1 hf

theorem witness [PathConnectedSpace YK] (x : YK)
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex B b) x)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom)
    (ht : ∀ y : YK, ∀ j, ∀ γ : π_ (j + 1) YK y, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (j : ℕ) (a : π_ (j + 1) YK x) (ha : a ≠ 1) :
    let hd : ConstantDeckDiagonals p YK := (pointed_iff p K x).1 hS
    let e := circleLoopConstantSheafEdge p K hd
    IsIso (homMk (e.map (spaceStalk p))) ∧ IsNConnective ⊤ e ∧ ¬ IsIso (homMk e) ∧
      (∀ U, ¬ simplicialGeometricWeakEquivalences ((circleLoopConstantSingular p YK).app U)) ∧
      hypercompletion (wielandInfinitySheaves p : SSet.{1}) ≠ ⊤ ∧
      (∀ n, ¬ IsLocallyOfHomotopyDimensionLE.{0} (wielandInfinitySheaves p : SSet.{1}) n) := by
  intro hd e
  have hn : ¬ IsHomotopyTruncated 0 (TopCat.toSSet.obj YK) :=
    fun h => ha (((discrete_iff YK).1 h x j).elim a 1)
  have he := circleLoopConstantSheafEdge_val p K hd
  have hs := (isIso_spaceStalk_circleLoopConstant_iff p YK e he).2
    (WielandFiberTest.original_colimit_weak p K ht)
  have h := WielandFiberTest.obstruction p K ht hn hd
  have hh := WielandFiberTest.not_hypercomplete p K x hS ht hn
  exact ⟨hs, h.1, h.2, fun U hu => hn ((circleLoopConstantSingular_weak_iff p K U).1 hu),
    hh, fun _ hl => hh (hl.hypercompletion_eq_top (isInfinityTopos_sheavesOnSite (wielandInfinityTopology p)))⟩

end WielandReview
