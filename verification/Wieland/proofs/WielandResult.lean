import PointedWitness
import GlobalWitness
import BasepointTorsion

/-!
# The conditional obstruction in HTT Warning 7.2.2.31

For a path-connected coefficient space, it suffices to supply the pointed
Sullivan input for the group of order p, elementwise p-primary torsion,
and a nontrivial positive homotopy class, all at one chosen point.
The same sheaf morphism then
exhibits failure of hypercompleteness and rules out both local and global
finite homotopy dimension. Existence of such coefficients remains separate.
-/

open CategoryTheory SSet SSet.HomotopyCategory
open HigherToposTheory HigherToposTheory.WielandProfiniteSite HigherToposTheory.PointedCompactOpen
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial Topology

namespace WielandResult

variable (p : ℕ) [Fact p.Prime] (K : CompactlyGeneratedWeakHausdorff.{0})
local notation "YK" => cgForgetToTop.obj K
local notation "B" => nerve (SingleObj (Multiplicative (ZMod p)))
local notation "b" => nerveVertex (SingleObj.star (Multiplicative (ZMod p)))

theorem obstruction [PathConnectedSpace YK] (x : YK)
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex B b) x)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom)
    (hx : ∀ j, ∀ γ : π_ (j + 1) YK x, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (j : ℕ) (a : π_ (j + 1) YK x) (ha : a ≠ 1) :
    let C := (wielandInfinitySheaves p : SSet.{1})
    let hd : ConstantDeckDiagonals p YK := (WielandReview.pointed_iff p K x).1 hS
    let e := circleLoopConstantSheafEdge p K hd
    IsIso (homMk (e.map (spaceStalk p))) ∧ IsNConnective ⊤ e ∧ ¬ IsIso (homMk e) ∧
      (∀ U, ¬ simplicialGeometricWeakEquivalences ((circleLoopConstantSingular p YK).app U)) ∧
      hypercompletion C ≠ ⊤ ∧ (∀ n, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧ ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      ∀ t : C _⦋0⦌, IsFinal C t → ∀ n : WithBot ℕ,
        ∃ (U : C _⦋0⦌) (f : Edge U t),
          IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f ∧ ¬ Nonempty (Edge t U) := by
  have ht := (pPowerTorsion_all_basepoints_iff p x).2 hx
  have hn : ¬ IsHomotopyTruncated 0 (TopCat.toSSet.obj YK) :=
    fun h ↦ ha (((WielandReview.discrete_iff YK).1 h x j).elim a 1)
  obtain ⟨hs, hc, he, hu, hh, hl⟩ := WielandReview.witness p K x hS ht j a ha
  refine ⟨hs, hc, he, hu, hh, hl, WielandDimensionTest.globalDimensionWitness p K x hS ht hn, ?_⟩
  intro t hfinal n
  have h := WielandDimensionTest.not_hasHomotopyDimensionLE p K ht hn
    (WielandFiberTest.constant_descent p K x hS) hfinal n
  unfold HasHomotopyDimensionLE at h
  obtain ⟨U, hU⟩ := not_forall.mp h
  obtain ⟨f, hf⟩ := not_forall.mp hU
  exact ⟨U, f, not_imp.mp hf⟩

end WielandResult
