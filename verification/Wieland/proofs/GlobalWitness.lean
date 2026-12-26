import GlobalDimension

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.WielandProfiniteSite HigherToposTheory.PointedCompactOpen
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial Topology

namespace WielandDimensionTest

variable (p : ℕ) [Fact p.Prime] (K : CompactlyGeneratedWeakHausdorff.{0})
local notation "YK" => cgForgetToTop.obj K
local notation "B" => nerve (SingleObj (Multiplicative (ZMod p)))
local notation "b" => nerveVertex (SingleObj.star (Multiplicative (ZMod p)))

/-- Reuse the pointed Sullivan input from the non-hypercompleteness proof.
The final sheaf vertex is supplied by the mounted topos provider. -/
theorem globalDimensionWitness [PathConnectedSpace YK] (x : YK)
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (realizedVertex B b) x)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom)
    (ht : ∀ y : YK, ∀ j, ∀ γ : π_ (j + 1) YK y, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (hn : ¬ IsHomotopyTruncated 0 (TopCat.toSSet.obj YK)) :
    ∃ t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌, IsFinal _ t ∧
      ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE _ t n := by
  obtain ⟨t, hfinal⟩ := (isInfinityTopos_sheavesOnSite (wielandInfinityTopology p)).connectivityAmbient.exists_isFinal
  exact ⟨t, hfinal, not_hasHomotopyDimensionLE p K ht hn (WielandFiberTest.constant_descent p K x hS) hfinal⟩

end WielandDimensionTest
