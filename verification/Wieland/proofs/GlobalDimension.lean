import WielandConclusion
import LevelZero
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposPoints

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.WielandProfiniteSite
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial Topology

namespace WielandDimensionTest

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

/-- A global homotopy-dimension bound makes global sections invert every
infinity-connective morphism. The pushforward here evaluates at the terminal
orbit, so its action is the specified level-zero component. -/
theorem isIso_zeroSections_of_globalBound
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌} (ht : IsFinal _ t)
    {n : WithBot ℕ} (hb : HasHomotopyDimensionLE _ t n)
    {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌} (f : Edge F G)
    (hf : IsNConnective ⊤ f) : IsIso (homMk (f.map (zeroSections p))) := by
  obtain ⟨L, hL, hlex⟩ := geometric_zeroSections p
  let Γ : GeometricMorphism.{0,1} (wielandInfinitySheaves p : SSet.{1}) spaces.{0} :=
    ⟨isInfinityTopos_sheavesOnSite (wielandInfinityTopology p), isInfinityTopos_spaces,
      zeroSections p, L, hL, hlex⟩
  have h : LowersConnectivityByLE (zeroSections p) n := (Γ.hasHomotopyDimensionLE_iff ht n).2 hb
  apply IsNConnective.isIso_homMk_spaces
  induction n using WithBot.recBotCoe with
  | bot => exact ((lowersConnectivityByLE_bot_iff _).1 h).2.2 f hf
  | coe n => exact ((lowersConnectivityByLE_coe_iff _ n).1 h).2 f hf

variable (K : CompactlyGeneratedWeakHausdorff.{0})
local notation "YK" => cgForgetToTop.obj K

/-- Under exactly the witness assumptions, even a global homotopy-dimension
bound fails. The contradiction comes from the actual constant-loop map on
global sections. -/
theorem not_hasHomotopyDimensionLE
    (ht : ∀ x : YK, ∀ j, ∀ γ : π_ (j + 1) YK x, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (hn : ¬ IsHomotopyTruncated 0 (TopCat.toSSet.obj YK))
    (hd : ConstantDeckDiagonals p YK)
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌} (hfinal : IsFinal _ t) (n : WithBot ℕ) :
    ¬ HasHomotopyDimensionLE _ t n := by
  intro hb
  let f := circleLoopConstantSheafEdge p K hd
  have hconn : IsNConnective ⊤ f := (WielandFiberTest.obstruction p K ht hn hd).1
  exact hn ((zeroSections_iso_iff p K f (circleLoopConstantSheafEdge_val p K hd)).1
    (isIso_zeroSections_of_globalBound p hfinal hb f hconn))

/-- The precise negation of the Book's global finite-dimension predicate. -/
theorem not_hasFiniteHomotopyDimension
    (ht : ∀ x : YK, ∀ j, ∀ γ : π_ (j + 1) YK x, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (hn : ¬ IsHomotopyTruncated 0 (TopCat.toSSet.obj YK))
    (hd : ConstantDeckDiagonals p YK)
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌} (hfinal : IsFinal _ t) :
    ¬ HasFiniteHomotopyDimension _ t :=
  fun ⟨n, h⟩ ↦ not_hasHomotopyDimensionLE p K ht hn hd hfinal n h

end
end WielandDimensionTest
