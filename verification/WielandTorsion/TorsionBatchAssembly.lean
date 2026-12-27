import Integration
import EMLocalized
import FirstStage
import WhiteheadTower
import LocalizedAugmentation
import PowerCompatibility
import JointTorsionConsumer

/-!
# Unified Torsion Batch Assembly for HTT Warning 7.2.2.31

The replay uses Book PR #2445 at `1f55f727094b2c10a0e7e1d434c695c6996ac0a0`,
Shared PR #1177 at `7f93e240f06e3ad2e648cc2f813b50bb5a2bf00c`, and the
Mathlib revision pinned by that Book commit. It combines the following results.

1. **All-degree localized Eilenberg–MacLane acyclicity** (`EMLocalized` / `HigherEMFibers`):
   discharges `WhiteheadAssembly.LocalizedEMAcyclicity p` for every prime `p`.
2. **All-degree simplicial Whitehead tower induction** (`WhiteheadTower` / `WhiteheadAssembly`):
   combined with (1), yields unconditional all-degree simplicial `p`-primary torsion on any
   simply-connected `ℤ[1/p]`-acyclic Kan complex, and in particular on the literal singular
   nerve `TopCat.toSSet.obj (WielandPowerAttachment.space p)` and `cgSingular.obj (coefficient p)`.
3. **Literal localized augmentation including `H₀`** (`LocalizedAugmentation`):
   supplies `QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from (wielandSing p)) (intAwayModule p))`
   with explicit `H₀` isomorphism commuting with `homology₀ε`.
4. **Actual topological multiplicative/power comparison** (`PowerCompatibility`):
   supplies the `MulEquiv` `singularHomotopyGroupMulEquiv` in all degrees `n + 2 ≥ 2` for every
   CGWH space `Y`, transporting all-degree simplicial `p`-primary torsion on `cgSingular.obj (coefficient p)`
   to Mathlib's topological `π_ (j + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p)`.

## Resulting Status

- **Actual concrete `hx_ge2` input of `WielandCoefficientIntegration.obstruction`:**
  **FULLY PROVED UNCONDITIONALLY** (`TorsionBatchAssembly.wieland_hx_ge2` and `wieland_hx_ge2_two`),
  with zero extra assumptions and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Remaining premise of the coefficient obstruction theorem:**
  Only the Sullivan mapping-space weak homotopy equivalence premise `hS` remains open in
  `obstruction_of_sullivan` / `obstruction_two_of_sullivan`.
-/

open CategoryTheory Limits Opposite SSet Simplicial HomotopicalAlgebra
open SSet.HomotopyCategory (homMk)
open HigherToposTheory HigherToposTheory.SphereAttachment
open HigherToposTheory.WielandProfiniteSite HigherToposTheory.PointedCompactOpen
open HigherToposTheory.SimplicialEilenbergMacLane
open HigherToposTheory.PowerCompatibilityProbe
open LeanFormalizations.Quasicategories (IsFinal)
open EMFiberFeasibility HigherEMFibers WhiteheadHurewiczProbe WhiteheadAssembly
open WielandCoefficientIntegration JointTorsionConsumer
open scoped Simplicial Topology

namespace TorsionBatchAssembly

noncomputable section

/-! ## Section 1: Discharging `LocalizedEMAcyclicity` and All-Degree Simplicial Torsion -/

/-- **Unconditional discharge of `WhiteheadAssembly.LocalizedEMAcyclicity p` for every prime `p`:**
`HigherEMFibers.quasiIso_chainComplexMap_cocycles_pPrimary` proves `ℤ[1/p]`-acyclicity (including
`H₀`) of `K(A, m + 1)` for every elementwise `p`-primary abelian group `A : Type 0` and every
`m : ℕ`. Since `WhiteheadHurewiczProbe.coeffMod p` is definitionally `intAwayModule p`, the match
is exact. -/
theorem localizedEMAcyclicity_of_prime (p : ℕ) [Fact p.Prime] :
    WhiteheadAssembly.LocalizedEMAcyclicity p := by
  intro A _ hA m
  exact HigherEMFibers.quasiIso_chainComplexMap_cocycles_pPrimary (p := p) hA m _

/-- **Unconditional all-degree simplicial `p`-primary torsion theorem (no `hEM` hypothesis):**
for any prime `p` and any simply-connected, `ℤ[1/p]`-acyclic Kan complex `X : SSet.{0}` with
basepoint `x₀`, every element of `SimplicialHomotopyGroup X (m + 1) x₀` for every `m : ℕ`
(`π₁, π₂, π₃, …`) is killed by a power of `p`. -/
theorem allDegrees_simplicial_pPowerTorsion_unconditional
    {p : ℕ} [Fact p.Prime] {X : SSet.{0}} [X.KanComplex] (x₀ : X _⦋0⦌)
    [Subsingleton (π₀ X)] [Subsingleton (SimplicialHomotopyGroup X 1 x₀)]
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from X) (intAwayModule p))]
    (m : ℕ) :
    ∀ γ : SimplicialHomotopyGroup X (m + 1) x₀, ∃ k : ℕ, γ ^ (p ^ k) = 1 :=
  WhiteheadAssembly.allDegrees_simplicial_pPowerTorsion x₀ (localizedEMAcyclicity_of_prime p) m

/-- **Literal localized augmentation including `H₀` on `WielandPowerAttachment.space p`:**
explicitly packages the simplicial and topological `ℤ[1/p]`-augmentation quasi-isomorphisms
together with the literal `H₀` augmentation isomorphism commuting with `homology₀ε` and
vanishing in all positive degrees. -/
theorem wieland_localized_augmentation_with_H0 (p : ℕ) [Fact p.Prime] :
    let f : wielandSing p ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from (wielandSing p)
    let t : WielandPowerAttachment.space p ⟶ TopCat.of PUnit.{1} :=
      TopCat.const (X := WielandPowerAttachment.space p) (Y := TopCat.of PUnit.{1}) PUnit.unit
    QuasiIso (SSet.chainComplexMap f (intAwayModule p)) ∧
      QuasiIso (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (IntAway p))).obj
        (intAwayModule p)).map t) ∧
      IsIso (SSet.homologyMap f (intAwayModule p) 0) ∧
      (SSet.homologyMap f (intAwayModule p) 0 ≫ (Δ[0] : SSet.{0}).homology₀ε (intAwayModule p) =
        (wielandSing p).homology₀ε (intAwayModule p)) ∧
      (∀ n : ℕ, 1 ≤ n →
        IsIso (SSet.homologyMap f (intAwayModule p) n) ∧
        IsZero ((wielandSing p).homology (intAwayModule p) n)) := by
  intro f t
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h0 := LocalizedAugmentationProbe.isIso_homologyMap_zero_toSSet_wielandPowerAttachment_intAwayModule p f
  refine ⟨
    LocalizedAugmentationProbe.quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_intAwayModule p hp f,
    LocalizedAugmentationProbe.quasiIso_singularChainComplexMap_wielandPowerAttachment_intAwayModule p hp t,
    h0.1, h0.2,
    fun n hn => ?_⟩
  have hpos :=
    LocalizedAugmentationProbe.isIso_homologyMap_pos_toSSet_wielandPowerAttachment_intAwayModule p hp f n hn
  exact ⟨hpos.1, hpos.2.1⟩

/-- **Unconditional all-degree simplicial `p`-primary torsion on the literal singular nerve
`wielandSing p := TopCat.toSSet.obj (WielandPowerAttachment.space p)` (degrees `n + 2 ≥ 2`).** -/
theorem wieland_allDegrees_simplicial_pPowerTorsion (p : ℕ) [Fact p.Prime] (n : ℕ) :
    letI : (wielandSing p).KanComplex := singularSet_kanComplex _
    ∀ γ : SimplicialHomotopyGroup (wielandSing p) (n + 2) (wielandSingBasepoint p),
      ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  let : (wielandSing p).KanComplex := singularSet_kanComplex _
  have : QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (wielandSing p)) (coeffMod p)) :=
    JointTorsionConsumer.quasiIso_wielandSing_intAway p
  exact WhiteheadAssembly.allDegrees_simplicial_pPowerTorsion_ge_two
    (wielandSingBasepoint p)
    (JointTorsionConsumer.hasLiftingProperty_boundary_wieland p)
    (localizedEMAcyclicity_of_prime p) n

/-- **Unconditional all-degree simplicial `p`-primary torsion on `cgSingular.obj (coefficient p)`
(degrees `n + 2 ≥ 2`),** transported across `cgSingularIso`. -/
theorem wieland_cgSingular_allDegrees_simplicial_pPowerTorsion (p : ℕ) [Fact p.Prime] (n : ℕ) :
    letI : (cgSingular.obj (coefficient p)).KanComplex :=
      CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
    ∀ γ : SimplicialHomotopyGroup (cgSingular.obj (coefficient p)) (n + 2) (wielandCGBasepoint p),
      ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  let : (cgSingular.obj (coefficient p)).KanComplex :=
    CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
  let : (wielandSing p).KanComplex := singularSet_kanComplex _
  let e := JointTorsionConsumer.cgSingularPiMulEquivToSSet p (n + 1)
  intro γ
  obtain ⟨k, hk⟩ := wieland_allDegrees_simplicial_pPowerTorsion p n (e γ)
  refine ⟨k, ?_⟩
  apply e.injective
  rw [map_pow, map_one]
  exact hk

/-! ## Section 2: Actual Topological `MulEquiv` and Unconditional Proof of Actual Concrete `hx_ge2` -/

/-- **Actual topological group isomorphism (`MulEquiv`) on the literal Wieland coefficient
`coefficient p` at its literal basepoint `basepoint p`, for every degree `n + 2 ≥ 2`.**
Composes `PowerCompatibilityProbe.singularHomotopyGroupMulEquiv` with basepoint transport along
`JointTorsionConsumer.singularVertexEquiv_wielandCGBasepoint p`. -/
def wieland_singularHomotopyGroupMulEquiv (p n : ℕ) :
    letI : (cgSingular.obj (coefficient p)).KanComplex :=
      CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
    SimplicialHomotopyGroup (cgSingular.obj (coefficient p)) (n + 2) (wielandCGBasepoint p) ≃*
      π_ (n + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p) := by
  letI : (cgSingular.obj (coefficient p)).KanComplex :=
    CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
  exact (singularHomotopyGroupMulEquiv n (coefficient p) (wielandCGBasepoint p)).trans
    (piCastMulEquiv (n := n + 1) (JointTorsionConsumer.singularVertexEquiv_wielandCGBasepoint p))

/-- **ACTUAL CONCRETE `hx_ge2` INPUT OF `WielandCoefficientIntegration.obstruction` — PROVED
UNCONDITIONALLY:**
for every prime `p`, every degree `j + 2` (`j : ℕ`), and every element
`γ : π_ (j + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p)`, there exists `k : ℕ` with
`γ ^ (p ^ k) = 1`.

Zero open hypotheses (neither `hEM`, nor `hHigherSimplicial`, nor `hPowerTransport`, nor `hS`). -/
theorem wieland_hx_ge2 (p : ℕ) [Fact p.Prime] :
    ∀ j : ℕ, ∀ γ : π_ (j + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p),
      ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  let : (cgSingular.obj (coefficient p)).KanComplex :=
    CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
  intro j γ
  let e := wieland_singularHomotopyGroupMulEquiv p j
  obtain ⟨α, rfl⟩ := e.surjective γ
  obtain ⟨k, hk⟩ := wieland_cgSingular_allDegrees_simplicial_pPowerTorsion p j α
  exact ⟨k, by rw [← map_pow, hk, map_one]⟩

/-- Concrete `p = 2` unconditional proof of the literal `hx_ge2` input of
`WielandCoefficientIntegration.obstruction_two`. -/
theorem wieland_hx_ge2_two :
    ∀ j : ℕ, ∀ γ : π_ (j + 2) (cgForgetToTop.obj (coefficient 2)) (basepoint 2),
      ∃ k : ℕ, γ ^ (2 ^ k) = 1 :=
  wieland_hx_ge2 2

/-- **Unconditional all-degree (`π₁, π₂, π₃, …`) topological `p`-primary torsion** on the literal
Wieland coefficient `coefficient p` at `basepoint p`. -/
theorem wieland_allDegrees_top_pPowerTorsion (p : ℕ) [Fact p.Prime] :
    ∀ j : ℕ, ∀ γ : π_ (j + 1) (cgForgetToTop.obj (coefficient p)) (basepoint p),
      ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  intro j γ
  cases j with
  | zero =>
    exact ⟨0, by rw [WielandCoefficientIntegration.pi1_eq_one_coefficient p γ, one_pow]⟩
  | succ j =>
    exact wieland_hx_ge2 p j γ

/-- **Direct unconditional discharge of `WielandProfiniteSite.fundamentalGroup_genLoop_pPowerTorsion`**
on the literal `coefficient p` at `basepoint p` for EVERY loop level `j : ℕ`. -/
theorem wieland_fundamentalGroup_genLoop_pPowerTorsion (p : ℕ) [Fact p.Prime] (j : ℕ) :
    ∀ γ : FundamentalGroup (GenLoop (Fin j) (cgForgetToTop.obj (coefficient p)) (basepoint p))
      GenLoop.const, ∃ k : ℕ, γ ^ (p ^ k) = 1 :=
  WielandProfiniteSite.fundamentalGroup_genLoop_pPowerTorsion
    (wieland_allDegrees_top_pPowerTorsion p j)

/-! ## Section 3: Conditional Obstruction Theorem (ONLY Sullivan Premise `hS` Remaining) -/

local notation "B" p => nerve (SingleObj (Multiplicative (ZMod p)))
local notation "b" p => nerveVertex (SingleObj.star (Multiplicative (ZMod p)))

/-- **Warning 7.2.2.31 obstruction theorem with `hx_ge2` completely discharged (ONLY `hS` open):**
for every prime `p`, assuming ONLY the separate Sullivan mapping-space weak homotopy equivalence
`hS` at `(coefficient p, basepoint p)`, all conclusions of `WielandCoefficientIntegration.obstruction`
hold. Every homotopy-torsion, Whitehead-tower, Eilenberg–MacLane acyclicity, localized-augmentation,
multiplicative-comparison, finite-CW, and bottom-class prime-order premise is discharged
unconditionally. -/
theorem obstruction_of_sullivan (p : ℕ) [Fact p.Prime]
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (B p) (b p)) (basepoint p))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom) :
    let K := coefficient p
    let YK := cgForgetToTop.obj K
    let C := (wielandInfinitySheaves p : SSet.{1})
    let hd : ConstantDeckDiagonals p YK := (WielandReview.pointed_iff p K (basepoint p)).1 hS
    let e := circleLoopConstantSheafEdge p K hd
    IsIso (homMk (e.map (spaceStalk p))) ∧ IsNConnective ⊤ e ∧ ¬ IsIso (homMk e) ∧
      (∀ U, ¬ simplicialGeometricWeakEquivalences ((circleLoopConstantSingular p YK).app U)) ∧
      hypercompletion C ≠ ⊤ ∧ (∀ n, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧ ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      ∀ t : C _⦋0⦌, IsFinal C t → ∀ n : WithBot ℕ,
        ∃ (U : C _⦋0⦌) (f : Edge U t),
          IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f ∧ ¬ Nonempty (Edge t U) :=
  WielandCoefficientIntegration.obstruction p hS (wieland_hx_ge2 p)

/-- Concrete `p = 2` Warning 7.2.2.31 obstruction theorem with `hx_ge2` completely discharged
(conditioned ONLY on the separate Sullivan premise `hS`). -/
theorem obstruction_two_of_sullivan
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (B 2) (b 2)) (basepoint 2))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom) :
    let K := coefficient 2
    let YK := cgForgetToTop.obj K
    let C := (wielandInfinitySheaves 2 : SSet.{1})
    let hd : ConstantDeckDiagonals 2 YK := (WielandReview.pointed_iff 2 K (basepoint 2)).1 hS
    let e := circleLoopConstantSheafEdge 2 K hd
    IsIso (homMk (e.map (spaceStalk 2))) ∧ IsNConnective ⊤ e ∧ ¬ IsIso (homMk e) ∧
      (∀ U, ¬ simplicialGeometricWeakEquivalences ((circleLoopConstantSingular 2 YK).app U)) ∧
      hypercompletion C ≠ ⊤ ∧ (∀ n, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧ ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      ∀ t : C _⦋0⦌, IsFinal C t → ∀ n : WithBot ℕ,
        ∃ (U : C _⦋0⦌) (f : Edge U t),
          IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f ∧ ¬ Nonempty (Edge t U) :=
  WielandCoefficientIntegration.obstruction_two hS wieland_hx_ge2_two

/-- Cross-check confirming that `JointTorsionConsumer.obstruction_of_higher_simplicial_torsion_and_power_transport`
also has BOTH of its previously open torsion interfaces (`hHigherSimplicial` and `hPowerTransport`)
discharged directly by `wieland_allDegrees_simplicial_pPowerTorsion` and `pPowerTorsion_top_iff_simplicial`. -/
theorem jointConsumer_both_torsion_interfaces_discharged (p : ℕ) [Fact p.Prime] :
    (letI : (wielandSing p).KanComplex := singularSet_kanComplex _
     ∀ j : ℕ, ∀ γ : SimplicialHomotopyGroup (wielandSing p) (j + 3) (wielandSingBasepoint p),
       ∃ k : ℕ, γ ^ (p ^ k) = 1) ∧
    (letI : (cgSingular.obj (coefficient p)).KanComplex :=
       CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
     ∀ j : ℕ,
       (∀ γ : SimplicialHomotopyGroup (cgSingular.obj (coefficient p)) (j + 2)
           (wielandCGBasepoint p),
         ∃ k : ℕ, γ ^ (p ^ k) = 1) →
       (∀ γ : π_ (j + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p),
         ∃ k : ℕ, γ ^ (p ^ k) = 1)) := by
  let : (wielandSing p).KanComplex := singularSet_kanComplex _
  let : (cgSingular.obj (coefficient p)).KanComplex :=
    CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
  refine ⟨fun j => wieland_allDegrees_simplicial_pPowerTorsion p (j + 1), fun j hSimp γ => ?_⟩
  let e := wieland_singularHomotopyGroupMulEquiv p j
  obtain ⟨α, rfl⟩ := e.surjective γ
  obtain ⟨k, hk⟩ := hSimp α
  exact ⟨k, by rw [← map_pow, hk, map_one]⟩

/-! ## Section 4: Non-Vacuity & Discriminating Concrete Witnesses -/

/-- Non-vacuity witness: `coefficient p` has a literal nontrivial element `bottomClass p ≠ 1` of
exact prime order `p` in `π₂`, and `wieland_hx_ge2` applies to a genuinely nontrivial homotopy
group rather than a trivial one. -/
theorem wieland_nonvacuity_bottomClass (p : ℕ) [Fact p.Prime] :
    bottomClass p ≠ 1 ∧
      orderOf (bottomClass p) = p ∧
      (∃ k : ℕ, (bottomClass p) ^ (p ^ k) = 1) :=
  ⟨WielandCoefficientIntegration.bottomClass_ne_one p,
    WielandCoefficientIntegration.bottomClass_orderOf p,
    wieland_hx_ge2 p 0 (bottomClass p)⟩

/-- Discriminating composite-order witness (`k = 4`) confirming genuine multiplicative (`MulEquiv`)
compatibility rather than pointed-set equivalence alone. -/
theorem wieland_nonvacuity_composite_order_four :
    orderOf (SpherePower.classAt WielandPowerAttachment.pole
      (WielandPowerAttachment.bottom 4) rfl) = 4 :=
  PowerCompatibilityProbe.wielandBottomClass_four_orderOf

/-- Integral non-vacuity witness at `p = 2`: `WielandPowerAttachment.space 2` is NOT integrally
acyclic (only `ℤ[1/2]`-acyclic), and `K(ℤ, 2)` is NOT `ℤ[1/2]`-acyclic. -/
theorem wieland_nonvacuity_not_integrally_acyclic_p2 :
    (¬ QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (wielandSing 2)) (ModuleCat.of ℤ ℤ))) ∧
    (¬ QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (cocycles ℤ 2 : SSet.{0})) (coeffMod 2))) :=
  ⟨LocalizedAugmentationProbe.consumer_p2_localized_augmentation.2.2.2.2.2.2.1,
    WhiteheadAssembly.not_quasiIso_cocycles_int_two_away2⟩

end
end TorsionBatchAssembly
