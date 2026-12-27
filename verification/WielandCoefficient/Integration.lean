import WielandResult
import HigherToposTheory.Chapter7.WielandPowerAttachmentOrder
import HigherToposTheory.Chapter7.WielandAttachmentCW
import HigherToposTheory.Chapter7.WielandAttachmentCollar
import HigherToposTheory.Chapter7.WielandPowerAttachment
import LeanFormalizations.Topology.TwoSphereSimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# End-to-end interoperability check for HTT Warning 7.2.2.31

Combines the literal geometric coefficient `WielandPowerAttachment.space p`
(packaged as the small CGWH space `SphereAttachment.coefficient (SpherePower.powerMap pole p)`)
with the previously verified conditional obstruction `WielandResult.obstruction`.

All verified geometric, point-set, finite-CW, finite-simplicial-model, simple-connectivity,
`π₁`-triviality, and bottom-class prime-order facts are discharged unconditionally from the
existing checked modules. Only the two genuine open mathematical hypotheses remain exposed:
1. The pointed Sullivan mapping-space weak homotopy equivalence at `(coefficient p, basepoint p)`
   (Miller's theorem input).
2. Elementwise `p`-primary torsion in positive homotopy degrees `≥ 2` at `basepoint p`
   (Serre's mod-`𝒞` torsion input; degree `1` is already discharged from simple connectivity).
-/

open CategoryTheory SSet SSet.HomotopyCategory Metric Set Topology
open HigherToposTheory HigherToposTheory.SphereAttachment
open HigherToposTheory.WielandProfiniteSite HigherToposTheory.PointedCompactOpen
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial Topology

namespace WielandCoefficientIntegration

noncomputable section

/-- The `k`-fold sphere power map on `S²` based at `WielandPowerAttachment.pole`. -/
abbrev attachingMap (k : ℕ) : C(Sphere, Sphere) :=
  SpherePower.powerMap WielandPowerAttachment.pole k

/-- The literal small CGWH coefficient space for HTT Warning 7.2.2.31:
the three-ball attached to `S²` along `SpherePower.powerMap pole k`. -/
abbrev coefficient (k : ℕ) : CompactlyGeneratedWeakHausdorff.{0} :=
  SphereAttachment.coefficient (attachingMap k)

/-- Its underlying topological space is definitionally `WielandPowerAttachment.space k`. -/
theorem cgForgetToTop_coefficient (k : ℕ) :
    cgForgetToTop.obj (coefficient k) = WielandPowerAttachment.space k :=
  rfl

/-- The canonical basepoint on the bottom sphere of `coefficient k`. -/
abbrev basepoint (k : ℕ) : cgForgetToTop.obj (coefficient k) :=
  WielandPowerAttachment.bottom k WielandPowerAttachment.pole

/-- The literal bottom-sphere homotopy class in `π₂(coefficient k, basepoint k)`. -/
abbrev bottomClass (k : ℕ) : π_ 2 (cgForgetToTop.obj (coefficient k)) (basepoint k) :=
  SpherePower.classAt WielandPowerAttachment.pole (WielandPowerAttachment.bottom k) rfl

/-! ### Discharged topological, finite-CW, connectedness, and bottom-class evidence -/

instance compactSpace_coefficient (k : ℕ) : CompactSpace (cgForgetToTop.obj (coefficient k)) :=
  inferInstanceAs (CompactSpace (coefficient k).obj)

instance t2Space_coefficient (k : ℕ) : T2Space (cgForgetToTop.obj (coefficient k)) :=
  inferInstanceAs (T2Space (coefficient k).obj)

instance pathConnectedSpace_coefficient (k : ℕ) :
    PathConnectedSpace (cgForgetToTop.obj (coefficient k)) :=
  inferInstanceAs (PathConnectedSpace (coefficient k).obj)

theorem simplyConnectedSpace_coefficient (k : ℕ) :
    SimplyConnectedSpace (cgForgetToTop.obj (coefficient k)) := by
  let d := attachingMap k
  change SimplyConnectedSpace (SphereAttachment.space d)
  let : SimplyConnectedSpace Sphere := TwoSphere.simplyConnectedSpace_sphere
  let : ContractibleSpace Interior := (convex_ball (0 : Ambient) 1).contractibleSpace ⟨0, by simp⟩
  apply SimplyConnectedSpace.of_isOpen_union (isOpen_collar d) (isOpen_openCell_range d)
    (collar_union_openCell d) (collarEquiv d).simplyConnectedSpace _ (isPathConnected_overlap d)
  exact (isOpenEmbedding_openCell d).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

theorem subsingleton_pi1_coefficient (k : ℕ) :
    Subsingleton (π_ 1 (cgForgetToTop.obj (coefficient k)) (basepoint k)) := by
  have : SimplyConnectedSpace (cgForgetToTop.obj (coefficient k)) :=
    simplyConnectedSpace_coefficient k
  obtain ⟨h⟩ := ((simply_connected_iff_unique_homotopic
    (cgForgetToTop.obj (coefficient k))).mp inferInstance).2 (basepoint k) (basepoint k)
  have : Subsingleton (FundamentalGroup (cgForgetToTop.obj (coefficient k)) (basepoint k)) :=
    ⟨fun a b => by
      cases a
      cases b
      exact congrArg _ ((h.uniq _).trans (h.uniq _).symm)⟩
  exact (HomotopyGroup.pi1EquivFundamentalGroup
    (X := cgForgetToTop.obj (coefficient k)) (x := basepoint k)).injective.subsingleton

theorem pi1_eq_one_coefficient (k : ℕ)
    (γ : π_ 1 (cgForgetToTop.obj (coefficient k)) (basepoint k)) : γ = 1 :=
  (subsingleton_pi1_coefficient k).elim γ 1

theorem finiteCW_coefficient (k : ℕ) :
    ∃ c : CWComplex (univ : Set (cgForgetToTop.obj (coefficient k))),
      (letI := c; CWComplex.Finite (univ : Set (cgForgetToTop.obj (coefficient k)))) ∧
        (∀ n, Nonempty (c.cell n) ↔ n = 0 ∨ n = 2 ∨ n = 3) ∧
        ∀ n, Subsingleton (c.cell n) :=
  ⟨SphereAttachmentCW.structureOn (attachingMap k),
    SphereAttachmentCW.finite_structureOn (attachingMap k),
    SphereAttachmentCW.cell_nonempty_iff (attachingMap k),
    SphereAttachmentCW.subsingleton_cells (attachingMap k)⟩

theorem exists_finite_singular_model_coefficient (k : ℕ) :
    ∃ M : SSet.{0}, M.Finite ∧
      ∃ f : M ⟶ TopCat.toSSet.obj (cgForgetToTop.obj (coefficient k)),
        simplicialGeometricWeakEquivalences f :=
  SphereAttachmentCW.exists_finite_singular_model (attachingMap k)

theorem bottomClass_pow (k : ℕ) : bottomClass k ^ k = 1 :=
  WielandPowerAttachment.bottomClass_pow k

theorem bottomClass_ne_one (p : ℕ) [Fact p.Prime] : bottomClass p ≠ 1 :=
  HigherToposTheory.WielandPowerAttachment.bottomClass_ne_one p (Fact.out : p.Prime).two_le

theorem bottomClass_orderOf (p : ℕ) [Fact p.Prime] : orderOf (bottomClass p) = p :=
  HigherToposTheory.WielandPowerAttachment.bottomClass_orderOf_of_prime p Fact.out

/-- Summary of all verified unconditional evidence for the literal geometric coefficient
`coefficient p` at prime `p`. -/
theorem verifiedCoefficientEvidence (p : ℕ) [Fact p.Prime] :
    CompactSpace (cgForgetToTop.obj (coefficient p)) ∧
      T2Space (cgForgetToTop.obj (coefficient p)) ∧
      SimplyConnectedSpace (cgForgetToTop.obj (coefficient p)) ∧
      Subsingleton (π_ 1 (cgForgetToTop.obj (coefficient p)) (basepoint p)) ∧
      (∃ c : CWComplex (univ : Set (cgForgetToTop.obj (coefficient p))),
        (letI := c; CWComplex.Finite (univ : Set (cgForgetToTop.obj (coefficient p)))) ∧
          (∀ n, Nonempty (c.cell n) ↔ n = 0 ∨ n = 2 ∨ n = 3) ∧
          ∀ n, Subsingleton (c.cell n)) ∧
      (∃ M : SSet.{0}, M.Finite ∧
        ∃ f : M ⟶ TopCat.toSSet.obj (cgForgetToTop.obj (coefficient p)),
          simplicialGeometricWeakEquivalences f) ∧
      bottomClass p ≠ 1 ∧
      orderOf (bottomClass p) = p :=
  ⟨compactSpace_coefficient p, t2Space_coefficient p, simplyConnectedSpace_coefficient p,
    subsingleton_pi1_coefficient p, finiteCW_coefficient p,
    exists_finite_singular_model_coefficient p, bottomClass_ne_one p, bottomClass_orderOf p⟩

/-! ### Checked specialization of `WielandResult.obstruction` -/

local notation "B" p => nerve (SingleObj (Multiplicative (ZMod p)))
local notation "b" p => nerveVertex (SingleObj.star (Multiplicative (ZMod p)))

/-- Specialization of the verified `WielandResult.obstruction` at the literal small CGWH
power-attachment coefficient `coefficient p`, basepoint `basepoint p`, degree `j = 1`,
and verified nontrivial bottom class `bottomClass p : π₂(coefficient p, basepoint p)`.

Discharged automatically:
- `PathConnectedSpace` (and `SimplyConnectedSpace`, `CompactSpace`, `T2Space`, finite 3-cell CW),
- degree `1` (`j = 0`) torsion via `SimplyConnectedSpace` (`π₁ = 1`),
- nontrivial positive class `bottomClass p ≠ 1` in `π₂` (of exact order `p`).

Remaining open mathematical hypotheses:
- `hS`: pointed Sullivan mapping-space weak homotopy equivalence for `B(ℤ/pℤ) →* coefficient p`,
- `hx_ge2`: elementwise `p`-primary torsion in positive homotopy groups `π_{j+2}` (`j ≥ 0`)
  at `basepoint p`. -/
theorem obstruction (p : ℕ) [Fact p.Prime]
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (B p) (b p)) (basepoint p))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom)
    (hx_ge2 : ∀ j : ℕ, ∀ γ : π_ (j + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p),
      ∃ k : ℕ, γ ^ (p ^ k) = 1) :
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
          IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f ∧ ¬ Nonempty (Edge t U) := by
  have hx : ∀ j : ℕ, ∀ γ : π_ (j + 1) (cgForgetToTop.obj (coefficient p)) (basepoint p),
      ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
    intro j γ
    cases j with
    | zero =>
      exact ⟨0, by rw [pi1_eq_one_coefficient p γ, one_pow]⟩
    | succ j =>
      exact hx_ge2 j γ
  exact WielandResult.obstruction p (coefficient p) (basepoint p) hS hx 1 (bottomClass p)
    (bottomClass_ne_one p)

/-- Concrete `p = 2` instantiation of the specialized obstruction, confirming all
typeclass instances (`Fact (Nat.Prime 2)`, `PathConnectedSpace`, etc.) resolve cleanly. -/
theorem obstruction_two
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (B 2) (b 2)) (basepoint 2))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom)
    (hx_ge2 : ∀ j : ℕ, ∀ γ : π_ (j + 2) (cgForgetToTop.obj (coefficient 2)) (basepoint 2),
      ∃ k : ℕ, γ ^ (2 ^ k) = 1) :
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
  obstruction 2 hS hx_ge2

end
end WielandCoefficientIntegration
