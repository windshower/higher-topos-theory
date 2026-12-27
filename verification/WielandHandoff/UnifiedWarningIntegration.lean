import WielandCohomologicalDimension
import SullivanSuspensionBridge

/-!
# End-to-End Integration of HTT Warning 7.2.2.31 on `wielandInfinitySheaves p`

Wires together on the **exact same named original receiver**
`C := (wielandInfinitySheaves p : SSet.{1})` and the **exact same final object** `t : C _⦋0⦌`:

1. **Upstream Book `main@216d3e0c7`** (`WielandOriginalSpaceSheafEquivalence`,
   `WielandFiniteSiteSheaves`):
   1-localicity `IsLocalic.{0, 1} 1 C`, categorical equivalence
   `finiteSheafOrbitRestriction p : finiteInfinitySheaves p ⟶ C`, and ordinary 0-truncation
   equivalences `h τ_{≤ 0} C ≌ Sheaf (wielandTopology p) (Type 0) ≌ ContinuousZpSet.{0} p`.
2. **Open Book PR `#2433@b2468841` specialization** (`WielandCohomologicalDimension`):
   exact cohomological dimension 2 (`HasCohomologicalDimensionLE C t 2` and
   `¬ HasCohomologicalDimensionLE C t 1`) and all-degree natural continuous-cohomology comparison.
3. **Published fork `f5f3c8b7` coefficient obstruction** (`TorsionBatchAssembly`,
   `SullivanSuspensionBridge`, `WielandCoefficientIntegration`):
   concrete small CGWH finite 3-cell CW coefficient `coefficient p = S² ∪_{d_p} D³` with
   simple connectivity, `orderOf (bottomClass p) = p`, unconditional all-degree elementwise
   `p`-primary homotopy torsion `wieland_allDegrees_top_pPowerTorsion p`, and the single-premise
   conditional obstruction (`obstruction_of_sullivan`, `obstruction_of_iteratedReducedSusp_nullity`).

Already-established unconditional statements (`warning_7_2_2_31_unconditional`) are kept strictly
separate from the single-premise conditional full Warning 7.2.2.31 statements
(`warning_7_2_2_31_of_sullivan`, `warning_7_2_2_31_of_iteratedReducedSusp_nullity`, and their
concrete `p = 2` instantiations).
-/

open CategoryTheory SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory HigherToposTheory.SphereAttachment
open HigherToposTheory.WielandProfiniteSite HigherToposTheory.PointedCompactOpen
open WielandCoefficientIntegration TorsionBatchAssembly
open SullivanSuspensionBridge WielandCohomologicalDimension
open scoped Simplicial Topology

namespace UnifiedWarningIntegration

noncomputable section

local notation "B" p => nerve (SingleObj (Multiplicative (ZMod p)))
local notation "b" p => nerveVertex (SingleObj.star (Multiplicative (ZMod p)))

/-! ## Section 1: Already-Established Unconditional Results (ZERO Open Premises) -/

/-- **Unconditional HTT Warning 7.2.2.31 Package (zero open mathematical premises):**
Combines all already-established results on the literal original receiver
`C := (wielandInfinitySheaves p : SSet.{1})` and the literal small CGWH coefficient
`K := coefficient p` (`WielandPowerAttachment.space p = S² ∪_{d_p} D³`):
- 1-localicity of `C` and ordinary topos identification `h τ_{≤ 0} C ≌ ContinuousZpSet.{0} p`
  (upstream Book `main@216d3e0c7`);
- exact cohomological dimension 2 (`≤ 2` and `¬ ≤ 1`) at every final object `t` of `C`
  (open Book PR `#2433@b2468841` specialization);
- concrete coefficient topology, finite 3-cell CW structure, finite singular model, exact prime
  order `p` of `bottomClass p ∈ π₂`, and all-degree elementwise `p`-primary homotopy torsion
  (published fork `f5f3c8b7` `WielandCoefficient` + `WielandTorsion`). -/
theorem warning_7_2_2_31_unconditional (p : ℕ) [Fact p.Prime] :
    let C : SSet.{1} := (wielandInfinitySheaves p : SSet.{1})
    let K := coefficient p
    IsInfinityTopos.{0, 1} C ∧
      IsLocalic.{0, 1} 1 C ∧
      SSet.categoricalEquivalences (SieveComponents.finiteSheafOrbitRestriction p) ∧
      Nonempty ((truncatedObjects 0 C : SSet.{1}).HomotopyCategory ≌
        ContinuousZpSet.{0} p) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧
        HasCohomologicalDimensionLE C t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE C t ((1 : ℕ) : WithBot ℕ)) ∧
      CompactSpace (cgForgetToTop.obj K) ∧
      T2Space (cgForgetToTop.obj K) ∧
      SimplyConnectedSpace (cgForgetToTop.obj K) ∧
      bottomClass p ≠ 1 ∧
      orderOf (bottomClass p) = p ∧
      (∀ j : ℕ, ∀ γ : π_ (j + 1) (cgForgetToTop.obj K) (basepoint p),
        ∃ k : ℕ, γ ^ (p ^ k) = 1) := by
  have hTopos := unconditional_warning_7_2_2_31_topos_clauses p
  have hCoeff := verifiedCoefficientEvidence p
  exact ⟨hTopos.1, hTopos.2.1, hTopos.2.2.1, hTopos.2.2.2.2.1, hTopos.2.2.2.2.2.1,
    hCoeff.1, hCoeff.2.1, hCoeff.2.2.1, hCoeff.2.2.2.2.2.2.1, hCoeff.2.2.2.2.2.2.2,
    wieland_allDegrees_top_pPowerTorsion p⟩

/-! ## Section 2: Conditional Full HTT Warning 7.2.2.31 (ONLY Sullivan Premise `hS` Remaining) -/

/-- **Conditional Full HTT Warning 7.2.2.31 on the Named Original Receiver `C = wielandInfinitySheaves p`:**
Assuming **ONLY** the single remaining Sullivan mapping-space weak-contractibility premise `hS`
on `basedMaps (realizedVertex (B p) (b p)) (basepoint p)`, proves the complete Warning 7.2.2.31
statement on the **exact same ∞-topos `C`** and **exact same final object `t`**:
1. `C` is a 1-localic ∞-topos whose ordinary 0-truncation is `Bℤ_p` (`ContinuousZpSet.{0} p`);
2. there exists a final object `t` of `C` simultaneously having **exact cohomological dimension 2**
   (`HasCohomologicalDimensionLE C t 2` and `¬ HasCohomologicalDimensionLE C t 1`) AND **no finite
   homotopy dimension** (`∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n`);
3. `C` is **not hypercomplete** (`hypercompletion C ≠ ⊤`) and **not locally of finite homotopy
   dimension** (`∀ n : ℕ, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n`), witnessed by the explicit
   ∞-connective non-equivalence `e := circleLoopConstantSheafEdge p (coefficient p) hd`. -/
theorem warning_7_2_2_31_of_sullivan (p : ℕ) [Fact p.Prime]
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (B p) (b p)) (basepoint p))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom) :
    let K := coefficient p
    let YK := cgForgetToTop.obj K
    let C : SSet.{1} := (wielandInfinitySheaves p : SSet.{1})
    let hd : ConstantDeckDiagonals p YK := (WielandReview.pointed_iff p K (basepoint p)).1 hS
    let e := circleLoopConstantSheafEdge p K hd
    IsInfinityTopos.{0, 1} C ∧
      IsLocalic.{0, 1} 1 C ∧
      Nonempty ((truncatedObjects 0 C : SSet.{1}).HomotopyCategory ≌
        ContinuousZpSet.{0} p) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧
        HasCohomologicalDimensionLE C t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE C t ((1 : ℕ) : WithBot ℕ) ∧
        ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      (∀ t : C _⦋0⦌, IsFinal C t →
        HasCohomologicalDimensionLE C t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE C t ((1 : ℕ) : WithBot ℕ) ∧
        ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      IsIso (homMk (e.map (spaceStalk p))) ∧
      IsNConnective ⊤ e ∧
      ¬ IsIso (homMk e) ∧
      hypercompletion C ≠ ⊤ ∧
      (∀ n : WithBot ℕ, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) := by
  have hObs := obstruction_of_sullivan p hS
  obtain ⟨t₀, ht₀, hNoDim⟩ := hObs.2.2.2.2.2.2.1
  have hAllFinal : ∀ t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌,
      IsFinal (wielandInfinitySheaves p : SSet.{1}) t →
        HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((1 : ℕ) : WithBot ℕ) ∧
        ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE (wielandInfinitySheaves p : SSet.{1}) t n := by
    intro t ht
    have hCoh := (unconditional_warning_7_2_2_31_topos_clauses p).2.2.2.2.2.2 t ht
    refine ⟨hCoh.1, hCoh.2, fun n hDim ↦ ?_⟩
    obtain ⟨U, f, hConn, hNoSec⟩ := hObs.2.2.2.2.2.2.2 t ht n
    exact hNoSec (hDim U f hConn)
  exact ⟨isInfinityTopos_wielandInfinitySheaves p,
    SieveComponents.isLocalic_wielandInfinitySheaves p,
    ⟨internalOrbitSheavesEquivContinuousZpSet p⟩,
    ⟨t₀, ht₀,
      hasCohomologicalDimensionLE_two_wielandInfinitySheaves p ht₀,
      not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves p ht₀,
      hNoDim⟩,
    hAllFinal,
    hObs.1, hObs.2.1, hObs.2.2.1, hObs.2.2.2.2.1, hObs.2.2.2.2.2.1⟩

/-- Equivalent conditional full HTT Warning 7.2.2.31 theorem formulated directly via the
iterated-reduced-suspension based-nullhomotopy criterion of `SullivanSuspensionBridge`. -/
theorem warning_7_2_2_31_of_iteratedReducedSusp_nullity (p : ℕ) [Fact p.Prime]
    (hNull : ∀ m : ℕ,
      BasedNullhomotopicAll (iteratedReducedSusp m (classifyingPointed p)) (coefficientPointed p)) :
    let C : SSet.{1} := (wielandInfinitySheaves p : SSet.{1})
    IsInfinityTopos.{0, 1} C ∧
      IsLocalic.{0, 1} 1 C ∧
      Nonempty ((truncatedObjects 0 C : SSet.{1}).HomotopyCategory ≌
        ContinuousZpSet.{0} p) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧
        HasCohomologicalDimensionLE C t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE C t ((1 : ℕ) : WithBot ℕ) ∧
        ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      hypercompletion C ≠ ⊤ ∧
      (∀ n : WithBot ℕ, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) := by
  have hS := (hS_iff_iteratedReducedSusp_nullity p).2 hNull
  have h := warning_7_2_2_31_of_sullivan p hS
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Concrete `p = 2` conditional full HTT Warning 7.2.2.31 instantiation (confirming all
typeclass instances resolve cleanly at the single prime needed for the Warning). -/
theorem warning_7_2_2_31_two_of_iteratedReducedSusp_nullity
    (hNull : ∀ m : ℕ,
      BasedNullhomotopicAll (iteratedReducedSusp m (classifyingPointed 2)) (coefficientPointed 2)) :
    let C : SSet.{1} := (wielandInfinitySheaves 2 : SSet.{1})
    IsInfinityTopos.{0, 1} C ∧
      IsLocalic.{0, 1} 1 C ∧
      Nonempty ((truncatedObjects 0 C : SSet.{1}).HomotopyCategory ≌
        ContinuousZpSet.{0} 2) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧
        HasCohomologicalDimensionLE C t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE C t ((1 : ℕ) : WithBot ℕ) ∧
        ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      hypercompletion C ≠ ⊤ ∧
      (∀ n : WithBot ℕ, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) :=
  warning_7_2_2_31_of_iteratedReducedSusp_nullity 2 hNull

end
end UnifiedWarningIntegration
