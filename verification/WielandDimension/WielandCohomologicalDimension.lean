module

public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter7.CohomologicalDimensionComparison
public import HigherToposTheory.Chapter7.ToposClassicalCohomologyComparison
public import HigherToposTheory.Chapter7.WielandFiniteSiteSheaves
public import HigherToposTheory.Chapter7.WielandNaturalCohomology
public import HigherToposTheory.Chapter7.WielandOrbitProducts
public import HigherToposTheory.Chapter7.WielandOrdinaryCohomologicalDimension
public import HigherToposTheory.Chapter7.WielandOriginalSpaceSheafEquivalence
import HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Exact Cohomological Dimension 2 and Unconditional Topos Clauses for HTT Warning 7.2.2.31

Combines **merged Book `main`** (`216d3e0c7a702096b411429ecd0a5c5a79e688af`, providing the
literal original Wieland orbit site `WielandObj p`, its space-valued sheaf ∞-topos
`wielandInfinitySheaves p`, 1-localicity `SieveComponents.isLocalic_wielandInfinitySheaves`,
internal 0-truncation `internalOrbitSheavesEquiv` / `internalOrbitSheavesEquivContinuousZpSet`,
ordinary abelian sheaf cohomological dimension 2 `wielandOrdinarySheafCohomologicalDimensionTwo`,
and natural continuous cohomology comparison `wielandSheafContinuousCohomologyNatIso`) with
**open Book PR `#2433`** (`b2468841e5dc2a4f19bf18495f6ffe1e8c4e2614`,
`HigherToposTheory.Chapter7.ToposClassicalCohomologyComparison`) on the literal original receiver
`C := (wielandInfinitySheaves p : SSet.{1})`.

## What is proved unconditionally here (zero open mathematical premises)

1. **Exact definitional receiver match (`rfl`):**
   `(wielandInfinitySheaves p : SSet.{1}) = siteSheafTopos (wielandTopology p)`.
2. **All-degree natural continuous-cohomology comparison:**
   `abelianCohomologyCommGrpFunctor ... t n ≅ ... ⋙ wielandStalkContinuousCohomologyFunctor p n ...`
   and `abelianCohomologySet ... t n A ≃ ULift.{1} (Sheaf.H ... n)` for every `n : ℕ`.
3. **Exact cohomological dimension 2 on `wielandInfinitySheaves p`:**
   `HasCohomologicalDimensionLE (wielandInfinitySheaves p) t (2 : ℕ)` and
   `¬ HasCohomologicalDimensionLE (wielandInfinitySheaves p) t (1 : ℕ)` (monoidal-parameter-free
   canonical HTT Definition 7.2.2.18), together with the matching `HasAbelianCohomologicalDimensionLE`
   and `HasEilenbergMacLaneCohomologicalDimLE` statements.
4. **Unified unconditional topos clauses (`unconditional_warning_7_2_2_31_topos_clauses`):**
   packages 1-localicity (`IsLocalic.{0, 1} 1`), ordinary topos identification (`Bℤ_p`), and exact
   cohomological dimension 2 simultaneously on the same literal receiver `wielandInfinitySheaves p`.
5. **Discriminating comparison-model tests:**
   separates the original orbit site `WielandObj p` from the finite-limit comparison site
   `FiniteSite p`, separates `wielandInfinitySheaves p` (exact cohomological dimension 2 with
   explicit nontrivial `H²` witness) from the punctual comparison topos `Shv(N(Discrete PUnit))`
   (cohomological dimension `≤ 0`), separates sheaves from raw presheaves on `WielandObj p`, and
   instantiates concrete primes `p = 2, 3, 5`.

## Scope boundary relative to full HTT Warning 7.2.2.31

This module does **not** prove non-hypercompleteness or failure of finite homotopy dimension of
`wielandInfinitySheaves p`. Those remaining clauses depend on the separate Sullivan mapping-space
weak-contractibility premise `hS` for the concrete finite `p`-torsion CW coefficient
`WielandPowerAttachment.space p` (handled in the sibling `WielandTorsion` / `WielandSuspension`
supplements and composed on the same receiver `wielandInfinitySheaves p` in the integration audit).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.ClassicalSheafCohomologyComplete
open HigherToposTheory.SheafCohomologyInjectiveComparison
open HigherToposTheory.ToposClassicalCohomologyComparison
open HigherToposTheory.WielandProfiniteSite
open scoped Simplicial ZeroObject

namespace WielandCohomologicalDimension

noncomputable section

/-! ## Section 1: Exact Receiver Match and Cohomological Dimension 2 on `wielandInfinitySheaves p` -/

section Dimension

variable (p : ℕ) [Fact p.Prime]

/-- Definitional identity between the literal original Wieland ∞-topos `wielandInfinitySheaves p`
and PR `#2433`'s `siteSheafTopos (wielandTopology p)`. -/
theorem wielandInfinitySheaves_eq_siteSheafTopos :
    (wielandInfinitySheaves p : SSet.{1}) = siteSheafTopos (wielandTopology p) :=
  rfl

/-- `wielandInfinitySheaves p` is an ∞-topos directly via `isInfinityTopos_siteSheafTopos`. -/
theorem isInfinityTopos_wielandInfinitySheaves :
    IsInfinityTopos.{0, 1} (wielandInfinitySheaves p : SSet.{1}) :=
  isInfinityTopos_siteSheafTopos (wielandTopology p)

/-- All-degree natural `CommGrpCat` isomorphism identifying ∞-topos abelian sheaf cohomology on
the literal original receiver `wielandInfinitySheaves p` with continuous `ℤ_[p]`-cohomology. -/
def wielandInfinitySheavesCohomologyIsoContinuous
    [hC : CartesianMonoidalCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1}))]
    [hB : BraidedCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1}))]
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (ht : IsFinal (wielandInfinitySheaves p : SSet.{1}) t) (n : ℕ) :
    abelianCohomologyCommGrpFunctor (isInfinityTopos_wielandInfinitySheaves p) t n ≅
      (letI : CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) := hC
       letI : BraidedCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) := hB
       (commGrpDiscSiteEquivSheafAddCommGrp (wielandTopology p)).functor) ⋙
        wielandStalkContinuousCohomologyFunctor p n ⋙
        AddCommGrpCat.toCommGrp ⋙
        CommGrpCat.uliftFunctor.{1, 0} :=
  letI : CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) := hC
  letI : BraidedCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) := hB
  siteSheafToposCohomologyIsoClassical (wielandTopology p) ht n ≪≫
    Functor.isoWhiskerLeft
      (commGrpDiscSiteEquivSheafAddCommGrp (wielandTopology p)).functor
      (Functor.isoWhiskerRight (wielandSheafContinuousCohomologyNatIso p n)
        (AddCommGrpCat.toCommGrp ⋙ CommGrpCat.uliftFunctor.{1, 0}))

/-- Pointed-set bijection identifying ∞-topos abelian cohomology on `wielandInfinitySheaves p`
with ordinary sheaf cohomology `Sheaf.H` on `(WielandObj p, wielandTopology p)` in every degree. -/
def wielandInfinitySheavesCohomologyEquiv
    [hC : CartesianMonoidalCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1}))]
    [hB : BraidedCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1}))]
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (ht : IsFinal (wielandInfinitySheaves p : SSet.{1}) t) (n : ℕ)
    (A : CommGrp (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1}))) :
    letI : CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) := hC
    letI : BraidedCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) := hB
    abelianCohomologySet (isInfinityTopos_wielandInfinitySheaves p) t n A ≃
      ULift.{1} (Sheaf.H
        ((commGrpDiscSiteEquivSheafAddCommGrp (wielandTopology p)).functor.obj A) n) :=
  letI : CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) := hC
  letI : BraidedCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) := hB
  siteSheafToposCohomologyEquiv (wielandTopology p) ht n A

/-- Upper bound (`HasAbelianCohomologicalDimensionLE ≤ 2`) on `wielandInfinitySheaves p` for any
final object `t` and any Cartesian monoidal / braided structure on `Disc (wielandInfinitySheaves p)`. -/
theorem hasAbelianCohomologicalDimensionLE_two_wielandInfinitySheaves
    [hC : CartesianMonoidalCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1}))]
    [hB : BraidedCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1}))]
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (ht : IsFinal (wielandInfinitySheaves p : SSet.{1}) t) :
    HasAbelianCohomologicalDimensionLE
      (wielandInfinitySheaves p : SSet.{1})
      (isInfinityTopos_wielandInfinitySheaves p)
      t ((2 : ℕ) : WithBot ℕ) := by
  refine (@hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff
    (WielandObj p) _ (wielandTopology p) _ hC hB t ht ((2 : ℕ) : WithBot ℕ)).2 ?_
  intro k hk A
  exact wielandSheafH_subsingleton_of_three_le A k (by
    have hlt : 2 < k := WithBot.coe_lt_coe.1 hk
    omega)

/-- Sharpness (`¬ HasAbelianCohomologicalDimensionLE ≤ 1`) on `wielandInfinitySheaves p` via
`wielandSheaf_nontrivial_H2`. -/
theorem not_hasAbelianCohomologicalDimensionLE_one_wielandInfinitySheaves
    [hC : CartesianMonoidalCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1}))]
    [hB : BraidedCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1}))]
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (ht : IsFinal (wielandInfinitySheaves p : SSet.{1}) t) :
    ¬ HasAbelianCohomologicalDimensionLE
        (wielandInfinitySheaves p : SSet.{1})
        (isInfinityTopos_wielandInfinitySheaves p)
        t ((1 : ℕ) : WithBot ℕ) := by
  intro h
  have hOrd := (@hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff
    (WielandObj p) _ (wielandTopology p) _ hC hB t ht ((1 : ℕ) : WithBot ℕ)).1 h
  obtain ⟨F, hF⟩ := wielandSheaf_nontrivial_H2 p
  exact not_subsingleton_iff_nontrivial.2 hF (hOrd 2 (by decide) F)

/-- Canonical HTT Definition 7.2.2.18 upper bound (monoidal-parameter-free):
`wielandInfinitySheaves p` has cohomological dimension `≤ 2` at every final object `t`. -/
theorem hasCohomologicalDimensionLE_two_wielandInfinitySheaves
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (ht : IsFinal (wielandInfinitySheaves p : SSet.{1}) t) :
    HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((2 : ℕ) : WithBot ℕ) := by
  let : CartesianMonoidalCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})) :=
    siteSheafToposDiscreteCartesianMonoidal (wielandTopology p)
  let : BraidedCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})) :=
    siteSheafToposDiscreteBraided (wielandTopology p)
  exact (hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE
    (isInfinityTopos_wielandInfinitySheaves p) ((2 : ℕ) : WithBot ℕ)).1
    (hasAbelianCohomologicalDimensionLE_two_wielandInfinitySheaves p ht)

/-- Canonical HTT Definition 7.2.2.18 sharpness (monoidal-parameter-free):
`wielandInfinitySheaves p` does not have cohomological dimension `≤ 1` at any final object `t`. -/
theorem not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (ht : IsFinal (wielandInfinitySheaves p : SSet.{1}) t) :
    ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((1 : ℕ) : WithBot ℕ) := by
  let : CartesianMonoidalCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})) :=
    siteSheafToposDiscreteCartesianMonoidal (wielandTopology p)
  let : BraidedCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})) :=
    siteSheafToposDiscreteBraided (wielandTopology p)
  intro h
  exact not_hasAbelianCohomologicalDimensionLE_one_wielandInfinitySheaves p ht
    ((hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE
      (isInfinityTopos_wielandInfinitySheaves p) ((1 : ℕ) : WithBot ℕ)).2 h)

/-- Comparison via Book `main`'s `CohomologicalDimensionComparison`:
exact Eilenberg–MacLane cohomological dimension 2 (`≤ 2` and `¬ ≤ 1`). -/
theorem hasEilenbergMacLaneCohomologicalDimLE_two_and_not_one_wielandInfinitySheaves
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (ht : IsFinal (wielandInfinitySheaves p : SSet.{1}) t) :
    HomotopyVsCohomologicalDim.HasEilenbergMacLaneCohomologicalDimLE
      (wielandInfinitySheaves p : SSet.{1}) t ((2 : ℕ) : WithBot ℕ) ∧
    ¬ HomotopyVsCohomologicalDim.HasEilenbergMacLaneCohomologicalDimLE
      (wielandInfinitySheaves p : SSet.{1}) t ((1 : ℕ) : WithBot ℕ) := by
  let : (wielandInfinitySheaves p : SSet.{1}).Quasicategory :=
    (isInfinityTopos_wielandInfinitySheaves p).connectivityAmbient.quasicategory
  exact ⟨(hasCohomologicalDimensionLE_two_wielandInfinitySheaves p ht).hasEilenbergMacLaneCohomologicalDimLE
      (by decide),
    fun h ↦ not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves p ht
      h.hasCohomologicalDimensionLE⟩

/-- Existence of a final object of `wielandInfinitySheaves p` witnessing exact cohomological
dimension 2 (`≤ 2` and `¬ ≤ 1`). -/
theorem exists_isFinal_exact_cohomologicalDimension_two_wielandInfinitySheaves :
    ∃ t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌,
      IsFinal (wielandInfinitySheaves p : SSet.{1}) t ∧
      HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((2 : ℕ) : WithBot ℕ) ∧
      ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((1 : ℕ) : WithBot ℕ) := by
  obtain ⟨t, ht⟩ := (isInfinityTopos_wielandInfinitySheaves p).connectivityAmbient.exists_isFinal
  exact ⟨t, ht,
    hasCohomologicalDimensionLE_two_wielandInfinitySheaves p ht,
    not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves p ht⟩

/-! ## Section 2: Unconditional Assembly of Clauses 1 & 2 on `wielandInfinitySheaves p` -/

/-- **Unconditional HTT Warning 7.2.2.31 Topos Clauses (Clauses 1 & 2) on the named original
receiver `C := (wielandInfinitySheaves p : SSet.{1})`:**
combines upstream Book `main` (`isLocalic_wielandInfinitySheaves`,
`categoricalEquivalences_finiteSheafOrbitRestriction`, `internalOrbitSheavesEquiv`,
`internalOrbitSheavesEquivContinuousZpSet`) with the newly verified PR `#2433` cohomological
dimension 2 specialization, with zero open mathematical premises. -/
theorem unconditional_warning_7_2_2_31_topos_clauses :
    let C : SSet.{1} := (wielandInfinitySheaves p : SSet.{1})
    IsInfinityTopos.{0, 1} C ∧
      IsLocalic.{0, 1} 1 C ∧
      SSet.categoricalEquivalences (SieveComponents.finiteSheafOrbitRestriction p) ∧
      Nonempty ((truncatedObjects 0 C : SSet.{1}).HomotopyCategory ≌
        Sheaf (wielandTopology p) (Type 0)) ∧
      Nonempty ((truncatedObjects 0 C : SSet.{1}).HomotopyCategory ≌
        ContinuousZpSet.{0} p) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧
        HasCohomologicalDimensionLE C t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE C t ((1 : ℕ) : WithBot ℕ)) ∧
      (∀ t : C _⦋0⦌, IsFinal C t →
        HasCohomologicalDimensionLE C t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE C t ((1 : ℕ) : WithBot ℕ)) :=
  ⟨isInfinityTopos_wielandInfinitySheaves p,
    SieveComponents.isLocalic_wielandInfinitySheaves p,
    SieveComponents.categoricalEquivalences_finiteSheafOrbitRestriction p,
    ⟨internalOrbitSheavesEquiv p⟩,
    ⟨internalOrbitSheavesEquivContinuousZpSet p⟩,
    exists_isFinal_exact_cohomologicalDimension_two_wielandInfinitySheaves p,
    fun _ ht ↦ ⟨hasCohomologicalDimensionLE_two_wielandInfinitySheaves p ht,
      not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves p ht⟩⟩

end Dimension

/-! ## Section 3: Discriminating Tests Separating the Original Receiver from Comparison Models -/

section DiscriminatingTests

/-- **Test 1 (Original orbit site vs. finite-limit comparison site):**
Positive-level orbits in the original Wieland orbit site `WielandObj p` have NO binary product,
whereas the comparison site `FiniteSite p` has all finite limits; nevertheless,
`SieveComponents.finiteSheafOrbitRestriction p` is a categorical equivalence transferring
1-localicity to the literal original receiver `wielandInfinitySheaves p`. -/
theorem originalOrbitSite_distinguished_from_finiteSite (p : ℕ) [Fact p.Prime] :
    (∀ {m n : ℕ}, n ≤ m → 0 < n →
      ¬ HasBinaryProduct (⟨m⟩ : WielandObj p) (⟨n⟩ : WielandObj p)) ∧
    HasFiniteLimits (FiniteSite p) ∧
    SSet.categoricalEquivalences (SieveComponents.finiteSheafOrbitRestriction p) ∧
    IsLocalic.{0, 1} 1 (wielandInfinitySheaves p : SSet.{1}) :=
  ⟨fun h hn ↦ not_hasBinaryProduct_orbits h hn,
    finiteSite_hasFiniteLimits p,
    SieveComponents.categoricalEquivalences_finiteSheafOrbitRestriction p,
    SieveComponents.isLocalic_wielandInfinitySheaves p⟩

/-- **Test 2a (Explicit nontrivial `H²` witness on `wielandInfinitySheaves p`):**
At every final object `t` of `wielandInfinitySheaves p`, there exists an abelian group object
`A` in `Disc (wielandInfinitySheaves p)` with genuinely nontrivial `H²(Shv(N(C_p)); A)`, ruling
out both cohomological dimension `≤ 1` and cohomological dimension `≤ 0`. -/
theorem wielandInfinitySheaves_nontrivial_H2_witness (p : ℕ) [Fact p.Prime]
    {t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (ht : IsFinal (wielandInfinitySheaves p : SSet.{1}) t) :
    letI : CartesianMonoidalCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})) :=
      siteSheafToposDiscreteCartesianMonoidal (wielandTopology p)
    letI : BraidedCategory (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})) :=
      siteSheafToposDiscreteBraided (wielandTopology p)
    (∃ A : CommGrp (discreteObjectsCategory (wielandInfinitySheaves p : SSet.{1})),
      Nontrivial (abelianCohomologySet (isInfinityTopos_wielandInfinitySheaves p) t 2 A)) ∧
    ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((1 : ℕ) : WithBot ℕ) ∧
    ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((0 : ℕ) : WithBot ℕ) := by
  let : CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) :=
    siteSheafToposDiscreteCartesianMonoidal (wielandTopology p)
  let : BraidedCategory (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) :=
    siteSheafToposDiscreteBraided (wielandTopology p)
  refine ⟨?_, not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves p ht, fun h0 ↦
    not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves p ht (h0.mono (by decide))⟩
  obtain ⟨F, hF⟩ := wielandSheaf_nontrivial_H2 p
  let e := commGrpDiscSiteEquivSheafAddCommGrp (wielandTopology p)
  let A : CommGrp (discreteObjectsCategory (siteSheafTopos (wielandTopology p))) :=
    e.inverse.obj F
  have hNT : Nontrivial (Sheaf.H (e.functor.obj A) 2) :=
    (((forget AddCommGrpCat.{0}).mapIso
      ((Sheaf.functorH (wielandTopology p) 2).mapIso (e.counitIso.app F))).toEquiv.nontrivial_congr).2 hF
  have hULift : Nontrivial (ULift.{1} (Sheaf.H (e.functor.obj A) 2)) :=
    Equiv.ulift.nontrivial
  exact ⟨A, (siteSheafToposCohomologyEquiv (wielandTopology p) ht 2 A).nontrivial⟩

/-- Helper equivalence `Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1})) AddCommGrpCat.{0} ≌ AddCommGrpCat.{0}`. -/
private def punitAbelianSheafEquiv :
    Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1})) AddCommGrpCat.{0} ≌ AddCommGrpCat.{0} where
  functor := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⟨PUnit.unit⟩)
  inverse :=
    { obj := fun M ↦ ⟨(Functor.const _).obj M, Presheaf.isSheaf_bot _⟩
      map := fun φ ↦ ⟨(Functor.const _).map φ⟩ }
  unitIso := NatIso.ofComponents
    (fun F ↦
      let eP : F.obj ≅ (Functor.const _).obj (F.obj.obj (op ⟨PUnit.unit⟩)) :=
        NatIso.ofComponents
          (fun U ↦ by rcases U with ⟨⟨⟨⟩⟩⟩; exact Iso.refl _)
          (fun {U V} f ↦ by
            rcases U with ⟨⟨⟨⟩⟩⟩; rcases V with ⟨⟨⟨⟩⟩⟩
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            subst hf; simp)
      { hom := ⟨eP.hom⟩
        inv := ⟨eP.inv⟩
        hom_inv_id := by apply Sheaf.hom_ext; exact eP.hom_inv_id
        inv_hom_id := by apply Sheaf.hom_ext; exact eP.inv_hom_id })
    (fun _ ↦ by
      apply Sheaf.hom_ext; ext U
      rcases U with ⟨⟨⟨⟩⟩⟩; simp)
  counitIso := Iso.refl _

private def punitGlobalSectionsIsoEquiv :
    arbitrarySiteGlobalSectionsFunctor (⊥ : GrothendieckTopology (Discrete PUnit.{1})) ≅
      punitAbelianSheafEquiv.functor :=
  NatIso.ofComponents
    (fun F ↦ AddEquiv.toAddCommGrpIso
      { toFun := fun s ↦ s.app (op ⟨PUnit.unit⟩) PUnit.unit
        invFun := fun x ↦
          { app := fun U _ ↦ by rcases U with ⟨⟨⟨⟩⟩⟩; exact x
            naturality := fun {U V} f _ ↦ by
              rcases U with ⟨⟨⟨⟩⟩⟩; rcases V with ⟨⟨⟨⟩⟩⟩
              have hf : f = 𝟙 _ := Subsingleton.elim _ _
              subst hf; simp; rfl }
        left_inv := fun s ↦ by
          apply DiscretePresheafSection.ext; funext U u
          rcases U with ⟨⟨⟨⟩⟩⟩; rcases u with ⟨⟩; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl })
    (fun _ ↦ by ext s; rfl)

/-- **Test 2b (Punctual comparison topos has cohomological dimension `≤ 0`):**
On the punctual comparison site `(Discrete PUnit.{1}, ⊥)`, `siteSheafTopos ⊥` has canonical
cohomological dimension `≤ 0` (and hence `≤ 1`), strictly separating it from the original
Wieland receiver `wielandInfinitySheaves p` (which has exact cohomological dimension `2` and
`¬ ≤ 1`). -/
theorem punctualComparisonTopos_hasCohomologicalDimensionLE_zero :
    ∃ t₀ : (siteSheafTopos (⊥ : GrothendieckTopology (Discrete PUnit.{1}))) _⦋0⦌,
      IsFinal (siteSheafTopos (⊥ : GrothendieckTopology (Discrete PUnit.{1}))) t₀ ∧
      HasCohomologicalDimensionLE
        (siteSheafTopos (⊥ : GrothendieckTopology (Discrete PUnit.{1}))) t₀ ((0 : ℕ) : WithBot ℕ) := by
  let J : GrothendieckTopology (Discrete PUnit.{1}) := ⊥
  let hX := isInfinityTopos_siteSheafTopos J
  obtain ⟨t₀, ht₀⟩ := hX.connectivityAmbient.exists_isFinal
  let : CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J)) :=
    siteSheafToposDiscreteCartesianMonoidal J
  let : BraidedCategory (discreteObjectsCategory (siteSheafTopos J)) :=
    siteSheafToposDiscreteBraided J
  refine ⟨t₀, ht₀, (hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE hX
    ((0 : ℕ) : WithBot ℕ)).1 ?_⟩
  rw [hasAbelianCohomologicalDimensionLE_siteSheafTopos_iff J ht₀ ((0 : ℕ) : WithBot ℕ)]
  intro k hk A
  cases k with
  | zero => exact (lt_irrefl ((0 : ℕ) : WithBot ℕ) hk).elim
  | succ m =>
    let := arbitrarySiteGlobalSectionsFunctor_additive J
    let Γ₁ := arbitrarySiteGlobalSectionsFunctor J
    have : Γ₁.IsEquivalence := Functor.isEquivalence_of_iso punitGlobalSectionsIsoEquiv.symm
    have : PreservesFiniteLimits Γ₁ := inferInstance
    have : PreservesFiniteColimits Γ₁ := inferInstance
    let R : InjectiveResolution A := InjectiveResolution.of A
    have hExact' : (((Γ₁.mapHomologicalComplex _).obj R.cocomplex).sc' m (m + 1) (m + 2)).Exact :=
      (R.exact_succ m).map Γ₁
    have hExact : (((Γ₁.mapHomologicalComplex _).obj R.cocomplex).sc (m + 1)).Exact :=
      ShortComplex.exact_of_iso
        ((((Γ₁.mapHomologicalComplex _).obj R.cocomplex).isoSc' m (m + 1) (m + 2)
          (by simp) (by simp)).symm)
        hExact'
    have hZeroH : IsZero ((((Γ₁.mapHomologicalComplex _).obj R.cocomplex)).homology (m + 1)) :=
      (ShortComplex.exact_iff_isZero_homology _).1 hExact
    have hZeroR : IsZero ((Γ₁.rightDerived (m + 1)).obj A) :=
      IsZero.of_iso hZeroH (R.isoRightDerivedObj Γ₁ (m + 1))
    have hZeroSh : IsZero ((Sheaf.functorH J (m + 1)).obj A) :=
      IsZero.of_iso hZeroR ((sheafCohomologyIsoRightDerived_arbitrarySite J (m + 1)).app A)
    have hid := (Limits.IsZero.iff_id_eq_zero _).1 hZeroSh
    refine ⟨fun x y ↦ ?_⟩
    exact (ConcreteCategory.congr_hom hid x).trans (ConcreteCategory.congr_hom hid y).symm

/-- Object assignment of the non-sheaf presheaf on `WielandObj p`: `Bool` at level `0` and
`PUnit` at positive levels. -/
@[expose] def nonSheafObj (n : ℕ) : Type 0 :=
  match n with
  | Nat.zero => Bool
  | Nat.succ _ => PUnit.{1}

/-- Transition map for `nonSheafWielandPresheaf`. -/
@[expose] def nonSheafMap {a b : ℕ} (h : a ≤ b) : nonSheafObj a → nonSheafObj b :=
  match a, b, h with
  | Nat.zero, Nat.zero, _ => id
  | _, Nat.succ _, _ => fun _ ↦ PUnit.unit
  | Nat.succ n, Nat.zero, h => absurd h (Nat.not_succ_le_zero n)

private theorem nonSheafMap_id (a : ℕ) (h : a ≤ a) (x : nonSheafObj a) :
    nonSheafMap h x = x := by
  cases a with
  | zero => rfl
  | succ _ => cases x; rfl

private theorem nonSheafMap_comp {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : a ≤ c)
    (x : nonSheafObj a) :
    nonSheafMap h3 x = nonSheafMap h2 (nonSheafMap h1 x) := by
  cases a with
  | zero =>
    cases b with
    | zero => cases c <;> rfl
    | succ _ =>
      cases c with
      | zero => exact absurd h2 (Nat.not_succ_le_zero _)
      | succ _ => rfl
  | succ _ =>
    cases b with
    | zero => exact absurd h1 (Nat.not_succ_le_zero _)
    | succ _ =>
      cases c with
      | zero => exact absurd h2 (Nat.not_succ_le_zero _)
      | succ _ => rfl

/-- A concrete ordinary presheaf on `WielandObj p` taking `Bool` at level `0` and `PUnit` at
positive levels `≥ 1`. -/
@[expose] def nonSheafWielandPresheaf (p : ℕ) [Fact p.Prime] : (WielandObj p)ᵒᵖ ⥤ Type 0 where
  obj U := nonSheafObj U.unop.level
  map {U V} f := TypeCat.ofHom (nonSheafMap (le_of_hom f.unop))
  map_id U := by
    ext x
    exact nonSheafMap_id U.unop.level (le_of_hom (𝟙 U).unop) x
  map_comp {U V W} f g := by
    ext x
    exact nonSheafMap_comp (le_of_hom f.unop) (le_of_hom g.unop) (le_of_hom (f ≫ g).unop) x

/-- **Test 3 (Sheaves on `wielandTopology p` vs. raw presheaves on `WielandObj p`):**
`nonSheafWielandPresheaf p` fails the atomic sheaf condition (`isSheaf_wielandTopology_iff`),
demonstrating that `wielandTopology p` is nontrivial and strictly separates sheaves from raw
presheaves on `WielandObj p`. -/
theorem nonSheafWielandPresheaf_not_isSheaf (p : ℕ) [Fact p.Prime] :
    ¬ Presieve.IsSheaf (wielandTopology p) (nonSheafWielandPresheaf p) := by
  intro h
  have hinj := ((isSheaf_wielandTopology_iff (nonSheafWielandPresheaf p)).1 h
    (m := 1) (n := 0) (by decide)).1
  have heq : (nonSheafWielandPresheaf p).map (proj (p := p) (by decide : 0 ≤ 1)).op false =
      (nonSheafWielandPresheaf p).map (proj (p := p) (by decide : 0 ≤ 1)).op true := rfl
  exact Bool.false_ne_true (hinj heq)

/-- **Test 4 (Concrete prime instantiations `p = 2, 3, 5`):**
verifies clean unconditional instantiation of all topos clauses at three explicit primes. -/
theorem warning_7_2_2_31_topos_clauses_primes_2_3_5 :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (IsLocalic.{0, 1} 1 (wielandInfinitySheaves 2 : SSet.{1}) ∧
      ∃ t : (wielandInfinitySheaves 2 : SSet.{1}) _⦋0⦌,
        IsFinal (wielandInfinitySheaves 2 : SSet.{1}) t ∧
        HasCohomologicalDimensionLE (wielandInfinitySheaves 2 : SSet.{1}) t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves 2 : SSet.{1}) t ((1 : ℕ) : WithBot ℕ)) ∧
    (IsLocalic.{0, 1} 1 (wielandInfinitySheaves 3 : SSet.{1}) ∧
      ∃ t : (wielandInfinitySheaves 3 : SSet.{1}) _⦋0⦌,
        IsFinal (wielandInfinitySheaves 3 : SSet.{1}) t ∧
        HasCohomologicalDimensionLE (wielandInfinitySheaves 3 : SSet.{1}) t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves 3 : SSet.{1}) t ((1 : ℕ) : WithBot ℕ)) ∧
    (IsLocalic.{0, 1} 1 (wielandInfinitySheaves 5 : SSet.{1}) ∧
      ∃ t : (wielandInfinitySheaves 5 : SSet.{1}) _⦋0⦌,
        IsFinal (wielandInfinitySheaves 5 : SSet.{1}) t ∧
        HasCohomologicalDimensionLE (wielandInfinitySheaves 5 : SSet.{1}) t ((2 : ℕ) : WithBot ℕ) ∧
        ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves 5 : SSet.{1}) t ((1 : ℕ) : WithBot ℕ)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨⟨SieveComponents.isLocalic_wielandInfinitySheaves 2,
      exists_isFinal_exact_cohomologicalDimension_two_wielandInfinitySheaves 2⟩,
    ⟨SieveComponents.isLocalic_wielandInfinitySheaves 3,
      exists_isFinal_exact_cohomologicalDimension_two_wielandInfinitySheaves 3⟩,
    ⟨SieveComponents.isLocalic_wielandInfinitySheaves 5,
      exists_isFinal_exact_cohomologicalDimension_two_wielandInfinitySheaves 5⟩⟩

end DiscriminatingTests

end

end WielandCohomologicalDimension
