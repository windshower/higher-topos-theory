module

public import HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter7.CohomologicalDimensionComparison
public import HigherToposTheory.Chapter7.ToposClassicalCohomologyComparison
public import HigherToposTheory.Chapter7.WielandNaturalCohomology
public import HigherToposTheory.Chapter7.WielandOrdinaryCohomologicalDimension

/-!
# Minimal consumer: cohomological dimension 2 of `wielandInfinitySheaves p`

Directly specializes open Book PR `#2433` (`ToposClassicalCohomologyComparison`) to
`(WielandObj p, wielandTopology p)` and combines it with Book `main`
(`WielandOrdinaryCohomologicalDimension`, `WielandNaturalCohomology`,
`AbelianSheafCohomology`, `CohomologicalDimensionComparison`).
-/

public section

open CategoryTheory
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.ToposClassicalCohomologyComparison
open HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace WielandCohomologicalDimensionConsumer

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- Definitional identity between the literal Wieland `∞`-topos `wielandInfinitySheaves p`
and PR `#2433`'s `siteSheafTopos (wielandTopology p)`. -/
theorem wielandInfinitySheaves_eq_siteSheafTopos :
    (wielandInfinitySheaves p : SSet.{1}) = siteSheafTopos (wielandTopology p) :=
  rfl

/-- `wielandInfinitySheaves p` is an `∞`-topos directly via `isInfinityTopos_siteSheafTopos`. -/
theorem isInfinityTopos_wielandInfinitySheaves :
    IsInfinityTopos.{0, 1} (wielandInfinitySheaves p : SSet.{1}) :=
  isInfinityTopos_siteSheafTopos (wielandTopology p)

/-- Direct specialization of PR `#2433`'s `siteSheafToposCohomologyIsoClassical` combined with
Book `main`'s `wielandSheafContinuousCohomologyNatIso`: `∞`-topos abelian cohomology on
`wielandInfinitySheaves p` agrees naturally in every degree with continuous `ℤ_[p]`-cohomology. -/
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

/-- Direct specialization of PR `#2433`'s `siteSheafToposCohomologyEquiv` to
`wielandInfinitySheaves p`. -/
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

/-- Upper bound (`HasAbelianCohomologicalDimensionLE ≤ 2`) for any final object `t` and any
Cartesian monoidal / braided structure on `Disc (wielandInfinitySheaves p)`. -/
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

/-- Sharpness (`¬ HasAbelianCohomologicalDimensionLE ≤ 1`) via `wielandSheaf_nontrivial_H2`. -/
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
dimension 2 (both `≤ 2` and `¬ ≤ 1`). -/
theorem exists_isFinal_exact_cohomologicalDimension_two_wielandInfinitySheaves :
    ∃ t : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌,
      IsFinal (wielandInfinitySheaves p : SSet.{1}) t ∧
      HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((2 : ℕ) : WithBot ℕ) ∧
      ¬ HasCohomologicalDimensionLE (wielandInfinitySheaves p : SSet.{1}) t ((1 : ℕ) : WithBot ℕ) := by
  obtain ⟨t, ht⟩ := (isInfinityTopos_wielandInfinitySheaves p).connectivityAmbient.exists_isFinal
  exact ⟨t, ht,
    hasCohomologicalDimensionLE_two_wielandInfinitySheaves p ht,
    not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves p ht⟩

end

end WielandCohomologicalDimensionConsumer
