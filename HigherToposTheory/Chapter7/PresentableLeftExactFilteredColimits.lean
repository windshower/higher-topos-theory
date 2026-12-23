module

public import HigherToposTheory.Chapter6.LiteralAccessibility
public import HigherToposTheory.Chapter7.FilteredColimitsOfLocalizations
public import HigherToposTheory.Chapter7.LeftExactLocalizationFilteredColimits

import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.ToposFilteredColimits

/-!
# Presentable ∞-categories with left exact filtered colimits

[HTT Definition 7.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787) (April 9, 2017,
printed p. 769) is about a presentable ∞-category `C`: filtered colimits in `C` are left exact if
the colimit functor `Fun(I, C) ⟶ C` is left exact for every small filtered ∞-category `I`. This is
`IsPresentableWithLeftExactFilteredColimits C`. Here presentable means accessible in the sense of
HTT Definition 5.4.2.1 (`IsIndAccessible`) with small colimits, for `C : SSet.{u + 1}` and `u`-small
colimits.

A presentable ∞-category has finite limits, because it is a localization of an ∞-category of
presheaves (HTT Corollary 5.5.2.4). So the finite limits which `Chapter7/FunctorFilteredColimits`,
`Chapter7/FilteredColimitsOfLocalizations` and `Chapter7/LeftExactLocalizationFilteredColimits`
have as a hypothesis are automatic, and the statements take their printed form.

## Main statements

* `isPresentableWithLeftExactFilteredColimits_iff_isIndAccessible`: the condition of HTT Definition
  7.3.4.2, with presentability as in HTT Definitions 5.4.2.1 and 5.5.0.1.
* `isPresentableWithLeftExactFilteredColimits_iff_hasLeftExactFilteredColimits`: for presentable
  `C` it is enough that one colimit functor is left exact for every `I`.
* `IsPresentableWithLeftExactFilteredColimits.essentialImageSubcategory`, `.of_localization`: HTT
  Example 7.3.4.6. The essential image of an accessible left exact localization functor is
  presentable, and its filtered colimits are left exact.
* `isPresentableQuasicategory_truncatedObjects_presheaves`: the `k`-truncated presheaves on a small
  ∞-category form a presentable ∞-category, for `k ≥ -2`.
* `IsNTopos.isPresentableWithLeftExactFilteredColimits`,
  `IsInfinityTopos.isPresentableWithLeftExactFilteredColimits`: HTT Example 7.3.4.7, for
  `0 ≤ n < ∞` and for `n = ∞`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {C : SSet.{u + 1}} [C.Quasicategory]

/-! ### Finite limits -/

/-- A presentable ∞-category has finite limits. This is the finite case of HTT Corollary 5.5.2.4. -/
theorem IsPresentableQuasicategory.admitsFiniteLimits
    (hC : IsPresentableQuasicategory.{u, u + 1} C) : AdmitsFiniteColimits C.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  let : FunctorToTypes.Small.{u} K := fun d ↦ by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (K.obj d)
    exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)
  obtain ⟨q, hq, hlim⟩ :=
    ElementaryToposCartesianClosed.admitsSmallLimits_of_isPresentable hC p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

namespace FunctorFilteredColimits

/-! ### The definition -/

/-- **HTT Definition 7.3.4.2.** `IsPresentableWithLeftExactFilteredColimits C` holds if and only if
`C` is accessible in the sense of HTT Definition 5.4.2.1, has small colimits, and for every small
filtered ∞-category `I` the colimit functor `Fun(I, C) ⟶ C` is left exact. -/
theorem isPresentableWithLeftExactFilteredColimits_iff_isIndAccessible :
    IsPresentableWithLeftExactFilteredColimits.{u, u + 1} C ↔
      (IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C) ∧
        FilteredColimitsAreLeftExact.{u + 1, u} C :=
  and_congr_left' isPresentableQuasicategory_iff_isIndAccessible

/-- Let `C` be presentable. Filtered colimits in `C` are left exact if and only if every small
filtered ∞-category `I` has some left exact colimit functor `Fun(I, C) ⟶ C`. -/
theorem isPresentableWithLeftExactFilteredColimits_iff_hasLeftExactFilteredColimits
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsPresentableWithLeftExactFilteredColimits.{u, u + 1} C ↔
      HasLeftExactFilteredColimits.{u + 1, u} C :=
  (and_iff_right hC).trans
    (filteredColimitsAreLeftExact_iff_hasLeftExactFilteredColimits hC.2 hC.admitsFiniteLimits)

/-! ### Localizations -/

omit [C.Quasicategory] in
private theorem isSmallKappaContinuous_of_ofSize {D : SSet.{u + 1}} {F : C ⟶ D} {κ : Cardinal.{u}}
    (h : IsKappaContinuousOfSize.{u, u + 1} F κ) : IsSmallKappaContinuous.{u + 1, u, u} F κ :=
  ⟨⟨h.sourceQuasicategory, h.isRegular, h.exists_colimit⟩, h.targetQuasicategory,
    h.preserves_colimit⟩

/-- **HTT Example 7.3.4.6**, for a localization `L : C ⟶ D` with fully faithful right adjoint `R`.
Let `C` be presentable with left exact filtered colimits, and let `L` be left exact. If the
localization is accessible, that is, if `D` or the functor `L ≫ R` is accessible, then `D` is
presentable and its filtered colimits are left exact. -/
theorem IsPresentableWithLeftExactFilteredColimits.of_localization {D : SSet.{u + 1}}
    [D.Quasicategory] (hC : IsPresentableWithLeftExactFilteredColimits.{u, u + 1} C) {L : C ⟶ D}
    {R : D ⟶ C} (hLR : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hacc : IsIndAccessible.{u} D ∨
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ R) κ) :
    IsPresentableWithLeftExactFilteredColimits.{u, u + 1} D :=
  ⟨isPresentableQuasicategory_iff_isIndAccessible.2
      (isIndAccessible_and_admitsSmallColimits_of_isLocalization hLR hR
        (isPresentableQuasicategory_iff_isIndAccessible.1 hC.1) hacc),
    hC.2.of_leftExactLocalization hLR hR hL hC.1.2 hC.1.admitsFiniteLimits⟩

/-- **HTT Example 7.3.4.6.** Let `C` be a presentable ∞-category in which filtered colimits are left
exact, and let `L : C ⟶ C` be an accessible left exact localization functor. Then the essential
image of `L` is presentable, and filtered colimits in it are left exact. -/
theorem IsPresentableWithLeftExactFilteredColimits.essentialImageSubcategory
    (hC : IsPresentableWithLeftExactFilteredColimits.{u, u + 1} C) {L : C ⟶ C}
    (hL : IsLocalizationEndofunctor L) (hLex : IsLeftExact L) {κ : Cardinal.{u}}
    (hκ : IsSmallKappaContinuous.{u + 1, u, u} L κ) :
    IsPresentableWithLeftExactFilteredColimits.{u, u + 1}
      (HigherToposTheory.essentialImageSubcategory L : SSet.{u + 1}) :=
  ⟨hC.1.essentialImageSubcategory_of_isSmallKappaContinuous L hL hκ,
    hL.filteredColimitsAreLeftExact_essentialImage hLex hC.1.admitsFiniteLimits
      hC.hasLeftExactFilteredColimits⟩

end FunctorFilteredColimits

/-! ### Topoi -/

private theorem isInfinityTopos_ambientPresheaves (A : SSet.{u}) [A.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} A) := by
  let e : printedPresheaves A ≅ PresheafAmbient.presheaves.{u, u + 1} A :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  exact isInfinityTopos_of_iso_presheaves e

/-- For `k ≥ -2`, the `k`-truncated presheaves of spaces on a small ∞-category form a presentable
∞-category: they are an accessible localization of all presheaves, since they are closed under
filtered colimits. -/
theorem isPresentableQuasicategory_truncatedObjects_presheaves (A : SSet.{u}) [A.Quasicategory]
    {k : ℤ} (hk : -2 ≤ k) :
    IsPresentableQuasicategory.{u, u + 1}
      (truncatedObjects k (PresheafAmbient.presheaves.{u, u + 1} A) : SSet.{u + 1}) := by
  have hP := isInfinityTopos_ambientPresheaves A
  have hPres := hP.isPresentableQuasicategory
  obtain ⟨T, hT⟩ := hP.isReflectiveSubcategory_truncated hk
  have : (truncatedObjects k (PresheafAmbient.presheaves.{u, u + 1} A) :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  refine .of_isLocalizationFunctor_isSmallKappaContinuous (κ := Cardinal.aleph0) hT
    (isFullyFaithful_fullSubcategory_ι _) hPres
    ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ hPres.2 p⟩, inferInstance,
      fun hK c hc ↦ ?_⟩
  have hclosed : TruncatedClosedUnderFilteredColimits.{u} _ k Cardinal.aleph0.{u} :=
    PresheafAmbient.truncatedClosedUnderFilteredColimits.{u, u + 1} A k _
  exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp
    (TruncatedClosedUnderFilteredColimits.isColimitDiagram_comp_ι hclosed hK _
      (hT.isColimitDiagram_comp c hc) (hPres.2 _))

/-- **HTT Example 7.3.4.7** for `0 ≤ n < ∞`. An `n`-topos is a presentable ∞-category in which
filtered colimits are left exact. -/
theorem IsNTopos.isPresentableWithLeftExactFilteredColimits {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) :
    IsPresentableWithLeftExactFilteredColimits.{u, u + 1} X := by
  have : X.Quasicategory := hX.quasicategory
  refine ⟨?_, hX.filteredColimitsAreLeftExact⟩
  obtain ⟨A, _, L, R, hLR, hR, -, κ, hκ⟩ := hX
  have := hκ.sourceQuasicategory
  exact .of_isLocalizationFunctor_isSmallKappaContinuous hLR hR
    (isPresentableQuasicategory_truncatedObjects_presheaves A (by lia))
    (isSmallKappaContinuous_of_ofSize hκ)

/-- **HTT Example 7.3.4.7** for `n = ∞`. An ∞-topos is a presentable ∞-category in which filtered
colimits are left exact. -/
theorem IsInfinityTopos.isPresentableWithLeftExactFilteredColimits {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsPresentableWithLeftExactFilteredColimits.{u, u + 1} X :=
  ⟨hX.isPresentableQuasicategory, hX.filteredColimitsAreLeftExact⟩

end HigherToposTheory
