module

public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.KSheafFilteredColimits
public import HigherToposTheory.Chapter7.SheafKSheafEquivalence

import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.TrivialFibrationContinuity
import all HigherToposTheory.Chapter7.KSheafLocality
import HigherToposTheory.Chapter7.LeftExactFilteredColimits

/-!
# Global sections on a compact Hausdorff space commute with filtered colimits

[HTT Corollary 7.3.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=794): if `X` is a
compact Hausdorff space, then `Γ : Shv(X) ⟶ 𝒮`, `F ↦ F(X)`, preserves filtered colimits.

As in print, `Shv(X)` is replaced by the ∞-category of `K`-sheaves. By HTT Corollary 7.3.4.10 both
are targets of trivial Kan fibrations from the ∞-category `Shv_KU(X)` of presheaves on the compact
and open subsets. Since `X` is both compact and open, a sheaf and the corresponding `K`-sheaf have
the same value at `X`. Filtered colimits of `K`-sheaves are computed on each compact subset.

The argument applies to every compact open subset of a locally compact Hausdorff space, and to
sheaves with values in a quasicategory `C` with small limits and left exact small filtered colimits.

* `isSmallKappaContinuous_sheafEvaluation_of_isCompact`: this general form.
* `isSmallKappaContinuous_sheafGlobalSections_of_t2Space` and
  `isSmallKappaContinuous_sheafGlobalSections_of_t2Space_ulift`: HTT Corollary 7.3.4.12, for a space
  `X : Type (u + 1)` that is `u`-small and for a space `X : Type u`.

A compact Hausdorff space need not have a basis of compact open subsets, so this is independent of
the result on coherent spaces, `isSmallKappaContinuous_sheafGlobalSections`.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.FunctorFilteredColimits HigherToposTheory.KSheafLocality
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

variable {X : Type u} [TopologicalSpace X]

namespace CompactOrOpen

/-- On vertices, `iU X` is the inclusion of the open subsets. -/
theorem iU_app_vertex (U : Opens X) :
    (iU X).app (op ⦋0⦌) (posetOpVertex U) = posetOpVertex (fromOpen U) :=
  ComposableArrows.ext₀ rfl

/-- On vertices, `iK X` is the inclusion of the compact subsets. -/
theorem iK_app_vertex (K : CompactSubsets X) :
    (iK X).app (op ⦋0⦌) (compactVertex K) = posetOpVertex (fromCompact K) := by
  have h : (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌) (posetOpVertex K) = compactVertex K :=
    nerveOpIso_hom_nerveVertex K
  rw [← h]
  refine (congrArg (fun f ↦ f.app (op ⦋0⦌) (posetOpVertex K)) nerveOpIso_hom_comp_iK).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- A presheaf on the compact and open subsets has one value at a compact open subset `U`: it can be
restricted to the open subsets or to the compact subsets before it is evaluated at `U`. -/
theorem restriction_evalAtVertex (C : SSet.{u}) (U : Opens X) (hU : IsCompact (U : Set X)) :
    (pre (iU X)).app C ≫ evalAtVertex (posetOpVertex U) C =
      (pre (iK X)).app C ≫ evalAtVertex (compactVertex ⟨U, hU⟩) C := by
  rw [evalAtVertex_pre, evalAtVertex_pre, iU_app_vertex, iK_app_vertex]
  rfl

end CompactOrOpen

open CompactOrOpen

/-- Let `U` be a compact open subset of a locally compact Hausdorff space `X`. Then `F ↦ F(U)`
preserves small filtered colimits of sheaves with values in a quasicategory `C` that has small
limits and left exact small filtered colimits. -/
theorem isSmallKappaContinuous_sheafEvaluation_of_isCompact [T2Space X] [LocallyCompactSpace X]
    [Small.{v} X] {C : SSet.{u}} [C.Quasicategory] (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hLim : AdmitsSmallLimits.{u, v} C) {U : Opens X} (hU : IsCompact (U : Set X)) :
    IsSmallKappaContinuous.{u, w, v} (sheafEvaluation C U) Cardinal.aleph0 := by
  have hq (A : SSet.{u}) : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have := hq (nerve (Opens X)ᵒᵖ)
  have := hq (nerve (CompactOrOpen X)ᵒᵖ)
  have := hq (nerve (CompactSubsets X)).op
  have : (kSheaves X C : SSet.{u}).Quasicategory :=
    inferInstanceAs (fullSubcategory _ (kSheafProperty X C) : SSet.{u}).Quasicategory
  have h : restrictionToSheaves X C ≫ sheafEvaluation C U =
      restrictionToKSheaves X C hC ≫ kSheafEvaluation C ⟨U, hU⟩ := by
    rw [sheafEvaluation, kSheafEvaluation, restrictionToSheaves_ι_assoc,
      restrictionToKSheaves_ι_assoc, restriction_evalAtVertex]
  rw [← isSmallKappaContinuous_comp_iff_of_trivialKanFibrations
    (trivialKanFibrations_restrictionToSheaves X C hC), h,
    isSmallKappaContinuous_comp_iff_of_trivialKanFibrations
      (trivialKanFibrations_restrictionToKSheaves X C hC hLim)]
  exact isSmallKappaContinuous_kSheafEvaluation hC _

/-- **HTT Corollary 7.3.4.12.** Let `X` be a small compact Hausdorff space. Then `Shv(X)` has small
filtered colimits, and `Γ : Shv(X) ⟶ 𝒮` preserves them. -/
theorem isSmallKappaContinuous_sheafGlobalSections_of_t2Space (X : Type (u + 1))
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Small.{u} X] :
    IsSmallKappaContinuous.{u + 1, v, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0 :=
  isSmallKappaContinuous_sheafEvaluation_of_isCompact hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces isCompact_univ

/-- **HTT Corollary 7.3.4.12** for a compact Hausdorff space `X` in the universe of the spaces of
sections. As elsewhere in the Book, `Shv(X)` is formed on the copy of `X` in the next universe. -/
theorem isSmallKappaContinuous_sheafGlobalSections_of_t2Space_ulift (X : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    IsSmallKappaContinuous.{u + 1, v, u}
      (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) Cardinal.aleph0 :=
  isSmallKappaContinuous_sheafGlobalSections_of_t2Space _

end

end HigherToposTheory
