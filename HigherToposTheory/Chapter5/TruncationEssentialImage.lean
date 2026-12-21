module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.TruncatedObjects

/-!
# The essential image of truncation

[HTT Remark 5.5.6.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=515),
April 2017, printed p. 497. A truncation reflector identifies the full
subcategory of truncated objects with the essential image of its associated
endofunctor. The identification respects the two inclusions and
corestricts the reflector itself.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {R : C ⟶ (truncatedObjects k C : SSet.{u})}

/-- The essential-image object property of the actual truncation endofunctor
is the original property of being `k`-truncated. -/
theorem essentialImageProperty_truncation
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects k C).ι) :
    essentialImageProperty (R ≫ (truncatedObjects k C).ι) = truncatedObjectProperty k C := by
  ext z
  induction z using HomotopyCategory.rec with
  | mk z =>
    let P := truncatedObjectProperty k C
    constructor
    · rintro ⟨c, ⟨e⟩⟩
      induction c using HomotopyCategory.rec with
      | mk c =>
        let r := R.app (op ⦋0⦌) c
        have hr : IsTruncatedObject k r.val := (mem_fullSubcategory_obj_zero P r.val).1 r.property
        exact (isTruncatedObject_iff_of_iso e k).1 hr
    · intro hz
      let z' : (truncatedObjects k C : SSet.{u}) _⦋0⦌ :=
        ⟨z, (mem_fullSubcategory_obj_zero P z).2 hz⟩
      obtain ⟨q, hq, _⟩ := exists_equivalence_to_essentialImage_of_localization hR
        (isFullyFaithful_fullSubcategory_ι P) (NaturallyEquivalent.refl _)
      let z'' := q.app (op ⦋0⦌) z'
      have hval : z''.val = z := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋0⦌)) z'
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        exact h
      exact hval ▸ (mem_fullSubcategory_obj_zero (essentialImageProperty _) z''.val).1 z''.property

/-- The two full subcomplexes of the original ambient category agree. -/
theorem essentialImageSubcategory_truncation
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects k C).ι) :
    essentialImageSubcategory (R ≫ (truncatedObjects k C).ι) = truncatedObjects k C :=
  congrArg (fullSubcategory C) (essentialImageProperty_truncation hR)

/-- The equality gives the canonical identification over the original ambient category. -/
noncomputable def truncationEssentialImageIso
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects k C).ι) :
    (essentialImageSubcategory (R ≫ (truncatedObjects k C).ι) : SSet.{u}) ≅
      (truncatedObjects k C : SSet.{u}) :=
  Subcomplex.eqToIso (essentialImageSubcategory_truncation hR)

@[reassoc (attr := simp)]
theorem truncationEssentialImageIso_hom_ι
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects k C).ι) :
    (truncationEssentialImageIso hR).hom ≫ (truncatedObjects k C).ι =
      (essentialImageSubcategory (R ≫ (truncatedObjects k C).ι)).ι := by
  rw [truncationEssentialImageIso, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]

/-- Corestricting the actual truncation endofunctor gives the original reflector
under the canonical identification of its targets. -/
@[reassoc]
theorem toEssentialImage_truncation
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects k C).ι) :
    toEssentialImage (R ≫ (truncatedObjects k C).ι) ≫ (truncationEssentialImageIso hR).hom = R := by
  apply (cancel_mono (truncatedObjects k C).ι).1
  rw [Category.assoc, truncationEssentialImageIso_hom_ι, toEssentialImage_ι]

end HigherToposTheory
