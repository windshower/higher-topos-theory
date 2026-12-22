module

public import HigherToposTheory.Chapter5.PointwiseLeftKanRestriction
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter7.CoherentSpaceSheaves

import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Restriction of right Kan extensions is a trivial Kan fibration

This is the dual of `trivialKanFibrations_restriction_of_isPointwiseLeftKan`. Let `B` and `C` be
quasicategories, `A` a full subcategory of `B` and `M` a full subcategory of `Fun(A, C)`. Let `L` be
the full subcategory of `Fun(B, C)` of all right Kan extensions of functors in `M`. If the functors
in `M` have right Kan extensions, then the restriction `L ⟶ M` is a trivial Kan fibration.

The statement follows from `trivialKanFibrations_pointwiseRightRestriction`, the dual of
[HTT Proposition 4.3.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=302). There `M` is
the full subcategory of all functors which have a pointwise right Kan extension.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {A B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]

/-- **The dual of HTT Proposition 4.3.2.15 for functor quasicategories.** Let `A` be identified with
the full subcategory of a quasicategory `B` on `P`, by an isomorphism `e` which is compatible with a
map `i : A ⟶ B`. Let `M` be a full subcategory of `Fun(A, C)` such that every functor `F₀` in `M`
has the limits that compute its pointwise right Kan extension, and let `L` be the full subcategory
of `Fun(B, C)` of all functors which are pointwise right Kan extensions from `A` and whose
restriction to `A` lies in `M`. Then the restriction `L ⟶ M` is a trivial Kan fibration. -/
theorem trivialKanFibrations_restriction_of_isPointwiseRightKan
    {P : ObjectProperty B.HomotopyCategory} (e : A ≅ (fullSubcategory B P : SSet.{u})) {i : A ⟶ B}
    (he : e.hom ≫ (fullSubcategory B P).ι = i)
    {L : ObjectProperty ((ihom B).obj C).HomotopyCategory}
    {M : ObjectProperty ((ihom A).obj C).HomotopyCategory}
    (hL : ∀ F : B ⟶ C, L (HomotopyCategory.mk (functionSpaceVertexEquiv B C F)) ↔
      IsPointwiseRightKan P F ∧
        M (HomotopyCategory.mk (functionSpaceVertexEquiv A C (i ≫ F))))
    (hM : ∀ F₀ : A ⟶ C, M (HomotopyCategory.mk (functionSpaceVertexEquiv A C F₀)) →
      ∀ x : B _⦋0⦌, ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink P x) ⟶ C,
        simplicialJoinInr _ _ ≫ q =
          coLinkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ e.inv ≫ F₀ ∧
        IsLimitDiagram q)
    {s : (fullSubcategory _ L : SSet.{u}) ⟶ (fullSubcategory _ M : SSet.{u})}
    (hs : s ≫ (fullSubcategory _ M).ι = (fullSubcategory _ L).ι ≫ (pre i).app C) :
    trivialKanFibrations s := by
  let E := pointwiseRightExtensions B P C
  let Z := commaLimitDiagrams B P C
  have hE (F : B ⟶ C) : pointwiseRightExtensionObjects B P C
      (HomotopyCategory.mk (functionSpaceVertexEquiv B C F)) ↔ IsPointwiseRightKan P F := by
    change IsPointwiseRightKanExtension P ((fullSubcategory B P).ι ≫
      (functionSpaceVertexEquiv B C).symm (functionSpaceVertexEquiv B C F))
      ((functionSpaceVertexEquiv B C).symm (functionSpaceVertexEquiv B C F)) ↔ _
    rw [Equiv.symm_apply_apply, isPointwiseRightKanExtension_iff]
    exact and_iff_right rfl
  have hLE : fullSubcategory _ L ≤ E := by
    intro n x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv B C).surjective (((ihom B).obj C).map v.op x)
    have h := hx v
    rw [← hF] at h ⊢
    exact (hE F).2 ((hL F).1 h).1
  let eA : (ihom A).obj C ≅ (ihom (fullSubcategory B P : SSet.{u})).obj C :=
    { hom := (pre e.inv).app C
      inv := (pre e.hom).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl }
  have hMZ : Subcomplex.range ((fullSubcategory _ M).ι ≫ eA.hom) ≤ Z := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨F₀, hF₀⟩ := (functionSpaceVertexEquiv A C).surjective x.1
    have hx := (mem_fullSubcategory_obj_zero M x.1).1 x.2
    rw [← hF₀] at hx
    change HasRelativeCommaLimits P ((functionSpaceVertexEquiv _ C).symm
      (((pre e.inv).app C).app (op ⦋0⦌) x.1)) (terminal.from C) (terminal.from B)
    rw [← hF₀, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    intro b
    obtain ⟨q, hq, hlim⟩ := hM F₀ hx b
    exact ⟨q, hq, terminal.hom_ext _ _, (isRelativeLimitDiagram_terminal_iff q).2 hlim⟩
  have : Mono (Z.ι ≫ eA.symm.hom) := mono_comp _ _
  refine trivialKanFibrations_of_subcomplexes (r := (pre i).app C) (j := E.ι)
    (d := Z.ι ≫ eA.symm.hom) (a := Subcomplex.homOfLE hLE) (m := Subcomplex.lift _ hMZ)
    (trivialKanFibrations_pointwiseRightRestriction B P C) ?_ (Subcomplex.homOfLE_ι _) ?_
    (fun n z hz ↦ ?_) hs
  · rw [pointwiseRightRestriction_ι_assoc]
    change E.ι ≫ (pre (fullSubcategory B P).ι).app C ≫ (pre e.hom).app C = _
    rw [← he, pre_map, NatTrans.comp_app]
  · rw [Subcomplex.lift_ι_assoc, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
  · obtain ⟨d⟩ := n
    have hzE := (mem_fullSubcategory_obj _ _).1 z.2
    refine (mem_fullSubcategory_obj _ _).2 fun v ↦ ?_
    have hz' := (mem_fullSubcategory_obj _ _).1 hz v
    rw [pre_map_apply] at hz'
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv B C).surjective
      (((ihom B).obj C).map v.op (E.ι.app (op d) z))
    have hzE' : pointwiseRightExtensionObjects B P C (HomotopyCategory.mk
      (((ihom B).obj C).map v.op (E.ι.app (op d) z))) := hzE v
    rw [← hF, Equiv.symm_apply_apply] at hz'
    rw [← hF] at hzE' ⊢
    exact (hL F).2 ⟨(hE F).1 hzE', hz'⟩

end HigherToposTheory
