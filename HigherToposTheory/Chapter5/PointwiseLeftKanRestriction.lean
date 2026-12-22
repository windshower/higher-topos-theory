module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction

import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Restriction of left Kan extensions is a trivial Kan fibration

Let `B` and `C` be quasicategories and `A` a full subcategory of `B`. By
[HTT Proposition 4.3.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=302) a functor on `A`
has an essentially unique left Kan extension to `B`, if the necessary colimits exist. The Book
proves this for functors over a base. Here we state it for full subcategories of the functor
quasicategories `Fun(B, C)` and `Fun(A, C)`, with a condition on the restriction to `A`:

Let `M` be a full subcategory of `Fun(A, C)` and `L` the full subcategory of `Fun(B, C)` of all left
Kan extensions of functors in `M`. If the functors in `M` have left Kan extensions, then the
restriction `L ⟶ M` is a trivial Kan fibration.

## Main results

- `trivialKanFibrations_of_subcomplexes`: the restriction of a trivial Kan fibration to a
  simplicial subset which is the inverse image of a simplicial subset of the target.
- `trivialKanFibrations_restriction_of_isPointwiseLeftKan`: the statement above.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Trivial Kan fibrations between simplicial subsets.** Let `t : E ⟶ Z` be a trivial Kan
fibration which is compatible with a map `r : X ⟶ Y`, by maps `j : E ⟶ X` and `d : Z ⟶ Y`, where `d`
is a monomorphism. Let `L` and `M` be simplicial subsets of `X` and `Y` which are contained in `E`
and `Z`. If `L` contains all simplices of `E` that `r` maps to `M`, then the map `s : L ⟶ M` given
by `r` is a trivial Kan fibration. -/
theorem trivialKanFibrations_of_subcomplexes {X Y E Z : SSet.{u}} {r : X ⟶ Y} {t : E ⟶ Z}
    {j : E ⟶ X} {d : Z ⟶ Y} [Mono d] (ht : trivialKanFibrations t) (hd : t ≫ d = j ≫ r)
    {L : X.Subcomplex} {M : Y.Subcomplex} {a : (L : SSet.{u}) ⟶ E} {m : (M : SSet.{u}) ⟶ Z}
    (ha : a ≫ j = L.ι) (hm : m ≫ d = M.ι)
    (hL : ∀ (n : SimplexCategoryᵒᵖ) (z : E.obj n),
      r.app n (j.app n z) ∈ M.obj n → j.app n z ∈ L.obj n)
    {s : (L : SSet.{u}) ⟶ (M : SSet.{u})} (hs : s ≫ M.ι = L.ι ≫ r) : trivialKanFibrations s := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht ⊢
  intro K K' k hk
  have := ht k hk
  refine ⟨fun {f g} sq ↦ ?_⟩
  -- Lift in `E`. The lift lies in `L`, because `r` maps it to `M`.
  have hsq : (f ≫ a) ≫ t = k ≫ g ≫ m := by
    rw [← cancel_mono d]
    simp only [Category.assoc, hm, hd]
    rw [reassoc_of% ha, ← hs, reassoc_of% sq.w]
  let l := (CommSq.mk hsq).lift
  have hl₁ : k ≫ l = f ≫ a := (CommSq.mk hsq).fac_left
  have hl₂ : l ≫ t = g ≫ m := (CommSq.mk hsq).fac_right
  have hl₃ : l ≫ j ≫ r = g ≫ M.ι := by rw [← hd, reassoc_of% hl₂, hm]
  have hrange : Subcomplex.range (l ≫ j) ≤ L := by
    rintro n _ ⟨x, rfl⟩
    refine hL n (l.app n x) ?_
    have h := ConcreteCategory.congr_hom (congr_app hl₃ n) x
    exact (show r.app n (j.app n (l.app n x)) = (g.app n x).1 from h) ▸ (g.app n x).2
  refine ⟨⟨⟨Subcomplex.lift (l ≫ j) hrange, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono L.ι, Category.assoc, Subcomplex.lift_ι, reassoc_of% hl₁, ha]
  · rw [← cancel_mono M.ι, Category.assoc, hs, Subcomplex.lift_ι_assoc, Category.assoc, hl₃]

section LeftKan

variable {A B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]

/-- **HTT Proposition 4.3.2.15 for functor quasicategories.** Let `A` be identified with the full
subcategory of a quasicategory `B` on `P`, by an isomorphism `e` which is compatible with a map
`i : A ⟶ B`. Let `M` be a full subcategory of `Fun(A, C)` such that every functor `F₀` in `M` has
the colimits that compute its pointwise left Kan extension, and let `L` be the full subcategory of
`Fun(B, C)` of all functors which are pointwise left Kan extensions from `A` and whose restriction
to `A` lies in `M`. Then the restriction `L ⟶ M` is a trivial Kan fibration. -/
theorem trivialKanFibrations_restriction_of_isPointwiseLeftKan
    {P : ObjectProperty B.HomotopyCategory} (e : A ≅ (fullSubcategory B P : SSet.{u})) {i : A ⟶ B}
    (he : e.hom ≫ (fullSubcategory B P).ι = i)
    {L : ObjectProperty ((ihom B).obj C).HomotopyCategory}
    {M : ObjectProperty ((ihom A).obj C).HomotopyCategory}
    (hL : ∀ F : B ⟶ C, L (HomotopyCategory.mk (functionSpaceVertexEquiv B C F)) ↔
      FullInclusionKanExtension.IsPointwiseLeftKan P F ∧
        M (HomotopyCategory.mk (functionSpaceVertexEquiv A C (i ≫ F))))
    (hM : ∀ F₀ : A ⟶ C, M (HomotopyCategory.mk (functionSpaceVertexEquiv A C F₀)) →
      ∀ x : B _⦋0⦌, ∃ q : simplicialJoin (commaLink P x) (Δ[0] : SSet.{u}) ⟶ C,
        simplicialJoinInl _ _ ≫ q =
          linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ e.inv ≫ F₀ ∧
        IsColimitDiagram q)
    {s : (fullSubcategory _ L : SSet.{u}) ⟶ (fullSubcategory _ M : SSet.{u})}
    (hs : s ≫ (fullSubcategory _ M).ι = (fullSubcategory _ L).ι ≫ (pre i).app C) :
    trivialKanFibrations s := by
  let p := terminal.from C
  let G := terminal.from B
  let ι := (fullSubcategory B P).ι
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp : SSet.categoricalFibrations p :=
    (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
  -- The strict sections over the terminal object are the functor quasicategories.
  let eB := FullInclusionKanExtension.terminalSectionSpaceIso (D := C) G
  let eS := FullInclusionKanExtension.terminalSectionSpaceIso (D := C) (ι ≫ G)
  have hres : sectionSpaceRestriction ι p G ≫ eS.hom = eB.hom ≫ (pre ι).app C :=
    FullInclusionKanExtension.terminalSectionSpaceIso_restriction ι G
  have hB (y : (sectionSpace p G) _⦋0⦌) : eB.hom.app (op ⦋0⦌) y =
      functionSpaceVertexEquiv B C (strictSectionVertexEquiv p G y).val :=
    (strictSectionVertex_projection p G y).symm
  have hS (y : (sectionSpace p (ι ≫ G)) _⦋0⦌) : eS.hom.app (op ⦋0⦌) y =
      functionSpaceVertexEquiv _ C (strictSectionVertexEquiv p (ι ≫ G) y).val :=
    (strictSectionVertex_projection p (ι ≫ G) y).symm
  let E := pointwiseExtensions P p G
  let Z := commaColimitDiagrams P p G
  -- A vertex of the function space is a left Kan extension if the strict section is one.
  have hE (y : (sectionSpace p G) _⦋0⦌) : y ∈ E.obj (op ⦋0⦌) ↔
      FullInclusionKanExtension.IsPointwiseLeftKan P (strictSectionVertexEquiv p G y).val := by
    rw [mem_pointwiseExtensions_vertex]
    exact ⟨fun h x ↦ (FullInclusionKanExtension.absolute_iff_relative _).1 (h.pointwise x),
      fun h ↦ ⟨rfl, (strictSectionVertexEquiv p G y).property,
        fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).2 (h x)⟩⟩
  have hLE : Subcomplex.range ((fullSubcategory _ L).ι ≫ eB.inv) ≤ E := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    refine (mem_fullSubcategory_obj_zero _ _).1 ((hE _).2 ?_)
    have hx := (mem_fullSubcategory_obj_zero L x.1).1 x.2
    have hv : functionSpaceVertexEquiv B C
        (strictSectionVertexEquiv p G (eB.inv.app (op ⦋0⦌) x.1)).val = x.1 := by
      rw [← hB, Iso.inv_hom_id_app_apply]
    rw [← hv] at hx
    exact ((hL _).1 hx).1
  let eA : (ihom A).obj C ≅ (ihom (fullSubcategory B P : SSet.{u})).obj C :=
    { hom := (pre e.inv).app C
      inv := (pre e.hom).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl }
  have hMZ : Subcomplex.range ((fullSubcategory _ M).ι ≫ eA.hom ≫ eS.inv) ≤ Z := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    refine (mem_fullSubcategory_obj_zero _ _).1 ((mem_commaColimitDiagrams_vertex P p G _).2 ?_)
    obtain ⟨F₀, hF₀⟩ := (functionSpaceVertexEquiv A C).surjective x.1
    have hx := (mem_fullSubcategory_obj_zero M x.1).1 x.2
    rw [← hF₀] at hx
    have hv : (strictSectionVertexEquiv p (ι ≫ G)
        (eS.inv.app (op ⦋0⦌) (eA.hom.app (op ⦋0⦌) x.1))).val = e.inv ≫ F₀ := by
      apply (functionSpaceVertexEquiv _ C).injective
      rw [← hS, Iso.inv_hom_id_app_apply, ← hF₀]
      exact functionSpaceVertexEquiv_pre _ _
    change HasRelativeCommaColimits P (strictSectionVertexEquiv p (ι ≫ G)
        (eS.inv.app (op ⦋0⦌) (eA.hom.app (op ⦋0⦌) x.1))).val p G
    rw [hv]
    intro b
    obtain ⟨q, hq, hcolim⟩ := hM F₀ hx b
    exact ⟨q, hq, terminalIsTerminal.hom_ext _ _,
      (FullInclusionKanExtension.absolute_iff_relative q).2 hcolim⟩
  let eZ := eS ≪≫ eA.symm
  have heZ : eZ.hom = eS.hom ≫ eA.inv := rfl
  have : Mono (Z.ι ≫ eZ.hom) := mono_comp _ _
  refine trivialKanFibrations_of_subcomplexes (r := (pre i).app C) (j := E.ι ≫ eB.hom)
    (d := Z.ι ≫ eZ.hom) (a := Subcomplex.lift _ hLE) (m := Subcomplex.lift _ hMZ)
    (trivialKanFibrations_pointwiseRestriction P p G hp) ?_ ?_ ?_ (fun n z hz ↦ ?_) hs
  · rw [heZ, pointwiseRestriction_ι_assoc, reassoc_of% hres, Category.assoc]
    rw [← he, pre_map, NatTrans.comp_app]
  · rw [Subcomplex.lift_ι_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [heZ, Subcomplex.lift_ι_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  · -- Membership in `L` is a condition on the vertices.
    rw [mem_fullSubcategory_obj] at hz ⊢
    intro v
    let y := (E : SSet.{u}).map v.op z
    have hy : ((ihom B).obj C).map v.op ((E.ι ≫ eB.hom).app n z) =
        functionSpaceVertexEquiv B C (strictSectionVertexEquiv p G y.1).val := by
      rw [← hB]
      exact (ConcreteCategory.congr_hom ((E.ι ≫ eB.hom).naturality v.op) z).symm
    have hz' := hz v
    have hy' : ((ihom A).obj C).map v.op (((pre i).app C).app n ((E.ι ≫ eB.hom).app n z)) =
        functionSpaceVertexEquiv A C (i ≫ (strictSectionVertexEquiv p G y.1).val) := by
      rw [← functionSpaceVertexEquiv_pre, ← hy]
      exact (ConcreteCategory.congr_hom (((pre i).app C).naturality v.op) _).symm
    rw [hy'] at hz'
    rw [hy]
    exact (hL _).2 ⟨(hE y.1).1 y.2, hz'⟩

end LeftKan

end HigherToposTheory
