module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter7.FunctorFilteredColimits

import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter7.SheafLimits

/-!
# Filtered colimits of spaces and of truncated spaces are left exact

[HTT Example 7.3.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787) has two parts.

* Filtered colimits are left exact in the quasicategory `𝒮` of spaces
  (`hasLeftExactFilteredColimits_spaces`), by Proposition 5.3.3.3. For each small filtered `I` the
  left exact functor is `spaceColimitFunctor I`
  (`colimitFunctorFromSection_spacesLeftExactColimit`).
* Filtered colimits are left exact in `τ≤k 𝒮` for each `k`
  (`hasLeftExactFilteredColimits_truncatedSpaces`), because `τ≤k 𝒮 ⊆ 𝒮` is closed under filtered
  colimits and finite limits.

The second part only uses that `𝒮` has finite limits and left exact filtered colimits.

* `LeftExactColimit.exists_fullSubcategory`: a full subcategory closed under colimits of shape `I`
  and under finite limits inherits left exact colimits of shape `I`.
* `LeftExactColimit.isTruncatedObject_colimitConeApex`: if colimits of shape `I` are left exact,
  then a colimit of shape `I` of `k`-truncated objects is `k`-truncated. Such a diagram is a
  `k`-truncated object of `Fun(I, C)`, and left exact functors preserve `k`-truncated objects.

The quasicategory `𝒮 = spaces.{u}` lies in the universe `u + 1`, and so do the index categories;
those are assumed to be `u`-small.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace FunctorFilteredColimits

/-! ### Spaces -/

/-- The colimit functor of a small filtered index in spaces is left exact. -/
def spacesLeftExactColimit (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] (hI : IsFiltered I) :
    LeftExactColimit I spaces.{u} where
  chooseCone := spaceColimitDiagramSection I
  restrict_chooseCone := spaceColimitDiagramSection_restriction I
  leftExact := by
    let : (functorSimplicialSet I spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    rw [colimitFunctorFromSection_spaceColimitDiagramSection]
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteLimits_functor I _ admitsFiniteColimits_op_spaces) _).2 fun K _ q hq ↦ ?_
    have hI' : IsKappaFiltered I Cardinal.aleph0.{u} := by
      have h := isKappaFiltered_lift_iff.{u + 1, u, u + 1} I Cardinal.aleph0.{u}
      rw [Cardinal.lift_aleph0] at h
      exact h.1 hI
    exact hI'.isLimitDiagram_spaceColimitFunctor (hasCardinalLT_of_finite _ _ le_rfl) q hq

/-- The left exact functor in `spacesLeftExactColimit` is the colimit functor of Proposition
5.3.3.3. -/
theorem colimitFunctorFromSection_spacesLeftExactColimit (I : SSet.{u + 1})
    [FunctorToTypes.Small.{u} I] (hI : IsFiltered I) :
    colimitFunctorFromSection (spacesLeftExactColimit I hI).chooseCone = spaceColimitFunctor I :=
  colimitFunctorFromSection_spaceColimitDiagramSection I

/-- **HTT Example 7.3.4.4, spaces.** Filtered colimits are left exact in the quasicategory of
spaces. -/
theorem hasLeftExactFilteredColimits_spaces :
    HasLeftExactFilteredColimits.{u + 1, u} spaces.{u} :=
  fun I _ hI ↦ ⟨spacesLeftExactColimit I hI⟩

/-! ### Full subcategories closed under colimits and finite limits -/

section FullSubcategory

variable {I C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)

/-- If a full subcategory is closed under finite limits, then a finite diagram in it has a limit
cone which is also a limit cone in the ambient quasicategory. -/
private theorem exists_limitDiagram_fullSubcategory (hC : AdmitsFiniteColimits C.op)
    {K : SSet.{u}} [K.Finite]
    (hP : ∀ q : simplicialLeftCone K ⟶ C, IsLimitDiagram q →
      (∀ x : K _⦋0⦌, P (SSet.HomotopyCategory.mk
        ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) x))) →
      P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q))))
    (p : K ⟶ (fullSubcategory C P : SSet.{u})) :
    ∃ r : simplicialLeftCone K ⟶ (fullSubcategory C P : SSet.{u}),
      simplicialLeftConeDiagram.app K ≫ r = p ∧ IsLimitDiagram r ∧
        IsLimitDiagram (r ≫ (fullSubcategory C P).ι) := by
  let i := (fullSubcategory C P).ι
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K (p ≫ i)
  let q : simplicialLeftCone K ⟶ C := (simplicialOvercategoryVertexEquiv (p ≫ i) c).val
  have hb : simplicialLeftConeDiagram.app K ≫ q = p ≫ i :=
    (simplicialOvercategoryVertexEquiv (p ≫ i) c).property
  have hq : IsLimitDiagram q := (isInfinityLimit_iff_isLimitDiagram (p ≫ i) c).1 hc
  have hbase (x : K _⦋0⦌) : P (SSet.HomotopyCategory.mk
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) := by
    rw [hb]
    exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) x).property
  have hrange : Subcomplex.range q ≤ fullSubcategory C P := by
    apply simplicialJoin_range_le_fullSubcategory
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact hP q hq hbase
    · exact range_le_fullSubcategory_of_vertices _ _ hbase
  let r : simplicialLeftCone K ⟶ (fullSubcategory C P : SSet.{u}) := Subcomplex.lift q hrange
  have hr : r ≫ i = q := Subcomplex.lift_ι q hrange
  have hri : IsLimitDiagram (r ≫ i) := hr.symm ▸ hq
  refine ⟨r, ?_, isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) r hri, hri⟩
  apply (cancel_mono i).1
  rw [Category.assoc, hr, hb]

set_option backward.isDefEq.respectTransparency false in
/-- Let colimits of shape `I` in `C` be left exact, where `C` has finite limits. If a full
subcategory of `C` is closed under colimits of shape `I` and under finite limits, then colimits
of shape `I` in it are left exact, and they are computed in `C`. -/
theorem LeftExactColimit.exists_fullSubcategory (L : LeftExactColimit I C)
    (hC : AdmitsFiniteColimits C.op)
    (hcolim : ∀ q : simplicialRightCone I ⟶ C, IsColimitDiagram q →
      (∀ x : I _⦋0⦌, P (SSet.HomotopyCategory.mk
        ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) x))) →
      P (SSet.HomotopyCategory.mk (colimitConeApex q)))
    (hlim : ∀ (K : SSet.{u}) [K.Finite] (q : simplicialLeftCone K ⟶ C), IsLimitDiagram q →
      (∀ x : K _⦋0⦌, P (SSet.HomotopyCategory.mk
        ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) x))) →
      P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)))) :
    ∃ M : LeftExactColimit I (fullSubcategory C P : SSet.{u}),
      colimitFunctorFromSection M.chooseCone ≫ (fullSubcategory C P).ι =
        (ihom I).map (fullSubcategory C P).ι ≫ colimitFunctorFromSection L.chooseCone := by
  let D : SSet.{u} := fullSubcategory C P
  let i : D ⟶ C := (fullSubcategory C P).ι
  let J := simplicialRightCone I
  let j : I ⟶ J := simplicialJoinInl I (Δ[0] : SSet.{u})
  let g : (ihom I).obj D ⟶ (ihom J).obj C :=
    (ihom I).map i ≫ L.chooseCone ≫ (colimitDiagrams I C).ι
  let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
  let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory I C
  have hg : g ≫ (pre j).app C = (ihom I).map i := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, ← colimitDiagramRestriction_eq, L.restrict_chooseCone]
    exact Category.comp_id _
  have hgColimit (F : ((ihom I).obj D) _⦋0⦌) :
      IsColimitDiagram (functorSimplicialSetVertexEquiv J C (g.app (op ⦋0⦌) F)) :=
    (mem_colimitDiagrams_vertex _).1
      (L.chooseCone.app (op ⦋0⦌) (((ihom I).map i).app (op ⦋0⦌) F)).property
  have hgBase (F : ((ihom I).obj D) _⦋0⦌) :
      j ≫ functorSimplicialSetVertexEquiv J C (g.app (op ⦋0⦌) F) =
        functorSimplicialSetVertexEquiv I D F ≫ i := by
    have h := (functionSpaceVertexEquiv J C).apply_symm_apply (g.app (op ⦋0⦌) F)
    rw [← vertexEquiv_post, ← hg, diagramVertexEquiv_eq, diagramVertexEquiv_eq]
    apply (functionSpaceVertexEquiv I C).injective
    rw [← functionSpaceVertexEquiv_pre, h, Equiv.apply_symm_apply]
    rfl
  have hrange : Subcomplex.range (uncurry g) ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨x, F⟩
    have hx : (uncurry g).app (op ⦋0⦌) (x, F) =
        (functorSimplicialSetVertexEquiv J C (g.app (op ⦋0⦌) F)).app (op ⦋0⦌) x := by
      rw [diagramVertexEquiv_eq, ← evalAtVertex_app_zero]
      change _ = (g ≫ evalAtVertex x C).app (op ⦋0⦌) F
      rw [comp_evalAtVertex]
      exact congrArg (fun z ↦ (uncurry g).app (op ⦋0⦌) (z, F)) (const_app_vertex x F).symm
    rw [hx]
    let q := functorSimplicialSetVertexEquiv J C (g.app (op ⦋0⦌) F)
    have hbase (y : I _⦋0⦌) : P (SSet.HomotopyCategory.mk ((j ≫ q).app (op ⦋0⦌) y)) := by
      dsimp only [q]
      rw [hgBase]
      exact (mem_fullSubcategory_obj_zero _ _).1
        ((functorSimplicialSetVertexEquiv I D F).app (op ⦋0⦌) y).property
    have hq : Subcomplex.range q ≤ fullSubcategory C P := by
      apply simplicialJoin_range_le_fullSubcategory
      · exact range_le_fullSubcategory_of_vertices _ _ hbase
      · apply range_le_fullSubcategory_of_vertices
        intro y
        obtain rfl : y = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
          stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
        exact hcolim q (hgColimit F) hbase
    exact (mem_fullSubcategory_obj_zero _ _).1 (hq _ ⟨x, rfl⟩)
  let gamma : (ihom I).obj D ⟶ (ihom J).obj D := curry (Subcomplex.lift (uncurry g) hrange)
  have hgamma : gamma ≫ (ihom J).map i = g := by
    rw [← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]
  have hColimit : Subcomplex.range gamma ≤ colimitDiagrams I D := by
    apply range_le_fullSubcategory_of_vertices
    intro F
    change IsColimitDiagram (functorSimplicialSetVertexEquiv J D (gamma.app (op ⦋0⦌) F))
    apply isColimitDiagram_of_fullSubcategory P
    refine (congrArg (fun f : J ⟶ C ↦ IsColimitDiagram f) ?_).mpr (hgColimit F)
    rw [← hgamma]
    exact (vertexEquiv_post (gamma.app (op ⦋0⦌) F) i).symm
  let choice := Subcomplex.lift gamma hColimit
  have hi : Mono ((ihom I).map i) := inferInstance
  have hApex : colimitFunctorFromSection choice ≫ i =
      (ihom I).map i ≫ colimitFunctorFromSection L.chooseCone := by
    rw [colimitFunctor_eq_apex, colimitFunctor_eq_apex, ← Category.assoc choice,
      Subcomplex.lift_ι, Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, hgamma]
    simp only [g, Category.assoc]
  have hDlim {K : SSet.{u}} [K.Finite] (p : K ⟶ D) :=
    exists_limitDiagram_fullSubcategory P hC (hlim K) p
  have hD : AdmitsFiniteColimits D.op := by
    refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
    obtain ⟨r, hr, hrlim, -⟩ := hDlim p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩, ?_⟩
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  refine ⟨⟨choice, ?_, ?_⟩, hApex⟩
  · rw [colimitDiagramRestriction_eq, ← Category.assoc, Subcomplex.lift_ι]
    apply hi.right_cancellation
    refine Eq.trans ?_ (Category.id_comp _).symm
    rw [Category.assoc]
    change gamma ≫ (ihom J).map i ≫ (pre j).app C = _
    rw [← Category.assoc, hgamma, hg]
  · refine (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteLimits_functor I D hD) _).2 fun K _ q hq ↦ ?_
    apply isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P)
    rw [Category.assoc]
    change IsLimitDiagram (q ≫ colimitFunctorFromSection choice ≫ i)
    rw [hApex, ← Category.assoc]
    apply IsLeftExact.isLimitDiagram_postcomp L.leftExact inferInstance
    apply limitDiagram_of_pointwise
    intro x
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    have hx := (isFiniteLimitDiagram_functor_iff hD q).1 hq x
    obtain ⟨r, hr, hrlim, hrC⟩ :=
      hDlim (K := K) (simplicialLeftConeDiagram.app K ≫ q ≫ evalAtVertex x D)
    exact isLimitDiagram_comp_of_base_eq i hr.symm hx hrlim hrC

end FullSubcategory

/-! ### Truncated objects -/

section Truncated

variable {I C : SSet.{u}} [C.Quasicategory]

/-- If colimits of shape `I` are left exact, then a colimit of `k`-truncated objects of shape `I`
is `k`-truncated. -/
theorem LeftExactColimit.isTruncatedObject_colimitConeApex (L : LeftExactColimit I C)
    (hC : AdmitsFiniteColimits C.op) {k : ℤ} {q : simplicialRightCone I ⟶ C}
    (hq : IsColimitDiagram q)
    (h : ∀ x : I _⦋0⦌, IsTruncatedObject k
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) x)) :
    IsTruncatedObject k (colimitConeApex q) := by
  let : (functorSimplicialSet I C).Quasicategory := functorSimplicialSet_quasicategory I C
  let F := functionSpaceVertexEquiv I C (simplicialRightConeDiagram.app I ≫ q)
  have hF := L.leftExact.isTruncatedObject_map (fun K hK p ↦
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 (admitsFiniteLimits_functor I C hC) K p)
    k (isTruncatedObject_functionSpaceVertexEquiv _ h)
  obtain ⟨hbase, hcolim, hapex⟩ := colimitFunctorFromSection_vertex L.restrict_chooseCone F
  rw [hapex] at hF
  rw [diagramVertexEquiv_eq F, Equiv.symm_apply_apply] at hbase
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base hq hcolim hbase.symm
  exact (isTruncatedObject_iff_of_iso e k).2 hF

/-- If colimits of shape `I` in `C` are left exact, where `C` has finite limits, then so are
colimits of shape `I` in the full subcategory of `k`-truncated objects, and they are computed in
`C`. -/
theorem LeftExactColimit.exists_truncatedObjects (L : LeftExactColimit I C)
    (hC : AdmitsFiniteColimits C.op) (k : ℤ) :
    ∃ M : LeftExactColimit I (truncatedObjects k C : SSet.{u}),
      colimitFunctorFromSection M.chooseCone ≫ (truncatedObjects k C).ι =
        (ihom I).map (truncatedObjects k C).ι ≫ colimitFunctorFromSection L.chooseCone :=
  L.exists_fullSubcategory (truncatedObjectProperty k C) hC
    (fun _ hq h ↦ L.isTruncatedObject_colimitConeApex hC hq h)
    (fun _ _ _ hq h ↦ hq.isTruncatedObject h)

/-- If filtered colimits in `C` are left exact, where `C` has finite limits, then so are filtered
colimits in the full subcategory `τ≤k C` of `k`-truncated objects. -/
theorem hasLeftExactFilteredColimits_truncatedObjects (hC : AdmitsFiniteColimits C.op)
    (h : HasLeftExactFilteredColimits.{u, v} C) (k : ℤ) :
    HasLeftExactFilteredColimits.{u, v} (truncatedObjects k C : SSet.{u}) := by
  intro I _ hI
  obtain ⟨L⟩ := h I hI
  obtain ⟨M, _⟩ := L.exists_truncatedObjects hC k
  exact ⟨M⟩

/-- **HTT Example 7.3.4.4, truncated spaces.** Filtered colimits are left exact in the
quasicategory `τ≤k 𝒮` of `k`-truncated spaces. -/
theorem hasLeftExactFilteredColimits_truncatedSpaces (k : ℤ) :
    HasLeftExactFilteredColimits.{u + 1, u} (truncatedObjects k spaces.{u} : SSet.{u + 1}) :=
  hasLeftExactFilteredColimits_truncatedObjects admitsFiniteColimits_op_spaces
    hasLeftExactFilteredColimits_spaces k

end Truncated

end FunctorFilteredColimits

end

end HigherToposTheory
