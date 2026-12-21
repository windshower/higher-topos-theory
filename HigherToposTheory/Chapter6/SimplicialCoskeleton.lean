module

public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction

import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all LeanFormalizations.Quasicategories.NerveJoin
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import HigherToposTheory.Chapter4.FullSubcategoryFactorization

/-!
# The simplicial coskeleton

[HTT 6.5.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=693),
April 9, 2017, printed p. 675. The truncated simplex category is the full
subcategory on the stated degrees. The right adjoint to restriction gives
pointwise right Kan extensions and defines the coskeleton.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace SimplicialCoskeleton

/-- The literal objects of the truncated ordinary simplex category, in the same
universe as the Book's raised simplex category. The bottom cutoff selects none. -/
@[expose] def degreeAtMost (n : WithBot ℕ) : ObjectProperty (AsSmall.{u} SimplexCategory) :=
  fun a ↦ ((AsSmall.down.obj a).len : WithBot ℕ) ≤ n

abbrev simplexBound (n : WithBot ℕ) :
    ObjectProperty (simplexCategoryNerve.{u}).HomotopyCategory :=
  fun a ↦ degreeAtMost n (nerveEquiv (HomotopyCategory.objEquiv a))

/-- The corresponding object property on the original opposite simplex nerve. -/
@[expose] def diagramDegreeAtMost (n : WithBot ℕ) :
    ObjectProperty (simplexCategoryNerve.{u}).op.HomotopyCategory :=
  PointwiseKanExtension.oppositeObjectProperty (simplexBound n)

/-- The actual truncated index of an ordinary simplicial diagram. -/
abbrev truncatedIndex (n : WithBot ℕ) : SSet.{u} :=
  fullSubcategory (simplexCategoryNerve.{u}).op (diagramDegreeAtMost n)

/-- The inclusion used to restrict a simplicial diagram. -/
abbrev inclusion (n : WithBot ℕ) : truncatedIndex.{u} n ⟶ (simplexCategoryNerve.{u}).op :=
  (fullSubcategory _ (diagramDegreeAtMost n)).ι

private theorem range_degreeAtMost (n : WithBot ℕ) :
    Subcomplex.range (nerveMap (degreeAtMost.{u} n).ι) =
      fullSubcategory simplexCategoryNerve.{u} (simplexBound n) := by
  apply le_antisymm
  · apply range_le_fullSubcategory_of_vertices
    intro x
    exact (x.obj 0).property
  · rintro ⟨⟨k⟩⟩ x hx
    change ∃ y : (nerve (degreeAtMost.{u} n).FullSubcategory) _⦋k⦌,
      (nerveMap (degreeAtMost.{u} n).ι).app (op ⦋k⦌) y = x
    have h (j : Fin (k + 1)) : ∃ a : (degreeAtMost.{u} n).FullSubcategory,
        (degreeAtMost n).ι.obj a = x.obj j :=
      ⟨⟨x.obj j, hx (SimplexCategory.const ⦋0⦌ ⦋k⦌ j)⟩, rfl⟩
    exact LeanFormalizations.Quasicategories.lift_chain (degreeAtMost n).ι x h

private def ordinaryIndexIso (n : WithBot ℕ) :
    nerve (degreeAtMost.{u} n).FullSubcategory ≅
      (fullSubcategory simplexCategoryNerve.{u} (simplexBound n) : SSet.{u}) := by
  let i := nerveMap (degreeAtMost.{u} n).ι
  have : Mono i := LeanFormalizations.Quasicategories.nerveMap_mono_of_injective _
    (fun a b h ↦ by cases a; cases b; cases h; rfl)
  exact asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso (range_degreeAtMost n)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryIndexIso_inclusion (n : WithBot ℕ) :
    (ordinaryIndexIso n).hom ≫ (fullSubcategory simplexCategoryNerve.{u} (simplexBound n)).ι =
      nerveMap (degreeAtMost.{u} n).ι := by
  unfold ordinaryIndexIso
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

/-- The index is the opposite nerve of the original truncated ordinary
simplex category. -/
def truncatedIndexIso (n : WithBot ℕ) :
    (nerve (degreeAtMost.{u} n).FullSubcategory).op ≅ truncatedIndex.{u} n :=
  opFunctor.mapIso (ordinaryIndexIso n) ≪≫
    PointwiseKanExtension.fullSubcategoryOppositeIso (simplexBound n)

set_option backward.isDefEq.respectTransparency false in
/-- The nerve comparison recovers the original inclusion. -/
@[reassoc]
theorem truncatedIndexIso_inclusion (n : WithBot ℕ) :
    (truncatedIndexIso n).hom ≫ inclusion n = opFunctor.map (nerveMap (degreeAtMost.{u} n).ι) := by
  unfold truncatedIndexIso inclusion diagramDegreeAtMost
  rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι,
    ← Functor.map_comp, ordinaryIndexIso_inclusion]

/-- Only countable limits of simplicial diagrams are needed for the right
adjoint. -/
@[expose] def AdmitsCountableLimits (X : SSet.{u}) : Prop :=
  ∀ {K : SSet.{u}}, IsKappaSmall K (Cardinal.aleph.{u} 1) → ∀ d : K ⟶ X,
    ∃ c : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c

private theorem countablySmall_op {K : SSet.{u}} (hK : IsKappaSmall K (Cardinal.aleph.{u} 1)) :
    IsKappaSmall K.op (Cardinal.aleph.{u} 1) := by
  let : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  apply isKappaSmall_of_degree Cardinal.aleph0_lt_aleph_one
  intro d
  exact (hasCardinalLT_degree_of_isKappaSmall hK d).of_injective SSet.opObjEquiv
    SSet.opObjEquiv.injective

private theorem admitsCountableColimits_op {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) : AugmentedParallelPair.AdmitsCountableColimits X.op := by
  let : X.op.Quasicategory := quasicategory_op
  have h := (hasKappaSmallLimits_iff_op_hasKappaSmallColimits X (Cardinal.aleph.{u} 1)).1
    (fun {K} hK d ↦ by
      obtain ⟨c, hc, hlim⟩ := hX hK d
      exact ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨c, hc⟩,
        (isInfinityLimit_iff_isLimitDiagram _ _).2 (by
          rwa [Equiv.apply_symm_apply])⟩)
  intro K hK d
  obtain ⟨c, hc⟩ := h hK d
  exact ⟨(simplicialUndercategoryVertexEquiv d c).val,
    (simplicialUndercategoryVertexEquiv d c).property,
    (isInfinityColimit_iff_isColimitDiagram _ _).1 hc⟩

open PointwiseKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso terminalSectionSpaceIso_restriction)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_leftSection {B D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (hB : IsKappaSmall B (Cardinal.aleph.{u} 1))
    (hD : AugmentedParallelPair.AdmitsCountableColimits D) :
    let A := (fullSubcategory B P : SSet.{u})
    let i := (fullSubcategory B P).ι
    let r := (pre i).app D
    ∃ L : (ihom A).obj D ⟶ (ihom B).obj D,
      IsQuasicategoryLeftAdjoint L r ∧ L ≫ r = 𝟙 _ ∧
      ∀ v : ((ihom A).obj D) _⦋0⦌,
        let F := (functionSpaceVertexEquiv B D).symm (L.app (op ⦋0⦌) v)
        IsPointwiseRelativeLeftKanExtension P (i ≫ F) (terminal.from D) (terminal.from B) F := by
  let A := (fullSubcategory B P : SSet.{u})
  let i := (fullSubcategory B P).ι
  let r := (pre i).app D
  let p := terminal.from D
  let G := terminal.from B
  let T := (⊤_ SSet.{u})
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration p := (quasicategory_iff_innerFibration D).1 inferInstance
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  obtain ⟨s, hAdj, hs, hImage⟩ := exists_pointwiseKanExtensionSection_leftAdjoint P p G hp
    (AugmentedParallelPair.hasPointwiseExtensions_of_countablySmall hB hD P)
  let eA := terminalSectionSpaceIso (D := D) (i ≫ G)
  let eB := terminalSectionSpaceIso (D := D) G
  let R := sectionSpaceRestriction i p G
  let L := eA.inv ≫ s ≫ eB.hom
  let : A.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory P
  let : ((ihom A).obj D).Quasicategory := HigherToposTheory.quasicategory_ihom A D
  let : ((ihom B).obj D).Quasicategory := HigherToposTheory.quasicategory_ihom B D
  have hRestriction : R ≫ eA.hom = eB.hom ≫ r :=
    terminalSectionSpaceIso_restriction i G
  have hComparison : eB.inv ≫ R = r ≫ eA.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hRestriction, Iso.inv_hom_id_assoc]
  refine ⟨L, hAdj.of_endpointIso eA.symm eB.symm (by simp [L]) hComparison, ?_, ?_⟩
  · change (eA.inv ≫ s ≫ eB.hom) ≫ r = 𝟙 _
    simp only [Category.assoc, ← hRestriction]
    rw [← Category.assoc s R, hs, Category.id_comp, Iso.inv_hom_id]
  · intro v
    let w := eA.inv.app (op ⦋0⦌) v
    let z := s.app (op ⦋0⦌) w
    have hZ : (mapHomotopyCategory s).essImage (HomotopyCategory.mk z) := by
      refine ⟨HomotopyCategory.mk w, ?_⟩
      rw [mapHomotopyCategory_obj_mk]
      exact ⟨Iso.refl _⟩
    rw [hImage] at hZ
    have hv := strictSectionVertex_projection p G z
    change functionSpaceVertexEquiv B D (strictSectionVertexEquiv p G z).val =
      eB.hom.app (op ⦋0⦌) z at hv
    have hF : (strictSectionVertexEquiv p G z).val =
        (functionSpaceVertexEquiv B D).symm (L.app (op ⦋0⦌) v) := by
      apply (functionSpaceVertexEquiv B D).injective
      rw [hv, Equiv.apply_symm_apply]
      rfl
    change IsPointwiseRelativeLeftKanExtension P (i ≫ (strictSectionVertexEquiv p G z).val)
      p G (strictSectionVertexEquiv p G z).val at hZ
    rwa [hF] at hZ

set_option backward.isDefEq.respectTransparency false in
private theorem functorOppositeIso_pre {A B : SSet.{u}} (i : A ⟶ B) (X : SSet.{u}) :
    (functorOppositeIso B X).hom ≫ (pre (opFunctor.map i)).app X.op =
      opFunctor.map ((pre i).app X) ≫ (functorOppositeIso A X).hom := by
  exact congrArg (fun η ↦ η.app X) (expComparison_whiskerLeft opFunctor i)

private theorem functionSpaceVertex_eq_curry {B X : SSet.{u}} (F : B ⟶ X) :
    functionSpaceVertexEquiv B X F = SSet.yonedaEquiv (curry (fst B Δ[0] ≫ F)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom, whiskerLeft_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem functorOppositeIso_vertex {B X : SSet.{u}} (F : B ⟶ X) :
    (functorOppositeIso B X).hom.app (op ⦋0⦌) (opObjEquiv.symm (functionSpaceVertexEquiv B X F)) =
      functionSpaceVertexEquiv B.op X.op (opFunctor.map F) := by
  let a : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj X := curry (fst B Δ[0] ≫ F)
  let j := (stdSimplex.opIso.{u} ⦋0⦌).inv
  have ha : SSet.yonedaEquiv (j ≫ opFunctor.map a) = opObjEquiv.symm (functionSpaceVertexEquiv B X F) := by
    rw [functionSpaceVertex_eq_curry]
    exact yonedaEquiv_map_op a
  rw [← ha, ← SSet.yonedaEquiv_comp, functionSpaceVertex_eq_curry]
  apply congrArg SSet.yonedaEquiv
  apply uncurry_injective
  change uncurry ((j ≫ opFunctor.map a) ≫ (expComparison opFunctor B).app X) = _
  rw [Category.assoc, uncurry_natural_left, uncurry_natural_left, uncurry_expComparison,
    ← prodComparison_inv_natural_whiskerLeft_assoc, ← Functor.map_comp, ← uncurry_eq,
    uncurry_curry, uncurry_curry, Functor.map_comp,
    ← CartesianMonoidalCategory.prodComparison_fst_assoc, IsIso.inv_hom_id_assoc, whiskerLeft_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_iff_oppositeRightCommaCone {B X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ X) (x : B _⦋0⦌) :
    IsLimitDiagram (inducedRightCommaCone P F x) ↔
      IsColimitDiagram (inducedCommaCone (oppositeObjectProperty P) (opFunctor.map F)
        (opObjEquiv.symm x)) := by
  let : X.op.Quasicategory := quasicategory_op
  rw [← oppositeRightCommaCone_induced, oppositeRightCommaCone, oppositeRightCommaConeIso,
    Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
  exact (isLimitDiagram_iff_isColimitDiagram_opposite _).trans
    (isColimitDiagram_iff_of_iso (oppositeRightCommaLinkIso P x).symm _)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_rightSection {B X : SSet.{u}} [B.Quasicategory] [X.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (hB : IsKappaSmall B (Cardinal.aleph.{u} 1))
    (hX : AdmitsCountableLimits X) :
    let A := (fullSubcategory B P : SSet.{u})
    let i := (fullSubcategory B P).ι
    let r := (pre i).app X
    ∃ R : (ihom A).obj X ⟶ (ihom B).obj X,
      IsQuasicategoryLeftAdjoint r R ∧ R ≫ r = 𝟙 _ ∧
      ∀ (v : ((ihom A).obj X) _⦋0⦌) (x : B _⦋0⦌),
        IsLimitDiagram (inducedRightCommaCone P
          ((functionSpaceVertexEquiv B X).symm (R.app (op ⦋0⦌) v)) x) := by
  let A := (fullSubcategory B P : SSet.{u})
  let i := (fullSubcategory B P).ι
  let r := (pre i).app X
  let P' := oppositeObjectProperty P
  let A' := (fullSubcategory B.op P' : SSet.{u})
  let i' := (fullSubcategory B.op P').ι
  let r' := (pre i').app X.op
  let : B.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  let : A.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory P
  let : A'.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory P'
  let : ((ihom A).obj X).Quasicategory := HigherToposTheory.quasicategory_ihom A X
  let : ((ihom B).obj X).Quasicategory := HigherToposTheory.quasicategory_ihom B X
  let : ((ihom A).obj X).op.Quasicategory := quasicategory_op
  let : ((ihom B).obj X).op.Quasicategory := quasicategory_op
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  obtain ⟨L, hAdj, hSection, hPointwise⟩ :=
    exists_leftSection P' (countablySmall_op hB) (admitsCountableColimits_op hX)
  let e := fullSubcategoryOppositeIso P
  let eA := functorOppositeIso A X ≪≫ AugmentedParallelPair.preIso e.symm X.op
  let eB := functorOppositeIso B X
  have hRestriction : eB.hom ≫ r' = opFunctor.map r ≫ eA.hom := by
    change eB.hom ≫ r' = opFunctor.map r ≫
      (functorOppositeIso A X).hom ≫ (pre e.inv).app X.op
    rw [← Category.assoc, ← functorOppositeIso_pre i X, Category.assoc, ← NatTrans.comp_app,
      ← pre_map, ← fullSubcategoryOppositeIso_hom_ι P, Iso.inv_hom_id_assoc]
  let Rop := eA.hom ≫ L ≫ eB.inv
  let R := opFunctor.preimage Rop
  have hR : opFunctor.map R = Rop := Functor.map_preimage _ _
  have hOpp : IsQuasicategoryLeftAdjoint (opFunctor.map R) (opFunctor.map r) := by
    apply hAdj.of_endpointIso eA eB _ hRestriction
    rw [hR]
    simp [Rop]
  refine ⟨R, isQuasicategoryLeftAdjoint_of_op hOpp, ?_, ?_⟩
  · apply opFunctor.map_injective
    rw [CategoryTheory.Functor.map_comp opFunctor, CategoryTheory.Functor.map_id opFunctor, hR]
    change (eA.hom ≫ L ≫ eB.inv) ≫ opFunctor.map r = 𝟙 _
    have h : eB.inv ≫ opFunctor.map r = r' ≫ eA.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← hRestriction, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, h, ← Category.assoc L, hSection,
      Category.id_comp, Iso.hom_inv_id]
  · intro v x
    let w := eA.hom.app (op ⦋0⦌) (opObjEquiv.symm v)
    let F := (functionSpaceVertexEquiv B X).symm (R.app (op ⦋0⦌) v)
    have hVertex : functionSpaceVertexEquiv B.op X.op (opFunctor.map F) = L.app (op ⦋0⦌) w := by
      rw [← functorOppositeIso_vertex, Equiv.apply_symm_apply]
      have hr : opFunctor.map R ≫ eB.hom = eA.hom ≫ L := by
        rw [hR]
        simp [Rop]
      have h := ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) (opObjEquiv.symm v)
      exact h
    have hPoint := (hPointwise w).pointwise (opObjEquiv.symm x)
    rw [← hVertex, Equiv.symm_apply_apply] at hPoint
    apply (isLimitDiagram_iff_oppositeRightCommaCone P F x).2
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff] at hPoint
    exact hPoint

private theorem countablySmall_simplexCategoryNerve_op :
    IsKappaSmall (simplexCategoryNerve.{u}).op (Cardinal.aleph.{u} 1) := by
  let : IsIso simplicialObjectAugmentationIso.{u}.hom := simplicialObjectAugmentationIso.isIso_hom
  have hCone : IsKappaSmall (simplicialRightCone (simplexCategoryNerve.{u}).op)
      (Cardinal.aleph.{u} 1) :=
    @IsKappaSmall.of_mono _ _ _ AugmentedParallelPair.countablySmall_augmentedIndex
      simplicialObjectAugmentationIso.{u}.hom
      (show Mono simplicialObjectAugmentationIso.{u}.hom from inferInstance)
  exact @IsKappaSmall.of_mono _ _ _ hCone (simplicialJoinInl _ (Δ[0] : SSet.{u}))
    (LeanFormalizations.Quasicategories.mono_inl _ _)

/-- Restriction of the original simplicial diagrams along the truncated nerve inclusion. -/
abbrev restriction (n : WithBot ℕ) (X : SSet.{u}) :
    (ihom (simplexCategoryNerve.{u}).op).obj X ⟶ (ihom (truncatedIndex.{u} n)).obj X :=
  (pre (inclusion n)).app X

/-- The actual right Kan extension of truncated simplicial diagrams, with its
adjunction to restriction and the limit property on each original outgoing comma shape. -/
structure RightExtension (n : WithBot ℕ) (X : SSet.{u}) where
  extension : (ihom (truncatedIndex.{u} n)).obj X ⟶ (ihom (simplexCategoryNerve.{u}).op).obj X
  adjunction : IsQuasicategoryLeftAdjoint (restriction n X) extension
  restriction_eq : extension ≫ restriction n X = 𝟙 _
  pointwise : ∀ (v : ((ihom (truncatedIndex.{u} n)).obj X) _⦋0⦌)
    (x : (simplexCategoryNerve.{u}).op _⦋0⦌),
    IsLimitDiagram (inducedRightCommaCone (diagramDegreeAtMost n)
      ((functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).symm (extension.app (op ⦋0⦌) v)) x)

/-- **HTT 6.5.3.1.** The stated restriction has a right adjoint given by
pointwise right Kan extension. The proof uses just countable limits in the target.
The bottom cutoff for the empty prefix is included for the degree-zero matching object. -/
theorem nonempty_rightExtension (n : WithBot ℕ) (X : SSet.{u}) [X.Quasicategory]
    (hX : AdmitsCountableLimits X) : Nonempty (RightExtension n X) := by
  let : (simplexCategoryNerve.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let : (simplexCategoryNerve.{u}).op.Quasicategory := quasicategory_op
  obtain ⟨R, hAdj, hRestriction, hPointwise⟩ :=
    exists_rightSection (diagramDegreeAtMost n) countablySmall_simplexCategoryNerve_op hX
  exact ⟨⟨R, hAdj, hRestriction, hPointwise⟩⟩

/-- The right Kan extension of a specified truncated diagram. -/
def RightExtension.diagram {n : WithBot ℕ} {X : SSet.{u}} (R : RightExtension n X)
    (F : truncatedIndex.{u} n ⟶ X) : (simplexCategoryNerve.{u}).op ⟶ X :=
  (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).symm
    (R.extension.app (op ⦋0⦌) (functionSpaceVertexEquiv (truncatedIndex.{u} n) X F))

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the extended diagram recovers the given diagram on all simplices. -/
@[reassoc]
theorem RightExtension.inclusion_diagram {n : WithBot ℕ} {X : SSet.{u}} (R : RightExtension n X)
    (F : truncatedIndex.{u} n ⟶ X) : inclusion n ≫ R.diagram F = F := by
  apply (functionSpaceVertexEquiv (truncatedIndex.{u} n) X).injective
  rw [← functionSpaceVertexEquiv_pre, RightExtension.diagram, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (congr_app R.restriction_eq (op ⦋0⦌)) _

/-- The coskeleton endofunctor is restriction followed by the actual right adjoint. -/
def RightExtension.coskeleton {n : WithBot ℕ} {X : SSet.{u}} (R : RightExtension n X) :
    (ihom (simplexCategoryNerve.{u}).op).obj X ⟶ (ihom (simplexCategoryNerve.{u}).op).obj X :=
  restriction n X ≫ R.extension

end SimplicialCoskeleton

end

end HigherToposTheory
