module

import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.CompactOpenSpaces
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Compact objects and compact left fibrations over the opens of a discrete space

In the nerve of the opens of `ℕ`, the opens containing `{1, 2}` form a compact left
fibration. The opens containing all positive numbers do not: the ray is the union of the
intervals `(0, n]` and is contained in none of them. The full subcategory of compact objects
is therefore neither empty nor everything. Base change of the first left fibration along the
constant functor at the empty open gives a compact left fibration without vertices, which
is not the undercategory of any object.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.KappaCompactLeftFibrations

noncomputable section

private abbrev B : SSet.{0} := nerve (Opens ℕ)
private abbrev κ : Cardinal.{1} := Cardinal.aleph0
private abbrev T := SSet.uliftFunctor.{1, 0}

private abbrev under (U : Opens ℕ) : Over B :=
  Over.mk (simplicialUndercategoryProjection (SSet.const (nerveVertex U) : (Δ[0] : SSet.{0}) ⟶ B))

private theorem left_under (U : Opens ℕ) : leftFibrations (under U).hom :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)

private abbrev raise : T.obj B ≅ opensNerve ℕ := nerveAsSmallIso.{0, 0, 1} (Opens ℕ)

private instance : (T.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance

private theorem left_pointed {S : SSet.{1}} (q : S ⟶ spaces.{0}) :
    leftFibrations (pullback.snd pointedSpacesProjection q) :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    leftFibrations_pointedSpacesProjection

/-- A classification can be transported along an isomorphism of the base. -/
private theorem classification_of_iso {S S' : SSet.{1}} (e : S ≅ S') {P : Over S}
    (hP : leftFibrations P.hom) (q : S' ⟶ spaces.{0})
    (h : LeftFibrationCovariantZigzag (Over.mk (P.hom ≫ e.hom))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    LeftFibrationCovariantZigzag P
      (Over.mk (pullback.snd pointedSpacesProjection (e.hom ≫ q))) := by
  have hs : IsPullback (𝟙 _) P.hom (P.hom ≫ e.hom) e.hom :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  let e₁ : P ≅ (Over.pullback e.hom).obj (Over.mk (P.hom ≫ e.hom)) :=
    Over.isoMk hs.isoPullback hs.isoPullback_hom_snd
  let e₂ := (Over.pullbackComp e.hom q).app (Over.mk pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
      (LeftFibrationCovariantZigzag.of_iso e₁.symm hP))
    (Relation.EqvGen.trans _ _ _ (compactPullbackZigzag h e.hom)
      (LeftFibrationCovariantZigzag.of_iso e₂.symm (left_pointed _)))

private theorem raise_openCorepresentable (U : Opens ℕ) :
    raise.hom ≫ openCorepresentable U = liftedOpenCorepresentable U := by
  rw [openCorepresentable, Iso.hom_inv_id_assoc]

/-- The classifier of the undercategory on opens, over the lifted nerve itself. -/
private theorem classifies (U : Opens ℕ) :
    LeftFibrationCovariantZigzag (Over.mk (T.map (under U).hom))
      (Over.mk (pullback.snd pointedSpacesProjection (liftedOpenCorepresentable U))) := by
  have hr := rightFibrations_ulift.{0, 1}
    ((leftFibrations_iff_op_rightFibrations _).1 (left_under U))
  have hp : leftFibrations (T.map (under U).hom) :=
    (leftFibrations_iff_op_rightFibrations _).2 (by
      change rightFibrations (T.map (SSet.opFunctor.map (under U).hom))
      exact hr)
  exact (congrArg (fun q ↦ LeftFibrationCovariantZigzag (Over.mk (T.map (under U).hom))
    (Over.mk (pullback.snd pointedSpacesProjection q))) (raise_openCorepresentable U)).mp
      (classification_of_iso raise hp _ (openCorepresentable_classifies U))

private theorem raise_inv_colimit {K : SSet.{1}} (c : simplicialRightCone K ⟶ opensNerve ℕ) :
    IsColimitDiagram (c ≫ raise.inv) ↔ IsColimitDiagram c :=
  isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso raise.inv) c

private theorem raise_hom_colimit {K : SSet.{1}} (c : simplicialRightCone K ⟶ T.obj B) :
    IsColimitDiagram (c ≫ raise.hom) ↔ IsColimitDiagram c :=
  isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso raise.hom) c

/-- A compact open gives a compact left fibration, through the classifier criterion. -/
private theorem under_compact {U : Opens ℕ} (hU : IsCompact (U : Set ℕ)) :
    IsKappaCompactLeftFibration.{0, 1, 0} κ (under U) := by
  have h := (isKappaContinuous_openCorepresentable_aleph0_iff_isCompact U).2 hU
  refine (isKappaCompactLeftFibration_iff_of_classification (left_under U) _ (classifies U)).2
    ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} _ hK p ↦ ?_⟩, inferInstance,
      fun {K} _ hK c hc ↦ ?_⟩
  · obtain ⟨c, hc, hcol⟩ := h.domain.exists_colimit hK (p ≫ raise.hom)
    refine ⟨c ≫ raise.inv, ?_, (raise_inv_colimit c).2 hcol⟩
    rw [← Category.assoc, hc, Category.assoc, raise.hom_inv_id, Category.comp_id]
  · exact (congrArg (IsColimitDiagram (K := K)) ((Category.assoc c raise.hom _).trans
      (congrArg (c ≫ ·) (raise_openCorepresentable U)))).mp
        (h.preserves_colimit hK _ ((raise_hom_colimit c).2 hc))

private def twoPoint : Opens ℕ := ⟨{1, 2}, isOpen_discrete _⟩

private theorem isCompact_twoPoint : IsCompact (twoPoint : Set ℕ) :=
  ((Set.finite_singleton (2 : ℕ)).insert 1).isCompact

private def ray : Opens ℕ := ⟨Set.Ioi 0, isOpen_discrete _⟩

private def segments : ℕ ⥤ Opens ℕ :=
  (show Monotone fun n : ℕ ↦ (⟨Set.Ioc 0 n, isOpen_discrete _⟩ : Opens ℕ) from
    fun _ _ h _ hx ↦ ⟨hx.1, hx.2.trans h⟩).functor

private def union : Cocone segments where
  pt := ray
  ι :=
    { app := fun _ ↦ homOfLE fun _ hn ↦ hn.1
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def isColimit_union : IsColimit union where
  desc c := homOfLE fun n hn ↦ leOfHom (c.ι.app n) (show n ∈ Set.Ioc 0 n from ⟨hn, le_rfl⟩)
  fac := fun _ _ ↦ Subsingleton.elim _ _
  uniq := fun _ _ _ ↦ Subsingleton.elim _ _

/-- The left fibration under the ray fails on the union of the finite intervals. -/
private theorem under_ray_not_compact :
    ¬ IsKappaCompactLeftFibration.{0, 1, 0} κ (under ray) := by
  intro h
  have hq := (isKappaCompactLeftFibration_iff_of_classification (left_under ray) _
    (classifies ray)).1 h
  let c := nerveCoconeDiagram (raisedOrdinaryCocone union)
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_raisedOrdinaryCocone_iff union).2 ⟨isColimit_union⟩
  let : FunctorToTypes.Small.{0} (nerve (AsSmall.{1} ℕ)) := fun d ↦
    small_of_injective (β := (nerve ℕ).obj d) (ULift.down_injective.comp
      ((nerveAsSmallIso.{0, 0, 1} ℕ).symm.app d).toEquiv.injective)
  have ht : IsColimitDiagram (c ≫ openCorepresentable ray) :=
    (congrArg (IsColimitDiagram (K := nerve (AsSmall.{1} ℕ))) (Category.assoc _ _ _)).mp
      (hq.preserves_colimit (isFiltered_raisedPosetNerve ℕ) _ ((raise_inv_colimit c).2 hc))
  obtain ⟨ht⟩ := (isColimitDiagram_openCorepresentable_nerve_iff union ray).1 ht
  obtain ⟨n, f, -⟩ := Types.jointly_surjective_of_isColimit ht (𝟙 ray)
  exact Nat.not_succ_le_self n ((leOfHom f (Nat.zero_lt_succ n)).2)

-- The compact objects contain the two-point open and miss the ray.
example : nerveVertex twoPoint ∈ (kappaCompactObjects.{0, 1, 0} B κ).obj (op ⦋0⦌) ∧
    nerveVertex ray ∉ (kappaCompactObjects.{0, 1, 0} B κ).obj (op ⦋0⦌) := by
  rw [mem_kappaCompactObjects_obj_zero, mem_kappaCompactObjects_obj_zero,
    isKappaCompactObject_iff_isKappaCompactLeftFibration,
    isKappaCompactObject_iff_isKappaCompactLeftFibration]
  exact ⟨under_compact isCompact_twoPoint, under_ray_not_compact⟩

-- The same objects separate compactness in the sense of ordinary filtered colimits.
example : IsCompactObject.{0, 0} (nerveVertex twoPoint : B _⦋0⦌) ∧
    ¬ IsCompactObject.{0, 0} (nerveVertex ray : B _⦋0⦌) := by
  rw [isCompactObject_iff_isKappaCompactObject.{0, 1, 0},
    isCompactObject_iff_isKappaCompactObject.{0, 1, 0},
    isKappaCompactObject_iff_isKappaCompactLeftFibration,
    isKappaCompactObject_iff_isKappaCompactLeftFibration]
  exact ⟨under_compact isCompact_twoPoint, under_ray_not_compact⟩

private abbrev atEmpty : B ⟶ B := SSet.const (nerveVertex (⊥ : Opens ℕ))

private theorem atEmpty_continuous : IsSmallKappaContinuous.{0, 1, 0} atEmpty κ where
  domain := (under_compact isCompact_twoPoint).1
  codomain := inferInstance
  preserves_colimit {K} _ hK _ _ :=
    (congrArg (IsColimitDiagram (K := K)) (SSet.comp_const _ _)).mpr
      (isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible _)

/-- Base change at the empty open is compact although it has no vertices. In contrast, the
undercategory of an object always contains the identity of that object. -/
theorem emptyBaseChange_compact :
    IsKappaCompactLeftFibration.{0, 1, 0} κ ((Over.pullback atEmpty).obj (under twoPoint)) ∧
      IsEmpty (((Over.pullback atEmpty).obj (under twoPoint)).left _⦋0⦌) ∧
      ∀ U : Opens ℕ, Nonempty ((under U).left _⦋0⦌) := by
  refine ⟨(under_compact isCompact_twoPoint).baseChange atEmpty_continuous, ⟨fun x ↦ ?_⟩,
    fun U ↦ ⟨pointUndercategoryIdentity _⟩⟩
  let y := (pullback.fst (under twoPoint).hom atEmpty).app _ x
  have hy : (under twoPoint).hom.app _ y = nerveVertex ⊥ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := (under twoPoint).hom) (g := atEmpty)) (op ⦋0⦌)) x
  obtain ⟨f⟩ := (underProjection_app_range twoPoint (nerveVertex ⊥)).1 ⟨y, hy⟩
  exact leOfHom f (show (1 : ℕ) ∈ ({1, 2} : Set ℕ) by simp)

end

end HigherToposTheory.Examples.KappaCompactLeftFibrations
