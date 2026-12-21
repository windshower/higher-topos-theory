module

import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter6.SimplicialSliceAdjoints
import all HigherToposTheory.Chapter6.SpacesDescent.StrictSlicePostcompose
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalClosed SimplicialUnstraightening

universe u

namespace BifibrantSliceMappingComparison

noncomputable section
local instance (priority := 2000) bifibrantSliceMappingComparisonSelfEnrichment : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private def unitToPoint : (𝟙_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
  CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀

private theorem unitToPoint_point {X Y : SSet.{u}} (f : X ⟶ Y) :
    unitToPoint.hom ≫ functionSpaceDiagramPoint f = eHomEquiv SSet.{u} f := by
  have hp : functionSpaceDiagramPoint f = unitToPoint.inv ≫ curry' f := by
    unfold functionSpaceDiagramPoint
    rw [Equiv.symm_apply_eq]
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, unitToPoint]
  rw [hp, Iso.hom_inv_id_assoc]
  exact (enrichedOrdinaryCategorySelf_homEquiv SSet.{u} f).symm

private theorem strictIsPullback {S : SSet.{u}} (A B : Over S) :
    IsPullback
      (pullback.fst (eHomWhiskerLeft SSet.{u} A.left B.hom) (eHomEquiv SSet.{u} A.hom))
      (pullback.snd (eHomWhiskerLeft SSet.{u} A.left B.hom) (eHomEquiv SSet.{u} A.hom) ≫ unitToPoint.hom)
      ((ihom A.left).map B.hom) (functionSpaceDiagramPoint A.hom) := by
  let h := IsPullback.of_hasPullback (eHomWhiskerLeft SSet.{u} A.left B.hom)
    (eHomEquiv SSet.{u} A.hom)
  exact h.of_iso (Iso.refl _) (Iso.refl _) unitToPoint (Iso.refl _)
    (by simp) (by simp) (by
      simp only [Iso.refl_hom]
      exact (Category.comp_id _).trans
        ((enrichedOrdinaryCategorySelf_eHomWhiskerLeft SSet.{u} A.left B.hom).trans
          (Category.id_comp _).symm)) (by
      simp only [Iso.refl_hom]
      exact (unitToPoint_point A.hom).symm)
/-- The original strict mapping pullback and the simplicial families over the same base agree. -/
def mappingIso {S : SSet.{u}} (A B : Over S) :
    pullback (eHomWhiskerLeft SSet.{u} A.left B.hom) (eHomEquiv SSet.{u} A.hom) ≅
      sliceEnrichedMapping A B :=
  (strictIsPullback A B).isoPullback ≪≫ sliceSimplicialSectionIso A B

set_option quotPrecheck false in
set_option hygiene false in
local notation "strict" => EnrichedOver.Fibers.ofHasPullbacks SSet.{u}

set_option backward.isDefEq.respectTransparency false in
/-- Currying a slice family is the first projection of the original strict mapping fiber. -/
theorem mappingIso_app_val {S : SSet.{u}} (A B : Over S) (d : SimplexCategoryᵒᵖ)
    (x : ((strict S).obj A B).obj d) :
    ((mappingIso A B).hom.app d x).val =
      uncurry (SSet.yonedaEquiv.symm (((strict S).ι A B).app d x)) := by
  let m := (strictIsPullback A B).isoPullback.hom
  have h : ((mappingIso A B).hom.app d x).val =
      (sectionSpaceHomEquiv B.hom A.hom _ (SSet.yonedaEquiv.symm (m.app d x))).val := by
    simp only [mappingIso, Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
      sliceSimplicialSectionIso, NatIso.ofComponents_hom_app]
    rfl
  rw [h]
  change uncurry (SSet.yonedaEquiv.symm (m.app d x) ≫ pullback.fst _ _) = _
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg (fun k => k.app d x) (IsPullback.isoPullback_hom_fst (strictIsPullback A B))

set_option backward.isDefEq.respectTransparency false in
/-- The strict Hom isomorphism intertwines the two original postcomposition
maps on all simplicial families. -/
theorem mappingIso_postcompose {S T : SSet.{u}} (f : S ⟶ T) (A B : Over S) :
    (mappingIso A B).hom ≫ (SimplicialSliceAdjoints.enrichedPostcompose f).map A B =
      strictPostcomposeHom (strict S) (strict T) f A B ≫
        (mappingIso ((Over.map f).obj A) ((Over.map f).obj B)).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  have hp := congrArg (fun k => k.app d x)
    (strictPostcomposeHom_projection (strict S) (strict T) f A B)
  change ((mappingIso A B).hom.app d x).val =
    ((mappingIso ((Over.map f).obj A) ((Over.map f).obj B)).hom.app d
      ((strictPostcomposeHom (strict S) (strict T) f A B).app d x)).val
  rw [mappingIso_app_val, mappingIso_app_val]
  exact congrArg (fun a => uncurry (SSet.yonedaEquiv.symm a)) hp.symm

private theorem uncurry_comp_family {K X Y Z : SSet.{u}}
    (a : K ⟶ (ihom X).obj Y) (b : K ⟶ (ihom Y).obj Z) :
    uncurry (CartesianMonoidalCategory.lift a b ≫ MonoidalClosed.comp X Y Z) =
      CartesianMonoidalCategory.lift (uncurry a) (CartesianMonoidalCategory.snd X K) ≫ uncurry b := by
  rw [uncurry_natural_left, MonoidalClosed.comp_eq, uncurry_curry,
    MonoidalClosed.compTranspose_eq, uncurry_eq, uncurry_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, k⟩
  rfl

set_option maxHeartbeats 600000 in
/-- The comparison with parameterized families respects composition of
the original strict fibers over the same base. -/
theorem mappingIso_comp {S : SSet.{u}} (A B C : Over S) :
    (strict S).comp A B C ≫ (mappingIso A C).hom =
      ((mappingIso A B).hom ⊗ₘ (mappingIso B C).hom) ≫
        @eComp SSet.{u} _ _ (Over S) (sliceSimplicialEnrichment S) A B C := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  let d := Opposite.op n
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  apply Subtype.ext
  change ((mappingIso A C).hom.app d (((strict S).comp A B C).app d (a,b))).val =
    (((mappingIso A B).hom.app d a).comp ((mappingIso B C).hom.app d b)).val
  rw [mappingIso_app_val]
  have hc := congrArg (fun m => m.app d (a,b)) ((strict S).comp_ι A B C)
  change ((strict S).ι A C).app d (((strict S).comp A B C).app d (a,b)) =
    (MonoidalClosed.comp A.left B.left C.left).app d
      (((strict S).ι A B).app d a, ((strict S).ι B C).app d b) at hc
  rw [hc]
  let a' := ((strict S).ι A B).app d a
  let b' := ((strict S).ι B C).app d b
  let ab : (((ihom A.left).obj B.left) ⊗ ((ihom B.left).obj C.left)).obj (Opposite.op n) :=
    (a', b')
  have h : SSet.yonedaEquiv.symm ab =
      CartesianMonoidalCategory.lift (SSet.yonedaEquiv.symm a') (SSet.yonedaEquiv.symm b') := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (SSet.yonedaEquiv_symm_comp ab (CartesianMonoidalCategory.fst _ _)).trans
        (CartesianMonoidalCategory.lift_fst _ _).symm
    · exact (SSet.yonedaEquiv_symm_comp ab (CartesianMonoidalCategory.snd _ _)).trans
        (CartesianMonoidalCategory.lift_snd _ _).symm
  have hn := SSet.yonedaEquiv_symm_comp ab (MonoidalClosed.comp A.left B.left C.left)
  change uncurry (SSet.yonedaEquiv.symm ((MonoidalClosed.comp A.left B.left C.left).app _ ab)) = _
  rw [← hn]
  rw [h, uncurry_comp_family]
  simp only [SliceParameterizedMap.comp, mappingIso_app_val]
  rfl

/-- The comparison sends the strict identity point to the constant identity family. -/
theorem mappingIso_id {S : SSet.{u}} (A : Over S) :
    (strict S).point (𝟙 A) ≫ (mappingIso A A).hom =
      @eId SSet.{u} _ _ (Over S) (sliceSimplicialEnrichment S) A := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change ((mappingIso A A).hom.app _ (((strict S).point (𝟙 A)).app _ x)).val = _
  rw [mappingIso_app_val]
  have h := congrArg (fun m => m.app (Opposite.op n) x) ((strict S).point_ι (𝟙 A))
  change ((strict S).ι A A).app _ (((strict S).point (𝟙 A)).app _ x) =
    (eId SSet.{u} A.left).app _ x at h
  rw [h]
  let q : SSet.stdSimplex.obj n ⟶ 𝟙_ SSet.{u} := SSet.yonedaEquiv.symm x
  have hpoint := SSet.yonedaEquiv_symm_comp x (MonoidalClosed.id A.left)
  change uncurry (SSet.yonedaEquiv.symm ((MonoidalClosed.id A.left).app (Opposite.op n) x)) = _
  rw [← hpoint]
  change uncurry (q ≫ MonoidalClosed.id A.left) =
    CartesianMonoidalCategory.fst A.left (SSet.stdSimplex.obj n)
  rw [MonoidalClosed.id_eq, uncurry_natural_left, uncurry_curry,
    CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst]

local instance bifibrantSliceMappingComparisonKanModel : HomotopicalAlgebra.ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] BifibrantSliceNerve.liftedModelCategory

/-- On the original arrow objects of the comparison in 6.1.3.13, the
original strict Hom is the same lifted Hom of simplicial slice families. -/
def liftedMappingIso
    {S : SSet.{u}} {hS : HomotopicalAlgebra.IsCofibrant S ∧ HomotopicalAlgebra.IsFibrant S}
    (A B : BifibrantSliceNerve.comparisonSource SSet.{u} S hS) :
    (SSet.uliftFunctor.{u + 1, u}).obj
      (sliceEnrichedMapping (BifibrantSliceNerve.originalArrow A) (BifibrantSliceNerve.originalArrow B))
      ≅ (A ⟶[SSet.{u + 1}] B) :=
  (SSet.uliftFunctor.{u + 1, u}).mapIso
    (mappingIso (BifibrantSliceNerve.originalArrow A) (BifibrantSliceNerve.originalArrow B)).symm ≪≫
      BifibrantSliceNerve.strictMappingIso A B

end

end BifibrantSliceMappingComparison
