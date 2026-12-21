module

import all HigherToposTheory.Chapter6.SpacesDescent.BifibrantSliceMappingComparison
import all HigherToposTheory.Chapter6.SpacesDescent.StrictMappingCoherence
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalKanModelGap
import all HigherToposTheory.Chapter6.SpacesDescent.KanAmbientComparison
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen SimplicialUnstraightening

universe u

namespace HigherToposTheory

noncomputable section

open BifibrantSliceNerve KanSliceBaseChange SplitUniverseQuillen
open BifibrantSliceMappingComparison

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}
local notation "L" => SSet.uliftFunctor.{u+1,u}

local instance (priority := 2000) kanSliceBifibrantChartSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance kanSliceBifibrantChartKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

variable {S : SSet.{u}} (hS : IsCofibrant S ∧ IsFibrant S)

local notation "B" => comparisonSource V S hS
local notation "C" => lifted.{u,u+1} (KanSlice S)
local notation "F" => EnrichedOver.Fibers.ofHasPullbacks V S

private def kanSliceObject (a : B) : KanSlice S :=
  ⟨originalArrow a, ((overBifibrant_iff _).1 (originalArrow_bifibrant a)).2⟩

def strictSliceObject (a : B) : C := kanSliceObject hS a

def fromStrictSliceObject (a : C) : B :=
  ofOriginalArrow (hz := hS) a.val
    ((overBifibrant_iff _).2 ⟨(isCofibrant_iff _).2
      ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance), a.property⟩)

theorem strictSliceObject_surjective : Function.Surjective (strictSliceObject hS) := by
  intro a
  refine ⟨fromStrictSliceObject hS a, Subtype.ext ?_⟩
  exact originalArrow_ofOriginalArrow a.val _

private theorem strictSliceMap_id (a : B) :
    eId W (strictSliceObject hS a) ≫ (liftedMappingIso a a).hom = eId W a := by
  let M := mappingIso (originalArrow a) (originalArrow a)
  have h : eId V (kanSliceObject hS a) ≫ M.inv =
      (F).point (𝟙 (originalArrow a)) := by
    change (@eId V _ _ (Over S) (sliceSimplicialEnrichment S) (originalArrow a)) ≫ M.inv =
      (F).point (𝟙 (originalArrow a))
    rw [← mappingIso_id (originalArrow a), Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change (Functor.LaxMonoidal.ε L ≫ (L).map (eId V (kanSliceObject hS a))) ≫
      (L).map M.inv ≫ (strictMappingIso a a).hom = _
  rw [Category.assoc, ← Functor.map_comp_assoc, h, strictMappingIso_identity]

set_option maxHeartbeats 900000 in
private theorem strictSliceMap_comp (a b c : B) :
    eComp W (strictSliceObject hS a) (strictSliceObject hS b) (strictSliceObject hS c) ≫
      (liftedMappingIso a c).hom =
    ((liftedMappingIso a b).hom ⊗ₘ (liftedMappingIso b c).hom) ≫ eComp W a b c := by
  let M (a b : B) := mappingIso (originalArrow a) (originalArrow b)
  have h : eComp V (kanSliceObject hS a) (kanSliceObject hS b)
          (kanSliceObject hS c) ≫ (M a c).inv =
      ((M a b).inv ⊗ₘ (M b c).inv) ≫
        (F).comp (originalArrow a) (originalArrow b) (originalArrow c) := by
    apply (cancel_mono (M a c).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, mappingIso_comp, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    rfl
  change (Functor.LaxMonoidal.μ L _ _ ≫ (L).map (eComp V (kanSliceObject hS a)
        (kanSliceObject hS b) (kanSliceObject hS c))) ≫
      (L).map (M a c).inv ≫ (strictMappingIso a c).hom =
    (((L).map (M a b).inv ≫ (strictMappingIso a b).hom) ⊗ₘ
      ((L).map (M b c).inv ≫ (strictMappingIso b c).hom)) ≫ eComp W a b c
  rw [Category.assoc, ← Functor.map_comp_assoc, h, Functor.map_comp]
  simp only [Category.assoc]
  let i := (M a b).inv
  let j := (M b c).inv
  let p := (strictMappingIso a b).hom
  let q := (strictMappingIso b c).hom
  let e := eComp W a b c
  let m := (L).map ((F).comp (originalArrow a) (originalArrow b) (originalArrow c)) ≫
    (strictMappingIso a c).hom
  change Functor.LaxMonoidal.μ L (sliceEnrichedMapping (originalArrow a) (originalArrow b))
    (sliceEnrichedMapping (originalArrow b) (originalArrow c)) ≫ (L).map (i ⊗ₘ j) ≫ m = _
  rw [← Functor.LaxMonoidal.μ_natural_assoc L i j]
  have hc : Functor.LaxMonoidal.μ L _ _ ≫ m = (p ⊗ₘ q) ≫ e :=
    strictMappingIso_comp a b c
  change ((L).map i ⊗ₘ (L).map j) ≫ (Functor.LaxMonoidal.μ L _ _ ≫ m) =
    (((L).map i ≫ p) ⊗ₘ ((L).map j ≫ q)) ≫ e
  exact (congrArg (fun k => ((L).map i ⊗ₘ (L).map j) ≫ k) hc).trans
    (tensorHom_comp_tensorHom_assoc ((L).map i) ((L).map j) p q e)

/-- Enriched comparison of the actual 6.1.3.13 bifibrant slice and the slice
of the original simplicial families. -/
def strictSliceChart : B ⟶ C where
  obj := strictSliceObject hS
  map a b := (liftedMappingIso a b).inv
  map_id a := by
    apply (cancel_mono (liftedMappingIso a a).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, strictSliceMap_id]
  map_comp a b c := by
    apply (cancel_mono (liftedMappingIso a c).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, strictSliceMap_comp,
      tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- The enriched chart induces a categorical equivalence on the actual nerves. -/
theorem strictSliceChart_categoricalEquivalence :
    categoricalEquivalences (simplicialNerveFunctor.map (strictSliceChart hS)) := by
  let f := strictSliceChart hS
  let g := simplicialNerveFunctor.map f
  let : (simplicialNerveFunctor.obj B).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment W B) _ _
      (fibratingSliceKan kanModelHomAxiom (liftedApex V S hS))
  let : (simplicialNerveFunctor.obj C).Quasicategory := inferInstanceAs (nerve S).Quasicategory
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (SimplicialMap.isCategoricalEquivalence_iff_simplicial g).2
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  refine ⟨?_, (SimplicialMap.isEssentiallySurjective_iff g).1 ?_⟩
  · apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap g).2
    intro x y
    obtain ⟨a, rfl⟩ := (coherentNerveVertexEquiv B).symm.surjective x
    obtain ⟨b, rfl⟩ := (coherentNerveVertexEquiv B).symm.surjective y
    let : IsIso (f.map a b) := inferInstanceAs (IsIso (liftedMappingIso a b).inv)
    let z := eqToHom (congrArg₂ rightMappingSpace
      (nerveMap_vertex_of_object f a) (nerveMap_vertex_of_object f b))
    let m := rightMappingSpaceMap g ((coherentNerveVertexEquiv B).symm a)
        ((coherentNerveVertexEquiv B).symm b)
    let n := (coherentNerveRightMappingIsoOfObjects (f.obj a) (f.obj b)).hom
    have h₁ : (m ≫ z) ≫ n = _ := namedIso_naturality f a b
    have h₂ : IsIso ((m ≫ z) ≫ n) := h₁.symm ▸ inferInstanceAs
      (IsIso ((coherentNerveRightMappingIsoOfObjects a b).hom ≫
        (rightMappingSingular coherentRealizationObjectsIso).map (f.map a b)))
    let : IsIso (m ≫ z) := IsIso.of_isIso_comp_right _ n
    have hm : IsIso m := IsIso.of_isIso_comp_right _ z
    exact hasSimplicialHomotopyInverse_of_isIso m
  · change (SSet.mapHomotopyCategory g).EssSurj
    constructor
    intro y
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      obtain ⟨b, rfl⟩ := (coherentNerveVertexEquiv C).symm.surjective y
      obtain ⟨a, ha⟩ := strictSliceObject_surjective hS b
      refine ⟨SSet.HomotopyCategory.mk ((coherentNerveVertexEquiv B).symm a), ⟨eqToIso ?_⟩⟩
      change SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) ((coherentNerveVertexEquiv B).symm a)) = _
      rw [nerveMap_vertex_of_object]
      exact congrArg (SSet.HomotopyCategory.mk ∘ (coherentNerveVertexEquiv C).symm) ha


end
end HigherToposTheory
