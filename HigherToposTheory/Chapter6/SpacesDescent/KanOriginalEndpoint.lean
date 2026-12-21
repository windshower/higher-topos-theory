module

import all HigherToposTheory.Chapter6.SpacesDescent.KanSliceBifibrantChart
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalKanModelGap
import all HigherToposTheory.Chapter6.SpacesDescent.KanAmbientComparison
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter6.GrothendieckTopologies
import LeanFormalizations.Quasicategories.CategoricalInverses

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open BifibrantSliceNerve KanAmbientComparison

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}

local instance (priority := 2000) kanOriginalEndpointSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance kanOriginalEndpointKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

private abbrev p {S : V} (hS : IsCofibrant S ∧ IsFibrant S) :
    (Δ[0] : W) ⟶ simplicialNerveFunctor.obj
      (DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} V)) :=
  EnrichedOver.nervePoint.{u+1,u+1} (ForgetEnrichment.of W (liftedApex V S hS))

/-- The original 6.1.3.13 comparison in the actual Book spaces at a specified endpoint. -/
def kanOriginalSliceComparison {S : V} (hS : IsCofibrant S ∧ IsFibrant S)
    {v : (Δ[0] : W) ⟶ spaces.{u}} (h : p hS ≫ ambientNerveIso.hom = v) :
    simplicialNerveFunctor.obj (comparisonSource V S hS) ⟶ simplicialOvercategory v :=
  comparisonInObjectUniverse V S hS ≫
    (simplicialOvercategoryIsoShared (p hS)).inv ≫
    simplicialOvercategoryPostcomp (p hS) ambientNerveIso.hom ≫
    eqToHom (congrArg simplicialOvercategory h)

theorem kanOriginalSliceComparison_equivalence {S : V}
    (hS : IsCofibrant S ∧ IsFibrant S) {v : (Δ[0] : W) ⟶ spaces.{u}}
    (h : p hS ≫ ambientNerveIso.hom = v) :
    categoricalEquivalences (kanOriginalSliceComparison hS h) := by
  let : (simplicialNerveFunctor.obj (DerivedQuillenAdjunction.bifibrant
      (liftedModelEnrichment V))).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment W
      (DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment V))) _ _ (bifibrantKan kanModelHomAxiom)
  unfold kanOriginalSliceComparison
  apply categoricalEquivalences.comp_mem
  · exact (kanBifibrantSliceComparison_equivalence S hS).categoricalEquivalences
  apply categoricalEquivalences.comp_mem
  · exact categoricalEquivalences.of_isIso _
  apply categoricalEquivalences.comp_mem
  · exact categoricalEquivalences_simplicialOvercategoryPostcomp _ _
      (categoricalEquivalences.of_isIso _)
  exact categoricalEquivalences.of_isIso _

/-- The comparison of the checked Kan-family nerve with the original
endpoint slice, retaining its agreement with the mounted comparison. -/
theorem exists_kanOriginalEndpoint {S : V} (hS : IsCofibrant S ∧ IsFibrant S)
    {v : (Δ[0] : W) ⟶ spaces.{u}} (h : p hS ≫ ambientNerveIso.hom = v) :
    ∃ a : KanSliceBaseChange.nerve S ⟶ simplicialOvercategory v,
      categoricalEquivalences a ∧ AreHomotopic
        (simplicialNerveFunctor.map (strictSliceChart hS) ≫ a) (kanOriginalSliceComparison hS h) := by
  let c := simplicialNerveFunctor.map (strictSliceChart hS)
  let k := kanOriginalSliceComparison hS h
  let : (simplicialNerveFunctor.obj (comparisonSource V S hS)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment W (comparisonSource V S hS)) _ _
      (fibratingSliceKan kanModelHomAxiom (liftedApex V S hS))
  let : (simplicialOvercategory v).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨r, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse c).1
    (strictSliceChart_categoricalEquivalence hS)
  have hr := (categoricalEquivalences_iff_exists_inverse r).2 ⟨c, h₂, h₁⟩
  refine ⟨r ≫ k, categoricalEquivalences.comp_mem _ _ hr
    (kanOriginalSliceComparison_equivalence hS h), ?_⟩
  have ht := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  simpa only [Category.assoc, Category.id_comp] using ht.comp_right k

end
end HigherToposTheory
