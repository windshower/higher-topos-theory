module

import all HigherToposTheory.Chapter6.SpacesDescent.KanOriginalOverEdge
import all HigherToposTheory.Chapter6.SpacesDescent.KanSliceChartIso
import all HigherToposTheory.Chapter6.SpacesDescent.KanPostcomposeProjection
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalReindexingContract
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder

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

local instance (priority := 2000) kanOriginalRepresentativeMateSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance kanOriginalRepresentativeMateKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

variable {X Y : V} (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y)
  (f : X ⟶ Y) [Fibration f]

set_option maxHeartbeats 900000 in
/-- Every actual Cartesian reindexing along this Kan-fibration edge of
spaces is identified with the checked Kan-slice pullback. -/
theorem kanOriginalRepresentativeMate :
    let e := kanOriginalEdge hX hY f
    ∀ (g : simplicialOvercategory (edgeEndpointPoint e 1) ⟶ simplicialOvercategory (edgeEndpointPoint e 0)),
      (slicePullbackCorrespondence e).IsAssociatedRight g →
        Nonempty (OriginalReindexingContract.Comparison e g) := by
  let e := kanOriginalEdge hX hY f
  dsimp only
  intro g hg
  obtain ⟨h₀, h₁, d, hs, ht⟩ := kanOriginalOverEdge hX hY f
  let cX := simplicialNerveFunctor.mapIso (kanSliceChartIso hX)
  let cY := simplicialNerveFunctor.mapIso (kanSliceChartIso hY)
  let a := cX.inv ≫ @kanOriginalSliceComparison.{u} X hX (edgeEndpointPoint e 0) h₀
  let b := cY.inv ≫ @kanOriginalSliceComparison.{u} Y hY (edgeEndpointPoint e 1) h₁
  have ha : categoricalEquivalences a := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (kanOriginalSliceComparison_equivalence hX h₀)
  have hb : categoricalEquivalences b := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (kanOriginalSliceComparison_equivalence hY h₁)
  let k := cX.inv ≫ d
  have hsource : k ≫ overEdgeToSource e = a := (Category.assoc _ _ _).trans (congrArg (cX.inv ≫ ·) hs)
  have hc : simplicialNerveFunctor.map (bifibrantPostcompose hX hY f) ≫ cY.hom =
      cX.hom ≫ KanSliceBaseChange.nervePostcompose f := strictSliceChart_nervePostcompose hX hY f
  have hc' : cX.inv ≫ simplicialNerveFunctor.map (bifibrantPostcompose hX hY f) =
      KanSliceBaseChange.nervePostcompose f ≫ cY.inv := by
    apply (cancel_mono cY.hom).1
    rw [Category.assoc, hc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have htarget : k ≫ overEdgeToTarget e = KanSliceBaseChange.nervePostcompose f ≫ b := by
    dsimp only [k, b]
    rw [Category.assoc, ht, ← Category.assoc cX.inv, hc', Category.assoc]
  exact ⟨⟨X, Y, f, inferInstance, a, b, ha, hb,
    spaces_reindexing_mate_of_overEdge f e k a b ha hb hsource htarget g hg⟩⟩

end
end HigherToposTheory
