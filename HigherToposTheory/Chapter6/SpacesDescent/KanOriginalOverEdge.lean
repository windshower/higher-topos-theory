module

import all HigherToposTheory.Chapter6.SpacesDescent.KanModelOverEdge
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgeAmbientComparison
import all HigherToposTheory.Chapter6.SpacesDescent.KanOriginalEndpoint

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

local instance (priority := 2000) kanOriginalOverEdgeSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance kanOriginalOverEdgeKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

variable {X Y : V} (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y)
  (f : X ⟶ Y) [Fibration f]

private abbrev originalEndpointPoint (S : V) (h : IsCofibrant S ∧ IsFibrant S) :
    (Δ[0] : W) ⟶ simplicialNerveFunctor.obj
      (DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} V)) :=
  EnrichedOver.nervePoint.{u+1,u+1} (ForgetEnrichment.of W (liftedApex V S h))

local notation "A" => comparisonSource V X hX
local notation "N" => simplicialNerveFunctor.{u+1}

/-- The actual edge of the Book's spaces given by the Kan map. -/
def kanOriginalEdge : (Δ[1] : W) ⟶ spaces.{u} :=
  kanModelEdge hX hY f ≫ ambientNerveIso.hom

set_option maxHeartbeats 900000 in
/-- At the actual coherent edge of the Kan fibration, the same diagram
over the edge recovers both original 6.1.3.13 endpoint comparisons. -/
theorem kanOriginalOverEdge :
    let e := kanOriginalEdge hX hY f
    ∃ (h₀ : originalEndpointPoint X hX ≫ ambientNerveIso.{u}.hom = edgeEndpointPoint e 0)
      (h₁ : originalEndpointPoint Y hY ≫ ambientNerveIso.{u}.hom = edgeEndpointPoint e 1)
      (k : (N).obj A ⟶ simplicialOvercategory e),
      k ≫ overEdgeToSource e = @kanOriginalSliceComparison.{u} X hX (edgeEndpointPoint e 0) h₀ ∧
      k ≫ overEdgeToTarget e =
        (N).map (bifibrantPostcompose hX hY f) ≫
          @kanOriginalSliceComparison.{u} Y hY (edgeEndpointPoint e 1) h₁ := by
  let a := ambientNerveIso.{u}.hom
  let e := kanModelEdge hX hY f
  let e' := kanOriginalEdge hX hY f
  obtain ⟨h₀, h₁, k, hs, ht⟩ := kanModelOverEdge hX hY f
  have hp₀ : originalEndpointPoint X hX ≫ a = edgeEndpointPoint e' 0 :=
    (congrArg (· ≫ a) h₀).trans (edgeEndpointPoint_comp e a 0)
  have hp₁ : originalEndpointPoint Y hY ≫ a = edgeEndpointPoint e' 1 :=
    (congrArg (· ≫ a) h₁).trans (edgeEndpointPoint_comp e a 1)
  refine ⟨hp₀, hp₁, k ≫ simplicialOvercategoryPostcomp e a, ?_, ?_⟩
  · have hk : k ≫ overEdgeToSource e = comparisonInObjectUniverse V X hX ≫
        eqToHom (congrArg leftJoinExtensions h₀) ≫
          (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).inv := by
      apply (cancel_mono (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom).1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hs
    change (k ≫ simplicialOvercategoryPostcomp e a) ≫ overEdgeToSource (e ≫ a) = _
    rw [Category.assoc, overEdgeToSource_postcomp, ← Category.assoc k, hk]
    exact congrArg (comparisonInObjectUniverse V X hX ≫ ·)
      (slicePointComparison_transport h₀ a (edgeEndpointPoint_comp e a 0))
  · have hk : k ≫ overEdgeToTarget e = (N).map (bifibrantPostcompose hX hY f) ≫
        comparisonInObjectUniverse V Y hY ≫ eqToHom (congrArg leftJoinExtensions h₁) ≫
          (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).inv := by
      apply (cancel_mono (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom).1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using ht
    change (k ≫ simplicialOvercategoryPostcomp e a) ≫ overEdgeToTarget (e ≫ a) = _
    rw [Category.assoc, overEdgeToTarget_postcomp, ← Category.assoc k, hk]
    exact congrArg ((N).map (bifibrantPostcompose hX hY f) ≫
        comparisonInObjectUniverse V Y hY ≫ ·)
      (slicePointComparison_transport h₁ a (edgeEndpointPoint_comp e a 1))

end
end HigherToposTheory
