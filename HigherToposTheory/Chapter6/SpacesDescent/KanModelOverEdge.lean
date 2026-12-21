module

import all HigherToposTheory.Chapter6.SpacesDescent.OriginalKanEdgeVertex
import all HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleOverEdge
import all HigherToposTheory.Chapter6.SpacesDescent.KanOriginalEndpoint
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter6.SliceConnectivity

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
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

local instance (priority := 2000) kanModelOverEdgeSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance kanModelOverEdgeKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

local notation "B" => DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} V)
local notation "N" => simplicialNerveFunctor

variable {X Y : V} (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y)
  (f : X ⟶ Y) [Fibration f]

local notation "apexX" => liftedApex V X hX
local notation "apexY" => liftedApex V Y hY
local notation "A" => comparisonSource V X hX

/-- The exact coherent edge of the fibrational model representative before
the ambient nerve isomorphism to the Book's spaces. -/
def kanModelEdge : (Δ[1] : W) ⟶ (N).obj B :=
  (coherentNerveEdgeOfPoint (C := B) (eHomEquiv W (liftedKanArrow hX hY f))).val

set_option maxHeartbeats 900000 in
/-- A coherent map into the slice over the model edge has the actual model
source comparison and the postcomposed target comparison as restrictions. -/
theorem kanModelOverEdge :
    let e := kanModelEdge hX hY f
    ∃ (p₀ : EnrichedOver.nervePoint.{u+1,u+1} (ForgetEnrichment.of W apexX) = edgeEndpointPoint e 0)
      (p₁ : EnrichedOver.nervePoint.{u+1,u+1} (ForgetEnrichment.of W apexY) = edgeEndpointPoint e 1)
      (k : (N).obj A ⟶ simplicialOvercategory e),
      k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
        comparisonInObjectUniverse V X hX ≫ eqToHom (congrArg leftJoinExtensions p₀) ∧
      k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        (N).map (bifibrantPostcompose hX hY f) ≫ comparisonInObjectUniverse V Y hY ≫
          eqToHom (congrArg leftJoinExtensions p₁) := by
  let e := kanModelEdge hX hY f
  let p := EnrichedOver.nervePoint.{u+1,u+1} (ForgetEnrichment.of W apexY)
  let F := strictFibers apexX
  let G := strictFibers apexY
  let := F.enrichment
  let := G.enrichment
  let q := EnrichedOver.nervePoint.{u+1,u+1} (Over.mk (liftedKanArrow hX hY f)) ≫
    EnrichedOver.Fibers.nerveComparison.{u+1,u+1} (C := ForgetEnrichment W B) G
  have hv : overcategoryConeDiagram p (SSet.yonedaEquiv q) = (simplicialJoinStdIso 0 0).hom ≫ e :=
    strictKanEdge_vertex hX hY f
  have h₁ := targetPoint_eq_of_overEdgeVertex e p (SSet.yonedaEquiv q) hv
  obtain ⟨k, ht, h₀, hs⟩ := strictTriangle_overEdge.{u+1} (D := ForgetEnrichment W B)
    F G (liftedKanArrow hX hY f) e h₁ hv
  let inc := (N).map (sliceInclusion apexX)
  refine ⟨h₀, h₁, inc ≫ k, ?_, ?_⟩
  · exact (Category.assoc inc k _).trans ((congrArg (inc ≫ ·) hs).trans
      (Category.assoc inc F.nerveComparison _).symm)
  · refine (Category.assoc inc k _).trans ((congrArg (inc ≫ ·) ht).trans ?_)
    have hi : inc ≫ SimplicialNerve.map (C := Over (ForgetEnrichment.of W apexX))
        (D := Over (ForgetEnrichment.of W apexY)) (strictPostcompose F G (liftedKanArrow hX hY f)) =
        (N).map (bifibrantPostcompose hX hY f) ≫ (N).map (sliceInclusion apexY) := by
      change (N).map (sliceInclusion apexX) ≫ (N).map (show strictEnrichedSlice apexX ⟶ strictEnrichedSlice apexY from
        strictPostcompose F G (liftedKanArrow hX hY f)) = _
      rw [← Functor.map_comp, ← Functor.map_comp, bifibrantPostcompose_inclusion]
    slice_lhs 1 2 => rw [hi]
    simp only [Category.assoc]
    rfl

end
end HigherToposTheory
