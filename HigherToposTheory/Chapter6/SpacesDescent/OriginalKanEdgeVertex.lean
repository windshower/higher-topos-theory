module

import all HigherToposTheory.Chapter6.SpacesDescent.KanBifibrantPostcompose
import all HigherToposTheory.Chapter6.BifibrantSliceNerve

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open BifibrantSliceNerve

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}

local instance (priority := 2000) originalKanEdgeVertexSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance originalKanEdgeVertexKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

variable {X Y : V} (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y)
  (f : X ⟶ Y)

local notation "apexY" => liftedApex V Y hY
local notation "G" => strictFibers apexY
local notation "B" => DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} V)

/-- The vertex of the iterated strict comparison names the exact coherent
nerve edge of the Kan-map representative. -/
theorem strictKanEdge_vertex :
    letI := (G).enrichment
    let p := EnrichedOver.nervePoint.{u+1,u+1} (ForgetEnrichment.of W apexY)
    let q := EnrichedOver.nervePoint.{u+1,u+1} (Over.mk (liftedKanArrow hX hY f)) ≫ (G).nerveComparison
    let e := (coherentNerveEdgeOfPoint (C := B) (eHomEquiv W (liftedKanArrow hX hY f))).val
    overcategoryConeDiagram p (SSet.yonedaEquiv q) = (simplicialJoinStdIso 0 0).hom ≫ e := by
  let := (G).enrichment
  dsimp only
  rw [SSet.yonedaEquiv_comp]
  erw [objectVertex_nervePoint (Over.mk (liftedKanArrow hX hY f))]
  exact comparison_vertex_joinedEdge apexY (Over.mk (liftedKanArrow hX hY f))

end
end HigherToposTheory
