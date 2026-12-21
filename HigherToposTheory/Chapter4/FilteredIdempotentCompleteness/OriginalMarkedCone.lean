module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeTrialModel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeTrialModel
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.GlobalFilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights

public section

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

open SimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram (markedExtensionHomEquiv)

variable {P : Type u} [PartialOrder P]

abbrev baseMarkedCone (G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) :
    MarkedSimplicialPresheafDiagram (oppositeFlags P) :=
  (MarkedSimplicialPresheafDiagram.restrict (coneFlagInclusion P)).obj G

abbrev markedConeCounit (G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) :
    (MarkedSimplicialPresheafDiagram.extend (coneFlagInclusion P)).obj (baseMarkedCone G) ⟶ G :=
  ((MarkedSimplicialPresheafDiagram.extendAdjunction (coneFlagInclusion P)).homEquiv _ _).symm (𝟙 _)

/-- The comparison from the actual flag coend to the chosen tip is the marked
enriched counit of restriction of the chosen cone. -/
def originalMarkedConeMap (G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) :
    globalMarkedConeCoend P (baseMarkedCone G) ⟶ G.value (coneTip P) :=
  ⟨component (markedConeCounit G).hom (coneTip P),
    fun he ↦ (markedConeCounit G).map_mem (coneTip P) he⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On each generator the comparison evaluates precisely the original action
of its full flag. -/
private theorem originalMarkedConeMap_generator
    (G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P)))
    {n : SimplexCategoryᵒᵖ} (x : oppositeFlags P)
    (h : H (coneTip P) ((coneFlagInclusion P).obj x) n)
    (v : ((baseMarkedCone G).value x).obj.obj n) :
    (originalMarkedConeMap G).hom.app n
        (Quot.mk (Balance (coneFlagInclusion P) (baseMarkedCone G).diagram.presheaf (coneTip P) n)
          ⟨x, h, v⟩) =
      act G.diagram.presheaf h v := by
  change (component (markedConeCounit G).hom (coneTip P)).app n (Quot.mk _ ⟨x, h, v⟩) = _
  have hC : (markedConeCounit G).hom = extensionLift (coneFlagInclusion P)
      (𝟙 (baseMarkedCone G).diagram) := by
    unfold markedConeCounit MarkedSimplicialPresheafDiagram.extendAdjunction
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    change ((SimplicialPresheafDiagram.extendAdjunction (coneFlagInclusion P)).homEquiv _ _).symm
      (MarkedSimplicialPresheafDiagram.Hom.hom (𝟙 (baseMarkedCone G))) = _
    unfold SimplicialPresheafDiagram.extendAdjunction
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  rw [hC]
  rw [extensionLift_component]
  change act G.diagram.presheaf h ((component (𝟙 (baseMarkedCone G).diagram) x).app n v) = _
  rw [component_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem globalBoundLeg_generator [CategoryTheory.IsFiltered P]
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P))
    (p : P) {n : SimplexCategoryᵒᵖ} (v : (F.value (op ⟨p⟩)).obj.obj n) :
    (globalBoundLeg F p).hom.app n v =
      Quot.mk (Balance (coneFlagInclusion P) F.diagram.presheaf (coneTip P) n)
        ⟨op ⟨p⟩, (Functor.const _).obj (edge (a := (p : WithTop P)) le_top), v⟩ := by
  let x := boundedMaximum p
  let H := boundedRestriction p F
  let h : (nerve (EndpointChain (↑(⟨p, le_rfl⟩ : Set.Iic p) : WithTop (Set.Iic p)) ⊤)).obj n :=
    (Functor.const _).obj (edge le_top)
  have hleg : globalBoundLeg F p =
      (boundedMarkedConeCoendSection p H ≫ boundedCoendToGlobal p F) := rfl
  rw [hleg, MarkedSSet.comp_hom, NatTrans.comp_app_apply]
  have hsection : (boundedMarkedConeCoendSection p H).hom.app n v =
      Quot.mk (Balance (coneFlagInclusion (Set.Iic p)) H.diagram.presheaf (coneTip (Set.Iic p)) n)
        ⟨x, h, v⟩ := rfl
  refine (congrArg ((boundedCoendToGlobal p F).hom.app n) hsection).trans ?_
  change Quot.mk (Balance (coneFlagInclusion P) F.diagram.presheaf (coneTip P) n)
    ⟨(boundedFlagInclusion p).obj x, (boundedConeWeightMap p x).app n h,
      (component (𝟙 H.diagram) x).app n v⟩ = _
  rw [component_id]
  have he : (boundedConeWeightMap p x).app n h =
      (Functor.const _).obj (edge (a := (p : WithTop P)) le_top) := by
    apply nerve.ext_of_isThin
    funext k
    change (edge le_top).map (boundedConeFlagEmbedding p).toOrderHom = edge le_top
    ext z
    rw [mem_map, mem_edge]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_edge] at hz
      rcases hz with hz | hz <;> subst z <;> simp
    · rintro (rfl | rfl)
      · exact ⟨↑(⟨p, le_rfl⟩ : Set.Iic p), left _, rfl⟩
      · exact ⟨⊤, right _, rfl⟩
  rw [he]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The genuine bounded-to-global leg followed by the counit acts by the
original two-endpoint flag toward the chosen tip. -/
private theorem globalBoundLeg_originalMarkedConeMap [CategoryTheory.IsFiltered P]
    (G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P)))
    (p : P) {n : SimplexCategoryᵒᵖ} (v : ((baseMarkedCone G).value (op ⟨p⟩)).obj.obj n) :
    (globalBoundLeg (baseMarkedCone G) p ≫ originalMarkedConeMap G).hom.app n v =
      act G.diagram.presheaf ((Functor.const _).obj (edge (a := (p : WithTop P)) le_top)) v := by
  rw [MarkedSSet.comp_hom, NatTrans.comp_app_apply, globalBoundLeg_generator,
    originalMarkedConeMap_generator]

/-- Pull back the ambient marked evaluation along the label of the original
coherent cone. -/
def markedPresheafFromTopFlagCone (Q : Type (u + 1)) [PartialOrder Q]
    (c : simplicialLeftCone (nerve Q).op ⟶ ambientOppositeCatInfinity.{u}) :
    MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop Q)) :=
  (MarkedSimplicialPresheafDiagram.restrict (labelFromTopFlagCone Q c)).obj ambientMarkedEvaluation

end

end HigherToposTheory.EndpointChain
