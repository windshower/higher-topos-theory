module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientMarkedConeLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientMarkedConeLabel
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {B : SmallSimplicialCategory.{u+1}}

private def ambientRestrictionValueIso (φ : B ⟶ ambientOppositeQuasicategories.{u}) (x : B) :
    ((MarkedSimplicialPresheafDiagram.restrict φ).obj ambientMarkedEvaluation).value x ≅
      ambientMarkedValue (φ.obj x) := by
  rw [MarkedSimplicialPresheafDiagram.restrict_value]
  exact Iso.refl _

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ambientLabelOfMarkedPresheaf_restrict
    (φ : B ⟶ ambientOppositeQuasicategories.{u}) :
    ambientLabelOfMarkedPresheaf ((MarkedSimplicialPresheafDiagram.restrict φ).obj
      ambientMarkedEvaluation) φ.obj (ambientRestrictionValueIso φ) = φ := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change markedLabelHom _ φ.obj (ambientRestrictionValueIso φ) x y ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply eval_faithful
  rw [markedLabelHom_eval]
  change (_ ◁ 𝟙 _) ≫ ((SimplicialPresheafDiagram.restrict φ).obj
    ambientMarkedEvaluation.diagram).presheaf.action x y ≫ 𝟙 _ = _
  rw [whiskerLeft_id, Category.id_comp, Category.comp_id, SimplicialPresheafDiagram.restrict_action]
  unfold SimplicialPresheafDiagram.restrictionAction
  have h := SimplicialPresheaf.ofAction_action (fun x ↦ (ambientMarkedValue x).obj)
    eval eval_id eval_comp (φ.obj x) (φ.obj y)
  exact congrArg (φ.map x y ▷ (ambientMarkedValue (φ.obj y)).obj ≫ ·) h

end

end HigherToposTheory.EndpointChain
