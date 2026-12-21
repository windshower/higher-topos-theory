module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TrialLegReadback
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientMarkedConeLabel
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedConeReplaceTip
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TrialLegReadback
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientMarkedConeLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedConeReplaceTip
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.CoconeComponentsRetract
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

private abbrev liftS := SSet.uliftFunctor.{u+1,u}

private theorem unitHomVertex_map {X Y : SSet.{u}} (f : X ⟶ Y) (s : X _⦋0⦌) :
    (SSet.unitHomEquiv Y).symm (f.app (op ⦋0⦌) s) = (SSet.unitHomEquiv X).symm s ≫ f := by
  apply (SSet.unitHomEquiv Y).injective
  rw [Equiv.apply_symm_apply]
  change f.app (op ⦋0⦌) s =
      f.app (op ⦋0⦌) ((SSet.unitHomEquiv X) ((SSet.unitHomEquiv X).symm s))
  rw [Equiv.apply_symm_apply]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ambientMarkedLabel_vertex_apply {B : SmallSimplicialCategory.{u+1}}
    (F : MarkedSimplicialPresheafDiagram B) (a : B → ambientOppositeQuasicategories.{u})
    (e : ∀ x, F.value x ≅ ambientMarkedValue (a x))
    {x y : B} (s : (x ⟶[SSet.{u+1}] y) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (v : (ambientMarkedValue (a y)).obj.obj n) :
    let L := ambientLabelOfMarkedPresheaf F a e
    (liftS.map (ambientOppositeHomVertexMap ((L.map x y).app (op ⦋0⦌) s))).app n v =
      (e x).hom.hom.app n (SimplicialPresheafDiagram.act F.diagram.presheaf
        ((x ⟶[SSet.{u+1}] y).map (SimplexCategory.const n.unop ⦋0⦌ 0).op s)
        ((e y).inv.hom.app n v)) := by
  intro L
  rw [ambientOppositeHomVertexMap_lift, unitHomVertex_map, comp_whiskerRight]
  simp only [Category.assoc]
  change ((λ_ _).inv ≫ (SSet.unitHomEquiv _).symm s ▷ _ ≫
    markedLabelHom F a e x y ▷ _ ≫ eval (a x) (a y)).app n v = _
  rw [markedLabelHom_eval]
  rfl


variable {P : Type (u + 1)} [PartialOrder P] [CategoryTheory.IsFiltered P]

private abbrev B := oppositeFlags (WithTop P)

set_option backward.isDefEq.respectTransparency false in
private theorem trialEndpointFlag_evaluation
    (G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) (T : MarkedSSet.{u+1})
    (a : globalMarkedConeCoend P (baseMarkedCone G) ⟶ T)
    (v : oppositeFlags (WithTop P) → ambientOppositeQuasicategories.{u})
    (e : ∀ x, (replaceMarkedConeTip G T a).value x ≅ ambientMarkedValue (v x)) (p : P) :
    let L := ambientLabelOfMarkedPresheaf (replaceMarkedConeTip G T a) v e
    liftS.map (ambientOppositeHomVertexMap
      ((L.map (flagTip (P := P)) (flagStage p)).app (op ⦋0⦌)
        ((CategoryTheory.Functor.const _).obj (edge (a := (p : WithTop P)) le_top)))) =
      (e (flagStage p)).inv.hom ≫ (globalBoundLeg (baseMarkedCone G) p ≫ a).hom ≫
        (e (flagTip (P := P))).hom.hom := by
  intro L
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro w
  let x := flagTip (P := P)
  let y := flagStage p
  let s : (x ⟶[SSet.{u+1}] y) _⦋0⦌ :=
    (CategoryTheory.Functor.const _).obj (edge (a := (p : WithTop P)) le_top)
  have hs : (x ⟶[SSet.{u+1}] y).map (SimplexCategory.const n.unop ⦋0⦌ 0).op s =
      (CategoryTheory.Functor.const _).obj (edge (a := (p : WithTop P)) le_top) := by
    apply nerve.ext_of_isThin
    rfl
  rw [ambientMarkedLabel_vertex_apply (replaceMarkedConeTip G T a) v e s n w]
  exact congrArg ((e x).hom.hom.app n) ((congrArg
    (fun f ↦ SimplicialPresheafDiagram.act (replaceMarkedConeTip G T a).diagram.presheaf f
      ((e y).inv.hom.app n w)) hs).trans
    (replaceMarkedConeTip_boundLeg G T a p ((e y).inv.hom.app n w)))

end

end HigherToposTheory.EndpointChain
