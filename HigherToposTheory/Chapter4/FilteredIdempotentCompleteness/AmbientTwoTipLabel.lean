module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedTwoTipCone
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientMarkedConeLabel
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedTwoTipCone
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedConeReplaceTip
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientOriginalFlagLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientMarkedConeLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {P : Type (u + 1)} [PartialOrder P]

private abbrev B (P : Type (u + 1)) [PartialOrder P] := oppositeFlags (WithTop P)
private abbrev C (P : Type (u + 1)) [PartialOrder P] := oppositeFlags (WithTop (WithTop P))
private abbrev D := ambientOppositeQuasicategories.{u}

private def twoTipLabelObj (q r : B (P := P) → D) (x : C (P := P)) : D := by
  rcases x with ⟨⟨x⟩⟩
  cases x with
  | top => exact r (coneTip P)
  | coe x => exact q (innerPoint x)

private def twoTipLabelValue (F G : MarkedSimplicialPresheafDiagram (B (P := P))) (η : F ⟶ G)
    (q r : B (P := P) → D)
    (e : ∀ x, F.value x ≅ ambientMarkedValue (q x))
    (j : ∀ x, G.value x ≅ ambientMarkedValue (r x)) (x : C (P := P)) :
    (markedTwoTipCone F G η).value x ≅ ambientMarkedValue (twoTipLabelObj q r x) := by
  rcases x with ⟨⟨x⟩⟩
  cases x with
  | top => exact j (coneTip P)
  | coe x => exact e (innerPoint x)

/-- The two-tip marked action gives a label in the actual ambient small
enrichment once its values have the prescribed representatives. -/
private def ambientTwoTipLabel (F G : MarkedSimplicialPresheafDiagram (B (P := P))) (η : F ⟶ G)
    (q r : B (P := P) → D)
    (e : ∀ x, F.value x ≅ ambientMarkedValue (q x))
    (j : ∀ x, G.value x ≅ ambientMarkedValue (r x)) : C (P := P) ⟶ D :=
  ambientLabelOfMarkedPresheaf (markedTwoTipCone F G η) (twoTipLabelObj q r) (twoTipLabelValue F G η q r e j)

private theorem collapseConeInclusion_map {n : SimplexCategoryᵒᵖ} {x y : B (P := P)}
    (f : SimplicialPresheafDiagram.H x y n) :
    SimplicialPresheafDiagram.mapH (twoTipCollapse (P := P))
      (SimplicialPresheafDiagram.mapH (coneFlagInclusion (WithTop P)) f) = f := by
  apply nerve.ext_of_isThin
  funext k
  change (((f.obj k).map (⟨fun p ↦ ↑p, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩ :
      WithTop P →o WithTop (WithTop P))).map (collapseTwoTips P)) = _
  rw [map_map]
  exact map_id _

open SimplicialPresheafDiagram in
set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ambientTwoTipLabel_inner
    (F G : MarkedSimplicialPresheafDiagram (B (P := P))) (η : F ⟶ G)
    (q r : B (P := P) → D)
    (e : ∀ x, F.value x ≅ ambientMarkedValue (q x))
    (j : ∀ x, G.value x ≅ ambientMarkedValue (r x)) :
    coneFlagInclusion (WithTop P) ≫ ambientTwoTipLabel F G η q r e j =
      ambientLabelOfMarkedPresheaf F q e := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change ((coneFlagInclusion (WithTop P)).map x y ≫
    (ambientTwoTipLabel F G η q r e j).map ((coneFlagInclusion (WithTop P)).obj x)
      ((coneFlagInclusion (WithTop P)).obj y)) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply eval_faithful
  simp only [comp_whiskerRight, Category.assoc, ambientTwoTipLabel, ambientLabelOfMarkedPresheaf, markedLabelHom_eval]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨f, v⟩
  let a := (e y).inv.hom.app n v
  let i := coneFlagInclusion (WithTop P)
  have action_eq : act (markedTwoTipCone F G η).diagram.presheaf (mapH i f) a =
      act F.diagram.presheaf f a := by
    unfold markedTwoTipCone
    change ((twoTipPresheaf F G η).action (i.obj x) (i.obj y)).app n (mapH i f, a) = _
    unfold twoTipPresheaf
    rw [SimplicialPresheaf.ofAction_action]
    change act F.diagram.presheaf (mapH (twoTipCollapse (P := P)) (mapH i f)) a = _
    rw [collapseConeInclusion_map]
    rfl
  exact congrArg ((e x).hom.hom.app n) action_eq


private def trialFlagLabelObj (φ : B (P := P) ⟶ D) (tip : D) (x : B (P := P)) : D := by
  rcases x with ⟨⟨x⟩⟩
  cases x with
  | top => exact tip
  | coe x => exact φ.obj (innerPoint ↑x)

private abbrev labelEval (φ : B (P := P) ⟶ D) :=
  (MarkedSimplicialPresheafDiagram.restrict φ).obj ambientMarkedEvaluation

private def trialFlagLabelValue (φ : B (P := P) ⟶ D) (tip : D) (T : MarkedSSet.{u+1})
    (a : globalMarkedConeCoend P (baseMarkedCone (labelEval φ)) ⟶ T)
    (e : T ≅ ambientMarkedValue tip) (x : B (P := P)) :
    (replaceMarkedConeTip (labelEval φ) T a).value x ≅ ambientMarkedValue (trialFlagLabelObj φ tip x) := by
  rcases x with ⟨⟨x⟩⟩
  cases x with
  | top => exact e
  | coe x => exact ambientRestrictionValueIso φ (innerPoint ↑x)

private abbrev comparisonFlagLabel (φ : B (P := P) ⟶ D) (tip : D) (T : MarkedSSet.{u+1})
    (a : globalMarkedConeCoend P (baseMarkedCone (labelEval φ)) ⟶ T)
    (e : T ≅ ambientMarkedValue tip) (b : T ⟶ (labelEval φ).value (coneTip P))
    (hb : a ≫ b = originalMarkedConeMap (labelEval φ)) : C (P := P) ⟶ D :=
  ambientTwoTipLabel (replaceMarkedConeTip (labelEval φ) T a) (labelEval φ)
    (replaceMarkedConeTipComparison (labelEval φ) T a b hb)
    (trialFlagLabelObj φ tip) φ.obj (trialFlagLabelValue φ tip T a e) (ambientRestrictionValueIso φ)


set_option backward.isDefEq.respectTransparency false in
private theorem collapseSkipInnerTip_map {n : SimplexCategoryᵒᵖ} {x y : B (P := P)}
    (f : SimplicialPresheafDiagram.H x y n) :
    SimplicialPresheafDiagram.mapH (twoTipCollapse (P := P))
      (SimplicialPresheafDiagram.mapH (oppositeFlagMap (skipInnerTip P)) f) ≍ f := by
  have h : (collapseTwoTips P).comp (skipInnerTip P) = OrderHom.id := by
    ext p
    cases p <;> rfl
  rcases x with ⟨⟨x⟩⟩
  rcases y with ⟨⟨y⟩⟩
  cases x <;> cases y <;> apply heq_of_eq <;> apply nerve.ext_of_isThin <;> funext k
  all_goals
    change (((f.obj k).map (skipInnerTip P)).map (collapseTwoTips P)) = _
    rw [map_map]
    ext z
    rw [mem_map]
    have he (w : WithTop P) : ((collapseTwoTips P).comp (skipInnerTip P)) w = w :=
      congrArg (fun f : WithTop P →o WithTop P ↦ f w) h
    exact ⟨fun ⟨w, hw, hz⟩ ↦ ((he w).symm.trans hz) ▸ hw, fun hz ↦ ⟨z, hz, he z⟩⟩

open SimplicialPresheafDiagram in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem comparisonFlagLabel_outer
    (φ : B (P := P) ⟶ D) (tip : D) (T : MarkedSSet.{u+1})
    (a : globalMarkedConeCoend P (baseMarkedCone (labelEval φ)) ⟶ T)
    (e : T ≅ ambientMarkedValue tip) (b : T ⟶ (labelEval φ).value (coneTip P))
    (hb : a ≫ b = originalMarkedConeMap (labelEval φ)) :
    oppositeFlagMap (skipInnerTip P) ≫ comparisonFlagLabel φ tip T a e b hb = φ := by
  refine Eq.trans ?_ (ambientLabelOfMarkedPresheaf_restrict φ)
  let F := replaceMarkedConeTip (labelEval φ) T a
  let G := labelEval φ
  let η : F ⟶ G := replaceMarkedConeTipComparison G T a b hb
  let i := oppositeFlagMap (skipInnerTip P)
  let V := ambientRestrictionValueIso φ
  let Ψ := comparisonFlagLabel φ tip T a e b hb
  have hmap (x y : B (P := P)) : (i ≫ Ψ).map x y =
      i.map x y ≫ Ψ.map (i.obj x) (i.obj y) := rfl
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
  · rcases x with ⟨⟨x⟩⟩
    cases x <;> rfl
  · rcases x with ⟨⟨x⟩⟩
    rcases y with ⟨⟨y⟩⟩
    cases x <;> cases y
    all_goals
      rw [hmap, eqToHom_refl, Category.comp_id]
      apply eval_faithful
      simp only [Ψ, comparisonFlagLabel, ambientTwoTipLabel, ambientLabelOfMarkedPresheaf]
      simp only [comp_whiskerRight, Category.assoc, markedLabelHom_eval]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, v⟩
    case top.top =>
      let w := (V (coneTip P)).inv.hom.app n v
      change (V (coneTip P)).hom.hom.app n
        (act (markedTwoTipCone F G η).diagram.presheaf (mapH i f) w) =
        (V (coneTip P)).hom.hom.app n (act G.diagram.presheaf f w)
      rw [tipFlag_eq_id f, act_id]
      apply congrArg ((V (coneTip P)).hom.hom.app n)
      change ((twoTipPresheaf F G η).action _ _).app _ (mapH i (lid (coneTip P) n), w) = _
      unfold twoTipPresheaf
      rw [SimplicialPresheaf.ofAction_action]
      rfl
    case top.coe y =>
      let w := (V (innerPoint ↑y)).inv.hom.app n v
      change (V (coneTip P)).hom.hom.app n
        (act (markedTwoTipCone F G η).diagram.presheaf (mapH i f) w) =
        (V (coneTip P)).hom.hom.app n (act G.diagram.presheaf f w)
      apply congrArg ((V (coneTip P)).hom.hom.app n)
      change ((twoTipPresheaf F G η).action _ _).app _ (mapH i f, w) = _
      unfold twoTipPresheaf
      rw [SimplicialPresheaf.ofAction_action]
      let k := mapH i f
      change act G.diagram.presheaf (mapH (twoTipCollapse (P := P)) k)
        ((component η.hom (innerPoint ↑y)).app n w) = _
      have hk : mapH (twoTipCollapse (P := P)) k = f := eq_of_heq (collapseSkipInnerTip_map f)
      have hw : (component η.hom (innerPoint ↑y)).app n w = w := by
        dsimp only [η, replaceMarkedConeTipComparison, component]
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        rfl
      rw [hk, hw]
      rfl
    case coe.top x => exact (stageToTipEmpty x n f).elim
    case coe.coe x y =>
      let w := (V (innerPoint ↑y)).inv.hom.app n v
      change (V (innerPoint ↑x)).hom.hom.app n
        (act (markedTwoTipCone F G η).diagram.presheaf (mapH i f) w) =
        (V (innerPoint ↑x)).hom.hom.app n (act G.diagram.presheaf f w)
      apply congrArg ((V (innerPoint ↑x)).hom.hom.app n)
      change ((twoTipPresheaf F G η).action _ _).app _ (mapH i f, w) = _
      unfold twoTipPresheaf
      rw [SimplicialPresheaf.ofAction_action]
      let k := mapH i f
      change act F.diagram.presheaf (mapH (twoTipCollapse (P := P)) k) w = _
      have hk : mapH (twoTipCollapse (P := P)) k = f := eq_of_heq (collapseSkipInnerTip_map f)
      rw [hk]
      change ((replaceTipPresheaf G T a).action _ _).app _ (f, w) = _
      unfold replaceTipPresheaf
      rw [SimplicialPresheaf.ofAction_action]
      rfl

end

end HigherToposTheory.EndpointChain
