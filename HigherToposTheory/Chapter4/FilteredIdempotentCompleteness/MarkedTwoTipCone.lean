module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.OriginalMarkedCone
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.OriginalMarkedCone
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

set_option maxHeartbeats 1200000

noncomputable section

open SimplicialPresheafDiagram

variable {P : Type u} [PartialOrder P]


private abbrev W (P : Type u) := WithTop (WithTop P)
private abbrev innerPoint (x : WithTop P) : oppositeFlags (WithTop P) := op ⟨x⟩
private abbrev twoPoint (x : W (P := P)) : oppositeFlags (W (P := P)) := op ⟨x⟩

private def collapseTwoTips (P : Type u) [PartialOrder P] : WithTop (WithTop P) →o WithTop P :=
  ⟨fun x ↦ x.untopD ⊤, by
    intro x y h
    cases x <;> cases y <;> simp_all [WithTop.untopD]⟩

private abbrev twoTipCollapse := oppositeFlagMap (collapseTwoTips P)

private def twoTipValue (F G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P)))
    (x : W (P := P)) : MarkedSSet.{u} := by
  cases x with
  | none => exact G.value (coneTip P)
  | some x => exact F.value (innerPoint x)

private theorem noCrossToOuterTip (x : WithTop P) {n : SimplexCategoryᵒᵖ}
    (f : H (twoPoint ↑x) (twoPoint (⊤ : W (P := P))) n) : False :=
  WithTop.not_top_le_coe x ((f.obj 0).bounds (f.obj 0).left).2

set_option backward.isDefEq.respectTransparency false in
private def twoTipAction
    (F G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) (η : F ⟶ G)
    {x y : W (P := P)} {n : SimplexCategoryᵒᵖ}
    (f : H (twoPoint x) (twoPoint y) n) (v : (twoTipValue F G y).obj.obj n) :
    (twoTipValue F G x).obj.obj n :=
  match x, y with
  | Option.none, Option.none => v
  | Option.none, Option.some y =>
    act G.diagram.presheaf (mapH (twoTipCollapse (P := P)) f) ((component η.hom (innerPoint y)).app n v)
  | Option.some x, Option.none => (noCrossToOuterTip x f).elim
  | Option.some _, Option.some _ => act F.diagram.presheaf (mapH (twoTipCollapse (P := P)) f) v

set_option backward.isDefEq.respectTransparency false in
private theorem twoTipActionMap_nat
    (F G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) (η : F ⟶ G)
    {x y : W (P := P)} {m n : SimplexCategoryᵒᵖ} (d : m ⟶ n)
    (f : H (twoPoint x) (twoPoint y) m) (v : (twoTipValue F G y).obj.obj m) :
    twoTipAction F G η ((twoPoint x ⟶[SSet.{u}] twoPoint y).map d f)
        ((twoTipValue F G y).obj.map d v) =
      (twoTipValue F G x).obj.map d (twoTipAction F G η f v) := by
  cases x <;> cases y
  case none.none => rfl
  case none.some y =>
    have hf := ((twoTipCollapse (P := P)).map (twoPoint (⊤ : W (P := P))) (twoPoint ↑y)).naturality_apply d f
    have hv := (component η.hom (innerPoint y)).naturality_apply d v
    exact (congrArg₂ (act G.diagram.presheaf) hf hv).trans (act_map G.diagram.presheaf d _ _).symm
  case some.none x => exact (noCrossToOuterTip x f).elim
  case some.some x y =>
    have hf := ((twoTipCollapse (P := P)).map (twoPoint ↑x) (twoPoint ↑y)).naturality_apply d f
    exact (congrArg (fun k ↦ act F.diagram.presheaf k ((F.value (innerPoint y)).obj.map d v)) hf).trans
      (act_map F.diagram.presheaf d _ _).symm

private def twoTipActionMap
    (F G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) (η : F ⟶ G)
    (x y : oppositeFlags (W (P := P))) :
    (x ⟶[SSet.{u}] y) ⊗ (twoTipValue F G y.unop.val).obj ⟶ (twoTipValue F G x.unop.val).obj where
  app n := ↾fun pair ↦ twoTipAction F G η pair.1 pair.2
  naturality m n d := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    exact twoTipActionMap_nat F G η d f v

private theorem allTipFlag_eq_id {n : SimplexCategoryᵒᵖ}
    (f : H (twoPoint (⊤ : W (P := P))) (twoPoint (⊤ : W (P := P))) n) :
    f = lid (twoPoint (⊤ : W (P := P))) n := by
  apply nerve.ext_of_isThin
  funext k
  exact (f.obj k).eq_single.trans (((lid (twoPoint (⊤ : W (P := P))) n).obj k).eq_single).symm

set_option backward.isDefEq.respectTransparency false in
private theorem twoTipAction_id
    (F G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) (η : F ⟶ G)
    (x : W (P := P)) {n : SimplexCategoryᵒᵖ} (v : (twoTipValue F G x).obj.obj n) :
    twoTipAction F G η (lid (twoPoint x) n) v = v := by
  cases x
  · rfl
  · rename_i x
    change act F.diagram.presheaf (mapH (twoTipCollapse (P := P))
      (lid (twoPoint (Option.some x : W P)) n)) v = v
    rw [mapH_id, act_id]

set_option backward.isDefEq.respectTransparency false in
private theorem twoTipAction_comp
    (F G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) (η : F ⟶ G)
    (x y z : W (P := P)) {n : SimplexCategoryᵒᵖ} (f : H (twoPoint x) (twoPoint y) n)
    (g : H (twoPoint y) (twoPoint z) n) (v : (twoTipValue F G z).obj.obj n) :
    twoTipAction F G η (SimplicialPresheafDiagram.comp f g) v =
      twoTipAction F G η f (twoTipAction F G η g v) := by
  cases x <;> cases y <;> cases z
  case none.none.none => rfl
  case none.none.some z =>
    have h := (congrArg (fun k ↦ SimplicialPresheafDiagram.comp k g) (allTipFlag_eq_id f)).trans
      (comp_lid g)
    rw [h]
    rfl
  case none.some.none y => exact (noCrossToOuterTip y g).elim
  case none.some.some y z =>
    let i := twoTipCollapse (P := P)
    change act G.diagram.presheaf (mapH i (SimplicialPresheafDiagram.comp f g))
        ((component η.hom (innerPoint z)).app n v) =
      act G.diagram.presheaf (mapH i f) ((component η.hom (innerPoint y)).app n
        (act F.diagram.presheaf (mapH i g) v))
    rw [mapH_comp, act_comp, mapValue_act]
    rfl
  case some.none.none x => exact (noCrossToOuterTip x f).elim
  case some.none.some x z => exact (noCrossToOuterTip x f).elim
  case some.some.none x y => exact (noCrossToOuterTip y g).elim
  case some.some.some x y z =>
    let i := twoTipCollapse (P := P)
    change act F.diagram.presheaf (mapH i (SimplicialPresheafDiagram.comp f g)) v =
      act F.diagram.presheaf (mapH i f) (act F.diagram.presheaf (mapH i g) v)
    rw [mapH_comp, act_comp]

set_option backward.isDefEq.respectTransparency false in
private def twoTipPresheaf
    (F G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) (η : F ⟶ G) :
    SimplicialPresheaf (oppositeFlags (W (P := P))) :=
  SimplicialPresheaf.ofAction (fun x ↦ (twoTipValue F G x.unop.val).obj)
    (twoTipActionMap F G η) (fun x ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      exact twoTipAction_id F G η x.unop.val)
    (fun x y z ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, v⟩
      exact twoTipAction_comp F G η x.unop.val y.unop.val z.unop.val f g v)

set_option backward.isDefEq.respectTransparency false in
/-- A marked enriched transformation determines a coherent double cone.
The new tip takes the target value, and the remaining flags use the
source cone action. -/
def markedTwoTipCone
    (F G : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) (η : F ⟶ G) :
    MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop (WithTop P))) where
  diagram := ⟨twoTipPresheaf F G η⟩
  marked x := (twoTipValue F G x.unop.val).marked
  const_mem x := (twoTipValue F G x.unop.val).const_mem
  action_mem {x y} h {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq]
    change lift h e ≫ (twoTipPresheaf F G η).action x y ∈ _
    unfold twoTipPresheaf
    rw [SimplicialPresheaf.ofAction_action]
    rcases x with ⟨⟨x⟩⟩
    rcases y with ⟨⟨y⟩⟩
    cases x <;> cases y
    case top.top =>
      have hval : lift h e ≫ twoTipActionMap F G η (twoPoint (⊤ : W P)) (twoPoint (⊤ : W P)) = e := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        rfl
      rwa [hval]
    case top.coe y =>
      let i := twoTipCollapse (P := P)
      let h' := h ≫ i.map (twoPoint ⊤) (twoPoint (Option.some y))
      let e' := e ≫ component η.hom (innerPoint y)
      have hval : lift h e ≫ twoTipActionMap F G η (twoPoint (⊤ : W P)) (twoPoint (Option.some y)) =
          G.diagram.presheaf.translateSimplex h' e' := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
        change act G.diagram.presheaf (mapH i (SSet.yonedaEquiv h))
          ((component η.hom (innerPoint y)).app _ (SSet.yonedaEquiv e)) =
          act G.diagram.presheaf (SSet.yonedaEquiv h') (SSet.yonedaEquiv e')
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        rfl
      change lift h e ≫ twoTipActionMap F G η (twoPoint (⊤ : W P)) (twoPoint (Option.some y)) ∈
        G.marked (coneTip P)
      exact hval.symm ▸ G.action_mem h' (η.map_mem (innerPoint y) he)
    case coe.top x => exact (noCrossToOuterTip x (SSet.yonedaEquiv h)).elim
    case coe.coe x y =>
      let i := twoTipCollapse (P := P)
      let h' := h ≫ i.map (twoPoint (Option.some x)) (twoPoint (Option.some y))
      have hval : lift h e ≫ twoTipActionMap F G η (twoPoint (Option.some x)) (twoPoint (Option.some y)) =
          F.diagram.presheaf.translateSimplex h' e := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
        change act F.diagram.presheaf (mapH i (SSet.yonedaEquiv h)) (SSet.yonedaEquiv e) =
          act F.diagram.presheaf (SSet.yonedaEquiv h') (SSet.yonedaEquiv e)
        rw [SSet.yonedaEquiv_comp]
        rfl
      change lift h e ≫ twoTipActionMap F G η (twoPoint (Option.some x)) (twoPoint (Option.some y)) ∈
        F.marked (innerPoint x)
      exact hval.symm ▸ F.action_mem h' he


end

end HigherToposTheory.EndpointChain
