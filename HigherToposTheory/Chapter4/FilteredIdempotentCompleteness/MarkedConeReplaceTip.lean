module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.OriginalMarkedCone
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.OriginalMarkedCone
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.GlobalFilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeCoend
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

private abbrev A (P : Type u) [PartialOrder P] := oppositeFlags (WithTop P)
private abbrev pt (x : WithTop P) : A P := op ⟨x⟩

private def properConeEmbedding : P ↪o WithTop P where
  toFun := Option.some
  inj' := WithTop.coe_injective
  map_rel_iff' := WithTop.coe_le_coe

private def preimageStageFlag {x y : P} {n : SimplexCategoryᵒᵖ}
    (f : H (pt (↑x : WithTop P)) (pt (↑y : WithTop P)) n) :
    H (C := oppositeFlags P) (op ⟨x⟩) (op ⟨y⟩) n := by
  let e : P ↪o WithTop P := properConeEmbedding
  exact { obj := fun k ↦ preimageFlag e (f.obj k)
          map := fun a ↦ homOfLE (preimageFlag_mono e (f.map a).le) }

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem preimageStageFlag_map {x y : P} {n : SimplexCategoryᵒᵖ}
    (f : H (pt (↑x : WithTop P)) (pt (↑y : WithTop P)) n) :
    mapH (coneFlagInclusion P) (preimageStageFlag f) = f := by
  apply nerve.ext_of_isThin
  funext k
  let e : P ↪o WithTop P := properConeEmbedding
  change (preimageFlag e (a := y) (b := x) (f.obj k)).map e.toOrderHom = f.obj k
  apply preimageFlag_image
  intro t ht
  cases t with
  | top =>
    exact (WithTop.not_top_le_coe _ ((f.obj k).bounds ht).2).elim
  | coe t => exact ⟨t, rfl⟩

private theorem stageToTipEmpty (p : P) (n : SimplexCategoryᵒᵖ)
    (f : H (pt (↑p : WithTop P)) (coneTip P) n) : False :=
  WithTop.not_top_le_coe p ((f.obj 0).bounds (f.obj 0).left).2

private theorem tipFlag_eq_id {n : SimplexCategoryᵒᵖ}
    (f : H (coneTip P) (coneTip P) n) : f = lid (coneTip P) n := by
  apply nerve.ext_of_isThin
  funext k
  exact ((f.obj k).eq_single).trans (((lid (coneTip P) n).obj k).eq_single).symm

private def newTipValue (originalDiagram : MarkedSimplicialPresheafDiagram (A P))
    (trialTip : MarkedSSet.{u}) (x : WithTop P) : MarkedSSet.{u} := by
  cases x with
  | top => exact trialTip
  | coe p => exact originalDiagram.value (pt (↑p : WithTop P))

private def attachTipAction
    (originalDiagram : MarkedSimplicialPresheafDiagram (A P)) (trialTip : MarkedSSet.{u})
    (trialMap : globalMarkedConeCoend P (baseMarkedCone originalDiagram) ⟶ trialTip)
    {x y : WithTop P} {n : SimplexCategoryᵒᵖ}
    (f : H (pt x) (pt y) n) (v : (newTipValue originalDiagram trialTip y).obj.obj n) :
    (newTipValue originalDiagram trialTip x).obj.obj n :=
  match x, y with
  | Option.none, Option.none => v
  | Option.none, Option.some y =>
    trialMap.hom.app n (Quot.mk (Balance (coneFlagInclusion P)
      (baseMarkedCone originalDiagram).diagram.presheaf (coneTip P) n) ⟨op ⟨y⟩, f, v⟩)
  | Option.some x, Option.none => (stageToTipEmpty x n f).elim
  | Option.some _, Option.some _ => act originalDiagram.diagram.presheaf f v

set_option backward.isDefEq.respectTransparency false in
private def attachTipActionMap
    (originalDiagram : MarkedSimplicialPresheafDiagram (A P)) (trialTip : MarkedSSet.{u})
    (trialMap : globalMarkedConeCoend P (baseMarkedCone originalDiagram) ⟶ trialTip) (x y : A P) :
    (x ⟶[SSet.{u}] y) ⊗ (newTipValue originalDiagram trialTip y.unop.val).obj ⟶
      (newTipValue originalDiagram trialTip x.unop.val).obj where
  app n := ↾fun uv ↦ attachTipAction originalDiagram trialTip trialMap uv.1 uv.2
  naturality m n d := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    change attachTipAction originalDiagram trialTip trialMap ((x ⟶[SSet.{u}] y).map d f)
      ((newTipValue originalDiagram trialTip y.unop.val).obj.map d v) =
      (newTipValue originalDiagram trialTip x.unop.val).obj.map d (attachTipAction originalDiagram trialTip trialMap f v)
    rcases x with ⟨⟨x⟩⟩
    rcases y with ⟨⟨y⟩⟩
    cases x <;> cases y
    case top.top => rfl
    case top.coe y =>
      exact trialMap.hom.naturality_apply d (Quot.mk _ ⟨op ⟨y⟩, f, v⟩)
    case coe.top x => exact (stageToTipEmpty x m f).elim
    case coe.coe x y => exact (act_map originalDiagram.diagram.presheaf
      (x := pt (↑x : WithTop P)) (y := pt (↑y : WithTop P)) d f v).symm

private theorem attachTipAction_id
    (originalDiagram : MarkedSimplicialPresheafDiagram (A P)) (trialTip : MarkedSSet.{u})
    (trialMap : globalMarkedConeCoend P (baseMarkedCone originalDiagram) ⟶ trialTip) {n : SimplexCategoryᵒᵖ} (x : WithTop P)
    (v : (newTipValue originalDiagram trialTip x).obj.obj n) :
    attachTipAction originalDiagram trialTip trialMap (lid (pt x) n) v = v := by
  cases x
  · rfl
  · exact act_id originalDiagram.diagram.presheaf _ v

set_option backward.isDefEq.respectTransparency false in
private theorem attachTipAction_comp
    (originalDiagram : MarkedSimplicialPresheafDiagram (A P)) (trialTip : MarkedSSet.{u})
    (trialMap : globalMarkedConeCoend P (baseMarkedCone originalDiagram) ⟶ trialTip) {n : SimplexCategoryᵒᵖ} (x y z : WithTop P)
    (f : H (pt x) (pt y) n) (g : H (pt y) (pt z) n)
    (v : (newTipValue originalDiagram trialTip z).obj.obj n) :
    attachTipAction originalDiagram trialTip trialMap (SimplicialPresheafDiagram.comp f g) v = attachTipAction originalDiagram trialTip trialMap f (attachTipAction originalDiagram trialTip trialMap g v) := by
  cases x <;> cases y <;> cases z
  case top.top.top => rfl
  case top.top.coe z =>
    rw [tipFlag_eq_id f, comp_lid]
    rfl
  case top.coe.top y => exact (stageToTipEmpty y n g).elim
  case top.coe.coe y z =>
    let h := preimageStageFlag g
    have hh : mapH (coneFlagInclusion P) h = g := preimageStageFlag_map g
    change trialMap.hom.app n (Quot.mk _ ⟨op ⟨z⟩, SimplicialPresheafDiagram.comp f g, v⟩) =
      trialMap.hom.app n (Quot.mk _ ⟨op ⟨y⟩, f, act originalDiagram.diagram.presheaf g v⟩)
    rw [← hh]
    apply congrArg (trialMap.hom.app n)
    let F := (baseMarkedCone originalDiagram).diagram.presheaf
    have hv := restrict_act (coneFlagInclusion P) originalDiagram.diagram h v
    calc
      _ = Quot.mk _ ⟨op ⟨y⟩, f, act F h v⟩ :=
        (Quot.sound (Balance.step (i := coneFlagInclusion P) (F := F) f h v)).symm
      _ = _ := congrArg (fun w ↦ Quot.mk (Balance (coneFlagInclusion P) F (coneTip P) n) ⟨op ⟨y⟩, f, w⟩) hv
  case coe.top.top x => exact (stageToTipEmpty x n f).elim
  case coe.top.coe x z => exact (stageToTipEmpty x n f).elim
  case coe.coe.top x y => exact (stageToTipEmpty y n g).elim
  case coe.coe.coe x y z => exact act_comp originalDiagram.diagram.presheaf f g v

set_option backward.isDefEq.respectTransparency false in
private def replaceTipPresheaf
    (originalDiagram : MarkedSimplicialPresheafDiagram (A P)) (trialTip : MarkedSSet.{u})
    (trialMap : globalMarkedConeCoend P (baseMarkedCone originalDiagram) ⟶ trialTip) : SimplicialPresheaf (oppositeFlags (WithTop P)) :=
  SimplicialPresheaf.ofAction (fun x ↦ (newTipValue originalDiagram trialTip x.unop.val).obj)
    (attachTipActionMap originalDiagram trialTip trialMap) (fun x ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      exact attachTipAction_id originalDiagram trialTip trialMap x.unop.val)
    (fun x y z ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, v⟩
      exact attachTipAction_comp originalDiagram trialTip trialMap x.unop.val y.unop.val z.unop.val f g v)

set_option backward.isDefEq.respectTransparency false in
/-- Replace only the cone tip by a marked object receiving the actual flag
coend. The balance relation supplies the mixed associativity law. -/
def replaceMarkedConeTip
    (originalDiagram : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P))) (trialTip : MarkedSSet.{u})
    (trialMap : globalMarkedConeCoend P (baseMarkedCone originalDiagram) ⟶ trialTip) : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P)) where
  diagram := ⟨replaceTipPresheaf originalDiagram trialTip trialMap⟩
  marked x := (newTipValue originalDiagram trialTip x.unop.val).marked
  const_mem x := (newTipValue originalDiagram trialTip x.unop.val).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq]
    change lift g e ≫ (replaceTipPresheaf originalDiagram trialTip trialMap).action x y ∈ _
    unfold replaceTipPresheaf
    rw [SimplicialPresheaf.ofAction_action]
    rcases x with ⟨⟨x⟩⟩
    rcases y with ⟨⟨y⟩⟩
    cases x <;> cases y
    case top.top =>
      have h : lift g e ≫ attachTipActionMap originalDiagram trialTip trialMap (coneTip P) (coneTip P) = e := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        rfl
      rwa [h]
    case top.coe y =>
      let i := coneFlagInclusion P
      let F := baseMarkedCone originalDiagram
      let w : (Δ[1] : SSet.{u}) ⟶ (globalMarkedConeCoend P F).obj := SSet.yonedaEquiv.symm (Quot.mk (Balance i F.diagram.presheaf (coneTip P) (op ⦋1⦌))
        ⟨op ⟨y⟩, SSet.yonedaEquiv g, SSet.yonedaEquiv e⟩)
      have hw : w ∈ (globalMarkedConeCoend P F).marked :=
        (extensionMarked_iff_generator i F _).2
          ⟨op ⟨y⟩, SSet.yonedaEquiv g, e, he, Equiv.apply_symm_apply _ _⟩
      have h : lift g e ≫ attachTipActionMap originalDiagram trialTip trialMap (coneTip P) (pt ↑y) = w ≫ trialMap.hom := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        change trialMap.hom.app _ (Quot.mk _ ⟨op ⟨y⟩, SSet.yonedaEquiv g, SSet.yonedaEquiv e⟩) =
          trialMap.hom.app _ (SSet.yonedaEquiv w)
        rw [Equiv.apply_symm_apply]
      rw [h]
      exact trialMap.map_mem hw
    case coe.top x => exact (stageToTipEmpty x _ (SSet.yonedaEquiv g)).elim
    case coe.coe x y =>
      have h : attachTipActionMap originalDiagram trialTip trialMap (pt ↑x) (pt ↑y) = originalDiagram.diagram.presheaf.action (pt ↑x) (pt ↑y) := by
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        rintro ⟨f, v⟩
        rfl
      rw [h]
      change lift g e ≫ originalDiagram.diagram.presheaf.action (pt ↑x) (pt ↑y) ∈
        originalDiagram.marked (pt ↑x)
      have hv := originalDiagram.action_mem (x := pt ↑x) (y := pt ↑y) g he
      rw [SimplicialPresheaf.translateSimplex_eq] at hv
      exact hv

private def replaceTipComponent
    (originalDiagram : MarkedSimplicialPresheafDiagram (A P)) (trialTip : MarkedSSet.{u})
    (b : trialTip ⟶ originalDiagram.value (coneTip P)) (x : WithTop P) :
    newTipValue originalDiagram trialTip x ⟶ originalDiagram.value (pt x) := by
  cases x with
  | top => exact b
  | coe x => exact 𝟙 (originalDiagram.value (pt ↑x))

set_option backward.isDefEq.respectTransparency false in
private theorem replaceTipComponent_act
    (originalDiagram : MarkedSimplicialPresheafDiagram (A P)) (trialTip : MarkedSSet.{u})
    (trialMap : globalMarkedConeCoend P (baseMarkedCone originalDiagram) ⟶ trialTip)
    (b : trialTip ⟶ originalDiagram.value (coneTip P))
    (hb : trialMap ≫ b = originalMarkedConeMap originalDiagram)
    (x y : WithTop P) {n : SimplexCategoryᵒᵖ}
    (f : H (pt x) (pt y) n) (v : (newTipValue originalDiagram trialTip y).obj.obj n) :
    (replaceTipComponent originalDiagram trialTip b x).hom.app n
        (attachTipAction originalDiagram trialTip trialMap f v) =
      act originalDiagram.diagram.presheaf f ((replaceTipComponent originalDiagram trialTip b y).hom.app n v) := by
  cases x <;> cases y
  case top.top =>
    rw [tipFlag_eq_id f]
    exact (act_id originalDiagram.diagram.presheaf (coneTip P) (b.hom.app n v)).symm
  case top.coe y =>
    let w := Quot.mk (Balance (coneFlagInclusion P) (baseMarkedCone originalDiagram).diagram.presheaf
      (coneTip P) n) ⟨op ⟨y⟩, f, v⟩
    change (trialMap ≫ b).hom.app n w = act originalDiagram.diagram.presheaf f v
    exact (congrArg (fun m ↦ m.hom.app n w) hb).trans (originalMarkedConeMap_generator originalDiagram (op ⟨y⟩) f v)
  case coe.top x => exact (stageToTipEmpty x n f).elim
  case coe.coe x y => rfl

set_option backward.isDefEq.respectTransparency false in
/-- A map of tips commuting with the flag coend map extends to an actual
marked enriched transformation. Its components at the original stages
are the identities. -/
def replaceMarkedConeTipComparison
    (originalDiagram : MarkedSimplicialPresheafDiagram (oppositeFlags (WithTop P)))
    (trialTip : MarkedSSet.{u})
    (trialMap : globalMarkedConeCoend P (baseMarkedCone originalDiagram) ⟶ trialTip)
    (b : trialTip ⟶ originalDiagram.value (coneTip P))
    (hb : trialMap ≫ b = originalMarkedConeMap originalDiagram) :
    replaceMarkedConeTip originalDiagram trialTip trialMap ⟶ originalDiagram := by
  let v := fun x : oppositeFlags (WithTop P) ↦ replaceTipComponent originalDiagram trialTip b x.unop.val
  let T : (replaceMarkedConeTip originalDiagram trialTip trialMap).diagram ⟶ originalDiagram.diagram :=
    SimplicialPresheaf.Transformation.ofAction (fun x ↦ (v x).hom) fun x y ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, w⟩
      change (v x).hom.app n
        (((replaceTipPresheaf originalDiagram trialTip trialMap).action x y).app n (f, w)) = _
      unfold replaceTipPresheaf
      rw [SimplicialPresheaf.ofAction_action]
      exact replaceTipComponent_act originalDiagram trialTip trialMap b hb x.unop.val y.unop.val f w
  refine ⟨T, fun x e he ↦ ?_⟩
  change e ≫ SimplicialPresheaf.Transformation.mapValue T x ∈ originalDiagram.marked x
  dsimp only [T]
  rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
  exact (v x).map_mem he



set_option backward.isDefEq.respectTransparency false in
/-- The replacement cone's endpoint flag acts by its literal bounded
coend leg followed by the comparison's map to the trial tip. -/
private theorem replaceMarkedConeTip_boundLeg [CategoryTheory.IsFiltered P]
    (G : MarkedSimplicialPresheafDiagram (A P)) (T : MarkedSSet.{u})
    (a : globalMarkedConeCoend P (baseMarkedCone G) ⟶ T)
    (p : P) {n : SimplexCategoryᵒᵖ} (v : ((baseMarkedCone G).value (op ⟨p⟩)).obj.obj n) :
    act (replaceMarkedConeTip G T a).diagram.presheaf
        (x := coneTip P) (y := pt (↑p : WithTop P)) ((CategoryTheory.Functor.const _).obj (edge le_top)) v =
      (globalBoundLeg (baseMarkedCone G) p ≫ a).hom.app n v := by
  unfold replaceMarkedConeTip
  change ((replaceTipPresheaf G T a).action (coneTip P) (pt ↑p)).app n
      ((CategoryTheory.Functor.const _).obj (edge le_top), v) = _
  unfold replaceTipPresheaf
  rw [SimplicialPresheaf.ofAction_action, MarkedSSet.comp_hom, NatTrans.comp_app_apply]
  exact (congrArg (a.hom.app n) (globalBoundLeg_generator (baseMarkedCone G) p v)).symm


end

end HigherToposTheory.EndpointChain
