module

public import HigherToposTheory.Chapter2.CoherentFirstFiberComparison
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Prisms
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
public import LeanFormalizations.Quasicategories.CoherentInnerHornAttachment
public import LeanFormalizations.Quasicategories.SuffixPointJoinHornPushout
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Prisms
import all HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all LeanFormalizations.Quasicategories.CoherentInnerHornAttachment
import all HigherToposTheory.Chapter3.RelativeMarkedPrism

/-!
# Lifting across an enriched horn attachment

The original relative cone on a horn is the realized appended horn. Its enriched
pushout extends lifts of the attaching Hom while retaining the prescribed base and apex.

The walking-arrow classification argument adapts the Apache-2.0 proof in
`LeanFormalizations.Quasicategories.CoherentInnerHornAttachment` at
`add9228c0df77a23adcc9653d123929c556bdde1`.
-/

public section

/-! ### Realizing the appended horn -/

section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

noncomputable section

/-- The actual enriched cone on a horn over its simplex, in appended-horn coordinates. -/
def straighteningHornConeDomainIso {n : ℕ} (i : Fin (n + 2)) :
    coherentRelativeCone (horn.{u} (n + 1) i).ι (𝟙 (coherentRealization.obj (Δ[n + 1] : SSet.{u}))) ≅
      coherentRealization.obj (Λ[n + 2, i.castSucc] : SSet.{u}) :=
  coherentRelativeConeIdentityIso (horn (n + 1) i).ι ≪≫
    coherentRealization.mapIso (suffixPointJoinHorn_isPushout.{u} i).isoPushout.symm

/-- The actual enriched cone on the base simplex, in appended-simplex coordinates. -/
def straighteningHornConeCodomainIso (n : ℕ) :
    coherentRelativeCone (𝟙 (Δ[n + 1] : SSet.{u})) (𝟙 (coherentRealization.obj (Δ[n + 1] : SSet.{u}))) ≅
      coherentRealization.obj (Δ[n + 2] : SSet.{u}) :=
  coherentRelativeConeIdentityIso (𝟙 _) ≪≫
    coherentRealization.mapIso (simplicialRelativeRightConeIdIso (Δ[n + 1] : SSet.{u}) ≪≫
      LeanFormalizations.Quasicategories.simplicialJoinStdIso (n + 1) 0)

set_option backward.isDefEq.respectTransparency false in
/-- These charts send the actual enriched cone map of the horn to the realization of the
appended horn inclusion. This applies to both the inner and last original horns. -/
private theorem straighteningHornConeIso_map {n : ℕ} (i : Fin (n + 2)) :
    coherentRelativeConeMap (horn.{u} (n + 1) i).ι (Category.comp_id _) (𝟙 (coherentRealization.obj (Δ[n + 1] : SSet.{u}))) ≫
      (straighteningHornConeCodomainIso n).hom =
    (straighteningHornConeDomainIso i).hom ≫
      coherentRealization.map (horn (n + 2) i.castSucc).ι := by
  let p := (horn.{u} (n + 1) i).ι
  let φ := 𝟙 (coherentRealization.obj (Δ[n + 1] : SSet.{u}))
  let sq := suffixPointJoinHorn_isPushout.{u} i
  apply pushout.hom_ext
  · change pushout.inl _ _ ≫ _ ≫ _ = pushout.inl _ _ ≫ _ ≫ _
    rw [← Category.assoc (pushout.inl _ _), coherentRelativeConeMap_coneLeg]
    simp only [straighteningHornConeCodomainIso, straighteningHornConeDomainIso,
      Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Category.assoc (pushout.inl _ _) (coherentRelativeConeIdentityIso (𝟙 _)).hom,
      coherentRelativeConeIdentityIso_joinLeg,
      ← Category.assoc (pushout.inl _ _) (coherentRelativeConeIdentityIso p).hom,
      coherentRelativeConeIdentityIso_joinLeg]
    simp only [← coherentRealization.map_comp]
    apply congrArg coherentRealization.map
    rw [← Category.assoc (simplicialRelativeJoinLeg (𝟙 (Δ[n + 1] : SSet.{u}))),
      simplicialRelativeRightConeLeg_idIso_hom, Category.id_comp]
    change _ = simplicialRelativeJoinLeg p ≫ sq.isoPushout.inv ≫ (horn (n + 2) i.castSucc).ι
    calc
      _ = suffixPointJoinHornToHorn.{u} i ≫ (horn (n + 2) i.castSucc).ι :=
        by simpa only [HigherToposTheory.simplicialJoinBifunctor] using (suffixPointJoinHornToHorn_ι.{u} i).symm
      _ = _ := congrArg (· ≫ (horn (n + 2) i.castSucc).ι)
        (IsPushout.inl_isoPushout_inv sq).symm
  · change coherentRelativeConeBase p φ ≫ _ ≫ _ = coherentRelativeConeBase p φ ≫ _ ≫ _
    rw [← Category.assoc (coherentRelativeConeBase p φ), coherentRelativeConeMap_base]
    simp only [straighteningHornConeCodomainIso, straighteningHornConeDomainIso,
      Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Category.assoc (coherentRelativeConeBase (𝟙 _) φ) (coherentRelativeConeIdentityIso (𝟙 _)).hom,
      coherentRelativeConeIdentityIso_base,
      ← Category.assoc (coherentRelativeConeBase p φ) (coherentRelativeConeIdentityIso p).hom,
      coherentRelativeConeIdentityIso_base]
    simp only [← coherentRealization.map_comp]
    apply congrArg coherentRealization.map
    rw [← Category.assoc (pushout.inr _ _), simplicialRelativeRightConeBase_idIso_hom]
    change (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[n + 1] : SSet.{u}) Δ[0] ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso (n + 1) 0).hom) =
      pushout.inr _ p ≫ sq.isoPushout.inv ≫ (horn (n + 2) i.castSucc).ι
    rw [← Category.assoc, IsPushout.inr_isoPushout_inv sq, suffixPointJoinBaseToHorn_ι]
    exact suffixPointJoinStdIso_base.{u} (n + 1)

end
end HigherToposTheory

end

/-! ### Extending across the attaching Hom -/

section

open CategoryTheory EnrichedCategory Limits SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow (walkingSimplicialArrow)
open SimplicialWalkingArrow (markedFunctorEquiv markedFunctorEquiv_precomp)

namespace HigherToposTheory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A relative Hom lift extends to the original enriched functor across a walking-arrow
pushout. The two restricted maps and the Hom map retain their specified endpoints. -/
private theorem exists_enriched_lift_of_homAttachment
    {A B C D : SmallSimplicialCategory.{u}} (r : A ⟶ B) (x y : A)
    (po : IsPushout (walkingSimplicialArrow.map (r.map x y)) (simplicialHomAttachment x y).val
      (simplicialHomAttachment (r.obj x) (r.obj y)).val r)
    {a : A ⟶ C} {b : B ⟶ D} {p : C ⟶ D} (w : a ≫ p = r ≫ b)
    (m : (r.obj x ⟶[SSet.{u}] r.obj y) ⟶ (a.obj x ⟶[SSet.{u}] a.obj y))
    (hm : r.map x y ≫ m = a.map x y)
    (hn : m ≫ p.map (a.obj x) (a.obj y) = homMap b
      (congrArg (fun F : A ⟶ D ↦ F.obj x) w.symm)
      (congrArg (fun F : A ⟶ D ↦ F.obj y) w.symm)) :
    ∃ (l : B ⟶ C) (hl : r ≫ l = a), l ≫ p = b ∧ homMap l
      (congrArg (fun F : A ⟶ C ↦ F.obj x) hl)
      (congrArg (fun F : A ⟶ C ↦ F.obj y) hl) = m := by
  let k := r.map x y
  let ha := simplicialHomAttachment x y
  let hb := simplicialHomAttachment (r.obj x) (r.obj y)
  let ax := a.obj x
  let ay := a.obj y
  let bx : b.obj (r.obj x) = p.obj ax := congrArg (fun F : A ⟶ D ↦ F.obj x) w.symm
  let by' : b.obj (r.obj y) = p.obj ay := congrArg (fun F : A ⟶ D ↦ F.obj y) w.symm
  let M := (markedFunctorEquiv _ ax ay).symm m
  have hleft : walkingSimplicialArrow.map k ≫ M.val = ha.val ≫ a := by
    let pre : MarkedEnrichedFunctor
        (A := LeanFormalizations.Quasicategories.SimplicialWalkingArrow.asSCat _) .source .target ax ay :=
      ⟨walkingSimplicialArrow.map k ≫ M.val, M.property.1, M.property.2⟩
    have e : pre = markedCellComp a (x := x) (y := y) rfl rfl := by
      apply (markedFunctorEquiv _ ax ay).injective
      rw [show markedFunctorEquiv _ ax ay pre = k ≫ markedFunctorEquiv _ ax ay M from
        markedFunctorEquiv_precomp k ax ay M, Equiv.apply_symm_apply, classify_markedCell_comp]
      exact hm.trans (Category.comp_id _).symm
    exact congrArg Subtype.val e
  have hright : M.val ≫ p = hb.val ≫ b := by
    let post : MarkedEnrichedFunctor
        (A := LeanFormalizations.Quasicategories.SimplicialWalkingArrow.asSCat _) .source .target
        (p.obj ax) (p.obj ay) :=
      ⟨M.val ≫ p, congrArg p.obj M.property.1, congrArg p.obj M.property.2⟩
    have e : post = markedCellComp b (x := r.obj x) (y := r.obj y) bx by' := by
      apply (markedFunctorEquiv _ (p.obj ax) (p.obj ay)).injective
      rw [classify_markedCell_comp]
      change homMap post.val post.property.1 post.property.2 = _
      have he := homMap_comp (F := M.val) (G := p) (H := post.val) rfl
        M.property.1 M.property.2 rfl rfl post.property.1 post.property.2
      change homMap M.val M.property.1 M.property.2 ≫ (p.map ax ay ≫ 𝟙 _) = _ at he
      rw [Category.comp_id] at he
      rw [← he]
      change markedFunctorEquiv _ ax ay M ≫ p.map ax ay = _
      rw [Equiv.apply_symm_apply]
      exact hn
    exact congrArg Subtype.val e
  let l := po.desc M.val a hleft
  have hl : r ≫ l = a := po.inr_desc _ _ _
  refine ⟨l, hl, ?_, ?_⟩
  · apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, hright]
    · rw [← Category.assoc, po.inr_desc, w]
  · let markedL := markedCellComp l
      (congrArg (fun F : A ⟶ C ↦ F.obj x) hl)
      (congrArg (fun F : A ⟶ C ↦ F.obj y) hl)
    have e : markedL = M := Subtype.ext (po.inl_desc _ _ _)
    calc
      _ = markedFunctorEquiv _ ax ay markedL := (classify_markedCell_comp l _ _).symm
      _ = m := (congrArg (markedFunctorEquiv _ ax ay) e).trans (Equiv.apply_symm_apply _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_enriched_lift_of_homAttachment_at
    {A B C D : SmallSimplicialCategory.{u}} (r : A ⟶ B) (x y : A)
    (po : IsPushout (walkingSimplicialArrow.map (r.map x y)) (simplicialHomAttachment x y).val
      (simplicialHomAttachment (r.obj x) (r.obj y)).val r)
    {a : A ⟶ C} {b : B ⟶ D} {p : C ⟶ D} (w : a ≫ p = r ≫ b)
    {s t : C} {v z : D}
    (ax : a.obj x = s) (ay : a.obj y = t) (px : p.obj s = v) (py : p.obj t = z)
    (bx : b.obj (r.obj x) = v) (by' : b.obj (r.obj y) = z)
    (m : (r.obj x ⟶[SSet.{u}] r.obj y) ⟶ (s ⟶[SSet.{u}] t))
    (hm : r.map x y ≫ m = homMap a ax ay)
    (hn : m ≫ homMap p px py = homMap b bx by') :
    ∃ (l : B ⟶ C) (hl : r ≫ l = a), l ≫ p = b ∧ homMap l
      ((congrArg (fun F : A ⟶ C ↦ F.obj x) hl).trans ax)
      ((congrArg (fun F : A ⟶ C ↦ F.obj y) hl).trans ay) = m := by
  subst s t
  cases px
  cases py
  exact exists_enriched_lift_of_homAttachment r x y po w m
    (hm.trans (Category.comp_id _)) (by
      change m ≫ (p.map (a.obj x) (a.obj y) ≫ 𝟙 _) = _ at hn
      rwa [Category.comp_id] at hn)

end
end HigherToposTheory

end

/-! ### Ordinal charts for the original relative cones -/

section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

noncomputable section

local instance : PreservesColimitsOfSize.{0, 0} coherentRealization.{u} :=
  coherentRealizationAdjunction.leftAdjoint_preservesColimits

abbrev hornBaseId (n : ℕ) := 𝟙 (coherentRealization.obj (Δ[n + 1] : SSet.{u}))

abbrev hornConeMap {n : ℕ} (i : Fin (n + 2)) :=
  coherentRelativeConeMap (horn.{u} (n + 1) i).ι (Category.comp_id _) (hornBaseId n)

def hornConeOrdinalIso (n : ℕ) :
    coherentRelativeCone (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) ≅ ordinals.{u}.obj ⦋n + 2⦌ :=
  straighteningHornConeCodomainIso n ≪≫ coherentRealizationStdSimplexIso.app ⦋n + 2⦌

def hornConeThickeningIso {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i) :
    coherentRelativeCone (horn.{u} (n + 1) i).ι (hornBaseId n) ≅
      innerHornThickening.{u} i.castSucc :=
  straighteningHornConeDomainIso i ≪≫ innerHornRealizationIso coherentRealizationStdSimplexIso.{u}
    i.castSucc ((show 0 < i.castSucc from hi)) (Fin.castSucc_lt_last i)

set_option backward.isDefEq.respectTransparency false in
theorem hornConeOrdinalIso_inv (n : ℕ) :
    (hornConeOrdinalIso.{u} n).inv =
      straighteningJoinedOrdinalSimplex (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) (𝟙 _) := by
  change (coherentRealizationStdSimplexIso.app ⦋n + 2⦌).inv ≫
      (straighteningHornConeCodomainIso n).inv =
    (coherentRealizationStdSimplexIso.app ⦋n + 2⦌).inv ≫
      straighteningJoinedSimplex (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) (𝟙 _)
  congr 1
  apply (cancel_mono (straighteningHornConeCodomainIso.{u} n).hom).1
  rw [Iso.inv_hom_id]
  simp only [straighteningJoinedSimplex, straighteningHornConeCodomainIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  change 𝟙 _ = coherentRealization.map _ ≫
    (pushout.inl _ _ ≫ (coherentRelativeConeIdentityIso (𝟙 (Δ[n + 1] : SSet.{u}))).hom ≫ _)
  rw [← Category.assoc (pushout.inl _ _) (coherentRelativeConeIdentityIso (𝟙 _)).hom,
    coherentRelativeConeIdentityIso_joinLeg, ← coherentRealization.map_comp, ← coherentRealization.map_comp,
    ← Category.assoc (simplicialRelativeJoinLeg (𝟙 _)), simplicialRelativeRightConeLeg_idIso_hom,
    Category.id_comp]
  have hj : simplicialJoinBifunctor.{u}.map (𝟙 (Δ[n + 1] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ :=
    (congrArg simplicialJoinBifunctor.map (prod_id _ _)).trans (CategoryTheory.Functor.map_id _ _)
  rw [hj, Category.comp_id]
  change 𝟙 _ = coherentRealization.map
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso (n + 1) 0).inv ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso (n + 1) 0).hom)
  rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
theorem hornConeOrdinalIso_inv_old {n : ℕ} (k : Fin (n + 2)) :
    (hornConeOrdinalIso.{u} n).inv.obj (SimplicialThickening.mk (ULift.up k.castSucc)) =
      (coherentRelativeConeBase (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n)).obj
        (vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm k)) := by
  rw [hornConeOrdinalIso_inv, joinedOrdinal_old]
  simp only [straighteningLabel, simplexVertexAt, Category.comp_id, NatTrans.id_app,
    ConcreteCategory.id_apply]
  rw [SSet.yonedaEquiv_map]
  rfl

theorem hornConeOrdinalIso_inv_apex {n : ℕ} :
    (hornConeOrdinalIso.{u} n).inv.obj (SimplicialThickening.mk (ULift.up (Fin.last (n + 2)))) =
      coherentRelativeConeApex (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) := by
  rw [hornConeOrdinalIso_inv, joinedOrdinal_last]

set_option backward.isDefEq.respectTransparency false in
theorem hornConeThickeningIso_map {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i) :
    (hornConeThickeningIso.{u} i hi).hom ≫ innerHornThickeningInclusion i.castSucc =
      hornConeMap i ≫ (hornConeOrdinalIso n).hom := by
  rw [hornConeThickeningIso, Iso.trans_hom, Category.assoc, innerHornRealizationIso_comp_inclusion,
    ← Category.assoc, ← straighteningHornConeIso_map]
  exact Category.assoc _ _ _

theorem hornConeThickeningIso_inv_map {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i) :
    (hornConeThickeningIso.{u} i hi).inv ≫ hornConeMap i =
      innerHornThickeningInclusion i.castSucc ≫ (hornConeOrdinalIso n).inv := by
  apply (cancel_mono (hornConeOrdinalIso.{u} n).hom).1
  rw [Category.assoc, ← hornConeThickeningIso_map i hi, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end
end HigherToposTheory

end

/-! ### Transporting the diagram square and its lift -/

section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

open SimplicialPresheaf.Correspondence
open MarkedSimplicialPresheafDiagram

universe u

noncomputable section

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)

abbrev ConeDiagramHom {X : SSet.{u}} (q : X ⟶ S) (F : MarkedSimplicialPresheafDiagram B) :=
  coherentStraighteningMarkedMaps q φ F.diagram.presheaf

abbrev coneDiagramRead {X : SSet.{u}} (q : X ⟶ S) (F : MarkedSimplicialPresheafDiagram B)
    (a : ConeDiagramHom φ q F) :
    (coherentStraighteningFunctor φ).obj (Over.mk q) ⟶ F.diagram :=
  coherentStraighteningMarkedEquiv q φ F.diagram.presheaf a

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagramRead_component {X : SSet.{u}} (q : X ⟶ S) (F : MarkedSimplicialPresheafDiagram B)
    (a : ConeDiagramHom φ q F) (v : B) :
    SimplicialPresheafDiagram.component (coneDiagramRead φ q F a) v =
      homMap a.val (congrArg (fun K : B ⟶ asSCat F.diagram.presheaf ↦ K.obj v) a.property.1)
        a.property.2 :=
  markedToTransformation_value q φ F.diagram.presheaf a v

def coneDiagramPost {X : SSet.{u}} {q : X ⟶ S} {F G : MarkedSimplicialPresheafDiagram B}
    (a : ConeDiagramHom φ q F) (p : F ⟶ G) : ConeDiagramHom φ q G :=
  ⟨a.val ≫ map p.hom, by rw [← Category.assoc, a.property.1, inclusion_map],
    (congrArg (map p.hom).obj a.property.2).trans (map_apex _)⟩

def coneDiagramPre {X Y : SSet.{u}} {q : X ⟶ S} {r : Y ⟶ S}
    {F : MarkedSimplicialPresheafDiagram B} (k : X ⟶ Y) (hk : k ≫ r = q)
    (b : ConeDiagramHom φ r F) : ConeDiagramHom φ q F :=
  ⟨coherentRelativeConeMap k hk φ ≫ b.val, by
    rw [← Category.assoc, coherentRelativeConeMap_base, b.property.1],
    (congrArg b.val.obj (coherentRelativeConeMap_apex φ k hk)).trans b.property.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagramRead_post {X : SSet.{u}} {q : X ⟶ S} {F G : MarkedSimplicialPresheafDiagram B}
    (a : ConeDiagramHom φ q F) (p : F ⟶ G) :
    coneDiagramRead φ q G (coneDiagramPost φ a p) =
      coneDiagramRead φ q F a ≫ p.hom := by
  apply SimplicialPresheafDiagram.hom_ext
  intro v
  rw [SimplicialPresheafDiagram.component_comp, coneDiagramRead_component, coneDiagramRead_component]
  let h := (coneDiagramPost φ a p)
  change homMap (a.val ≫ map p.hom)
      (congrArg (fun K : B ⟶ asSCat G.diagram.presheaf ↦ K.obj v) h.property.1)
      h.property.2 = _
  have hw := homMap_comp (F := a.val) (G := map p.hom) (H := h.val) rfl
    (congrArg (fun K : B ⟶ asSCat F.diagram.presheaf ↦ K.obj v) a.property.1)
    a.property.2 rfl rfl
    (congrArg (fun K : B ⟶ asSCat G.diagram.presheaf ↦ K.obj v) h.property.1) h.property.2
  change _ ≫ (SimplicialPresheafDiagram.component p.hom v ≫ 𝟙 _) = _ at hw
  rw [Category.comp_id] at hw
  exact hw.symm

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagramRead_pre {X Y : SSet.{u}} {q : X ⟶ S} {r : Y ⟶ S}
    {F : MarkedSimplicialPresheafDiagram B} (k : X ⟶ Y) (hk : k ≫ r = q)
    (b : ConeDiagramHom φ r F) :
    coneDiagramRead φ q F (coneDiagramPre φ k hk b) =
      (coherentStraighteningFunctor φ).map (Over.homMk k hk : Over.mk q ⟶ Over.mk r) ≫
        coneDiagramRead φ r F b := by
  apply SimplicialPresheafDiagram.hom_ext
  intro v
  rw [SimplicialPresheafDiagram.component_comp, coherentStraighteningFunctor_map_component,
    coneDiagramRead_component, coneDiagramRead_component]
  let h := coneDiagramPre φ k hk b
  exact (homMap_comp (F := coherentRelativeConeMap k hk φ) (G := b.val) (H := h.val) rfl
    _ _ _ _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Recover a marking-preserving transformation from a map of the original cones by
testing its forward Hom maps on the joined edges of the marked input. -/
def coneDiagramReadMarked {M : MarkedSSet.{u}} (q : M.obj ⟶ S)
    {F : MarkedSimplicialPresheafDiagram B} (a : ConeDiagramHom φ q F)
    (ha : ∀ (e : (Δ[1] : SSet.{u}) ⟶ M.obj), e ∈ M.marked →
      straighteningJoinedEdge q φ e ≫ SimplicialPresheafDiagram.component
        (coneDiagramRead φ q F a) (straighteningEdgeLabel q φ e) ∈ F.marked
          (straighteningEdgeLabel q φ e)) :
    coherentMarkedStraightening M q φ ⟶ F where
  hom := coneDiagramRead φ q F a
  map_mem := by
    intro x e he
    obtain ⟨f, hf, g, rfl⟩ := he
    change (coherentStraighteningPresheaf q φ).translateSimplex g (straighteningJoinedEdge q φ f) ≫
      SimplicialPresheaf.Transformation.mapValue (coneDiagramRead φ q F a) x ∈ F.marked x
    rw [SimplicialPresheaf.translateSimplex_mapValue]
    exact F.action_mem g (ha f hf)

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagramRead_flatEdge {X : SSet.{u}} (q : X ⟶ S)
    {F : MarkedSimplicialPresheafDiagram B} (a : ConeDiagramHom φ q F)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : e ∈ (MarkedSSet.flat.obj X).marked) :
    straighteningJoinedEdge q φ e ≫ SimplicialPresheafDiagram.component
      (coneDiagramRead φ q F a) (straighteningEdgeLabel q φ e) ∈ F.marked
        (straighteningEdgeLabel q φ e) := by
  obtain ⟨x, rfl⟩ := he
  let g : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  have hg : stdSimplex.σ (0 : Fin 1) ≫ g = (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) := by
    dsimp only [g]
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [← hg]
  rw [straighteningJoinedEdge_degenerate]
  simp only [Category.assoc]
  exact (F.value _).comp_vertex_mem _ _

end
end HigherToposTheory

end

/-! ### Lifting the marked attaching Hom -/

section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

open SimplicialPresheaf.Correspondence
open MarkedSimplicialPresheafDiagram
open MarkedSSet TauCeti

universe u

noncomputable section

abbrev AppendedIndex (n : ℕ) := ULift.{u} (Fin (n + 3))

abbrev AppendedBoundaryCoordinates {n : ℕ} (i : Fin (n + 3)) :=
  {k : AppendedIndex.{u} n // ⊥ < k ∧ k < ⊤ ∧ k ≠ ULift.up i}

@[expose] def appendedHornColoredHom {n : ℕ} (i : Fin (n + 3)) (hi : 0 < i)
    (hj : i < Fin.last (n + 2))
    (E : Set ((nerve (Set (AppendedBoundaryCoordinates.{u} i))) _⦋0⦌)) : MarkedSSet.{u} :=
  (verticalMarkedPrism _ E).comap (markedHornPathCubeIso
    (show (⊥ : AppendedIndex.{u} n) < ULift.up i from hi)
    (show ULift.up i < (⊤ : AppendedIndex.{u} n) from hj)).hom

set_option backward.isDefEq.respectTransparency false in
theorem exists_lift_thickening_of_markedHom {n : ℕ} {B : SmallSimplicialCategory.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} (p : F ⟶ G) (hp : projectiveFibrations B p)
    (i : Fin (n + 3)) (hi : 0 < i) (hj : i < Fin.last (n + 2))
    (E : Set ((nerve (Set (AppendedBoundaryCoordinates.{u} i))) _⦋0⦌))
    (htop : nerveEquiv.symm (Set.univ : Set (AppendedBoundaryCoordinates.{u} i)) ∈ E)
    (a : innerHornThickening.{u} i ⟶ asSCat F.diagram.presheaf)
    (b : ordinals.{u}.obj ⦋n + 2⦌ ⟶ asSCat G.diagram.presheaf)
    (w : a ≫ map p.hom = innerHornThickeningInclusion i ≫ b)
    (v : B)
    (ax : a.obj ⟨⊥⟩ = old F.diagram.presheaf v) (ay : a.obj ⟨⊤⟩ = apex F.diagram.presheaf)
    (bx : b.obj ⟨⊥⟩ = old G.diagram.presheaf v) (by' : b.obj ⟨⊤⟩ = apex G.diagram.presheaf)
    (ha : ∀ (e : (Δ[1] : SSet.{u}) ⟶ innerHornExtremeHom i), e ∈ ((appendedHornColoredHom i hi hj E).comap
      (innerHornExtremeHomInclusion i)).marked → e ≫ homMap a ax ay ∈ F.marked v)
    (hb : ∀ e ∈ (appendedHornColoredHom i hi hj E).marked, e ≫ homMap b bx by' ∈ G.marked v) :
    ∃ l : ordinals.{u}.obj ⦋n + 2⦌ ⟶ asSCat F.diagram.presheaf,
      ∃ hl : innerHornThickeningInclusion i ≫ l = a, l ≫ map p.hom = b ∧
      ∀ (e : (Δ[1] : SSet.{u}) ⟶ ordinalExtremeHom n),
        e ∈ (appendedHornColoredHom i hi hj E).marked →
        e ≫ homMap l (c := old F.diagram.presheaf v) (d := apex F.diagram.presheaf)
          ((congrArg (fun T : innerHornThickening i ⟶ asSCat F.diagram.presheaf ↦ T.obj ⟨⊥⟩) hl).trans ax)
          ((congrArg (fun T : innerHornThickening i ⟶ asSCat F.diagram.presheaf ↦ T.obj ⟨⊤⟩) hl).trans ay) ∈ F.marked v := by
  let r := innerHornThickeningInclusion.{u} i
  let k := innerHornExtremeHomInclusion.{u} i
  let C := appendedHornColoredHom i hi hj E
  have hk : markedAnodyne (C.comapHom k) := by
    change markedAnodyne (C.comapHom (hornHom (ULift.up i) (⊥ : AppendedIndex.{u} n) ⊤).ι)
    rw [hornHom_bot_top]
    exact markedAnodyne_markedHornPaths _ _ E htop
  have w' : homMap a ax ay ≫ SimplicialPresheafDiagram.component p.hom v =
      k ≫ homMap b bx by' := by
    have wl := homMap_comp (F := a) (G := map p.hom) (H := r ≫ b) w ax ay
      (s := old G.diagram.presheaf v) (t := apex G.diagram.presheaf) rfl rfl bx by'
    have wr := homMap_comp (F := r) (G := b) (H := r ≫ b) rfl rfl rfl bx by' bx by'
    change homMap a ax ay ≫ (SimplicialPresheafDiagram.component p.hom v ≫ 𝟙 _) = _ at wl
    change (k ≫ 𝟙 _) ≫ homMap b bx by' = _ at wr
    simpa only [Category.comp_id] using wl.trans wr.symm
  let A : C.comap k ⟶ F.value v := ⟨homMap a ax ay, fun he ↦ ha _ he⟩
  let B' : C ⟶ G.value v := ⟨homMap b bx by', fun he ↦ hb _ he⟩
  let s : CommSq A (C.comapHom k) (component p v) B' := ⟨MarkedSSet.hom_ext w'⟩
  have := projectiveFibrations_component_rlp_markedAnodyne hp v _ hk
  let m := s.lift.hom
  have hm : k ≫ m = homMap a ax ay := congrArg MarkedSSet.Hom.hom s.fac_left
  have hn : m ≫ SimplicialPresheafDiagram.component p.hom v = homMap b bx by' :=
    congrArg MarkedSSet.Hom.hom s.fac_right
  have hpost : m ≫ homMap (map p.hom) (a := old F.diagram.presheaf v)
      (b := apex F.diagram.presheaf) (c := old G.diagram.presheaf v) (d := apex G.diagram.presheaf) rfl rfl =
      homMap b bx by' := by
    change m ≫ (SimplicialPresheafDiagram.component p.hom v ≫ 𝟙 _) = _
    rwa [Category.comp_id]
  obtain ⟨l, hl, hr, hL⟩ := exists_enriched_lift_of_homAttachment_at r ⟨⊥⟩ ⟨⊤⟩
    (isPushout_innerHornThickeningAttachment i) w ax ay rfl rfl bx by' m hm hpost
  refine ⟨l, hl, hr, fun e he ↦ ?_⟩
  rw [hL]
  exact s.lift.map_mem he

end
end HigherToposTheory

end

/-! ### Returning to the marked straightening map -/

section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence

universe u

set_option backward.isDefEq.respectTransparency false in
theorem markedStraighteningMap_lifts_of_cone_lifts
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    {M N : MarkedSSet.{u}} (j : M ⟶ N) (r : N.obj ⟶ S) (q : M.obj ⟶ S) (hj : j.hom ≫ r = q)
    (fill : ∀ {F G : MarkedSimplicialPresheafDiagram B} (p : F ⟶ G) (_ : projectiveFibrations B p)
      (f : coherentMarkedStraightening M q φ ⟶ F) (g : coherentMarkedStraightening N r φ ⟶ G)
      (a : ConeDiagramHom φ q F) (b : ConeDiagramHom φ r G),
      coneDiagramRead φ q F a = f.hom → coneDiagramRead φ r G b = g.hom →
      a.val ≫ map p.hom = coherentRelativeConeMap j.hom hj φ ≫ b.val →
      ∃ m : ConeDiagramHom φ r F,
        coherentRelativeConeMap j.hom hj φ ≫ m.val = a.val ∧ m.val ≫ map p.hom = b.val ∧
          ∀ (e : (Δ[1] : SSet.{u}) ⟶ N.obj), e ∈ N.marked →
            straighteningJoinedEdge r φ e ≫ SimplicialPresheafDiagram.component
              (coneDiagramRead φ r F m) (straighteningEdgeLabel r φ e) ∈ F.marked
                (straighteningEdgeLabel r φ e)) :
    projectiveTrivialCofibrations B (coherentMarkedStraighteningMap φ j hj) := by
  intro F G p hp
  refine ⟨fun {f g} sq ↦ ?_⟩
  let a : ConeDiagramHom φ q F := (coherentStraighteningMarkedEquiv q φ F.diagram.presheaf).symm f.hom
  let b : ConeDiagramHom φ r G := (coherentStraighteningMarkedEquiv r φ G.diagram.presheaf).symm g.hom
  have hfa : coneDiagramRead φ q F a = f.hom := Equiv.apply_symm_apply _ _
  have hgb : coneDiagramRead φ r G b = g.hom := Equiv.apply_symm_apply _ _
  have w : a.val ≫ map p.hom = coherentRelativeConeMap j.hom hj φ ≫ b.val := by
    suffices coneDiagramPost φ a p = coneDiagramPre φ j.hom hj b from congrArg Subtype.val this
    apply (coherentStraighteningMarkedEquiv q φ G.diagram.presheaf).injective
    change coneDiagramRead φ q G (coneDiagramPost φ a p) =
      coneDiagramRead φ q G (coneDiagramPre φ j.hom hj b)
    rw [coneDiagramRead_post, coneDiagramRead_pre, hfa, hgb]
    exact congrArg MarkedSimplicialPresheafDiagram.Hom.hom sq.w
  obtain ⟨m, hml, hmr, hem⟩ := fill p hp f g a b hfa hgb w
  let lift : coherentMarkedStraightening N r φ ⟶ F := coneDiagramReadMarked φ r m hem
  refine CommSq.HasLift.mk' ⟨lift, ?_, ?_⟩
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    change (coherentStraighteningFunctor φ).map
      (Over.homMk j.hom hj : Over.mk q ⟶ Over.mk r) ≫ coneDiagramRead φ r F m = f.hom
    rw [← coneDiagramRead_pre, ← hfa]
    exact congrArg (coneDiagramRead φ q F) (Subtype.ext hml)
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    change coneDiagramRead φ r F m ≫ p.hom = g.hom
    rw [← coneDiagramRead_post, ← hgb]
    exact congrArg (coneDiagramRead φ r G) (Subtype.ext hmr)

end HigherToposTheory

end
