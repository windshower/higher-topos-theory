module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
public import Mathlib.Data.Finset.Preimage
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {P : Type u} [PartialOrder P]

private def preimageFlag {Q : Type u} [PartialOrder Q] (f : P ↪o Q) {a b : P}
    (s : EndpointChain (f a) (f b)) : EndpointChain a b := by
  let T := s.chain.finset.preimage f f.injective.injOn
  have hT (x : P) : x ∈ T ↔ f x ∈ s.chain.finset := Finset.mem_preimage
  refine ⟨⟨T, ⟨a, (hT a).2 s.left⟩, ?_⟩, (hT a).2 s.left, (hT b).2 s.right, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    have h := s.chain.comparable ⟨f x, (hT x).1 hx⟩ ⟨f y, (hT y).1 hy⟩
    exact h.imp (fun h ↦ f.le_iff_le.mp h) (fun h ↦ f.le_iff_le.mp h)
  · intro x hx
    exact (s.bounds ((hT x).1 hx)).imp f.le_iff_le.mp f.le_iff_le.mp

@[simp] private theorem mem_preimageFlag {Q : Type u} [PartialOrder Q]
    (f : P ↪o Q) {a b : P} (s : EndpointChain (f a) (f b)) (x : P) :
    x ∈ (preimageFlag f s).chain.finset ↔ f x ∈ s.chain.finset :=
  Finset.mem_preimage (hf := f.injective.injOn)

private theorem preimageFlag_mono {Q : Type u} [PartialOrder Q] (f : P ↪o Q) {a b : P}
    {s t : EndpointChain (f a) (f b)} (h : s ≤ t) :
    preimageFlag f s ≤ preimageFlag f t := by
  apply (le_iff _ _).2
  intro x hx
  exact (mem_preimageFlag f t x).2 ((le_iff _ _).1 h ((mem_preimageFlag f s x).1 hx))

private theorem preimageFlag_image {Q : Type u} [PartialOrder Q] (f : P ↪o Q) {a b : P}
    (s : EndpointChain (f a) (f b)) (hs : ∀ x ∈ s.chain.finset, x ∈ Set.range f) :
    (preimageFlag f s).map f.toOrderHom = s := by
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_preimageFlag f s z).1 hz
  · intro hx
    obtain ⟨z, rfl⟩ := hs x hx
    exact ⟨z, (mem_preimageFlag f s z).2 hx, rfl⟩

/-- Insert a bounded principal ideal in the original poset, then preserve
the formal tip. -/
@[expose] def boundedConeFlagEmbedding (p : P) : WithTop (Set.Iic p) ↪o WithTop P where
  toFun := WithTop.map Subtype.val
  inj' := WithTop.map_injective (fun _ _ h ↦ Subtype.ext h)
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp

def boundedFlagInclusion (p : P) :
    oppositeFlags (Set.Iic p) ⟶ oppositeFlags P :=
  oppositeFlagMap (OrderHom.Subtype.val _)

private def boundedConeWeightMap (p : P) (x : oppositeFlags (Set.Iic p)) :
    (coneTip (Set.Iic p) ⟶[SSet.{u}] (coneFlagInclusion (Set.Iic p)).obj x) ⟶
      coneTip P ⟶[SSet.{u}] (coneFlagInclusion P).obj ((boundedFlagInclusion p).obj x) :=
  nerveMap (mapOrderHom (boundedConeFlagEmbedding p).toOrderHom _ _).monotone.functor

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
private theorem boundedConeWeightCompatible (p : P) :
    CoendWeightCompatible (coneFlagInclusion (Set.Iic p)) (coneFlagInclusion P)
      (boundedFlagInclusion p) (coneTip (Set.Iic p)) (coneTip P) (boundedConeWeightMap p) := by
  intro x y n h f
  apply nerve.ext_of_isThin
  funext k
  change (((f.obj k).map (boundedTipIncl p)).comp (h.obj k)).map
      (boundedConeFlagEmbedding p).toOrderHom =
    (((f.obj k).map (OrderHom.Subtype.val (fun x : P ↦ x ≤ p))).map
      (⟨fun x : P ↦ (x : WithTop P), fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩ : P →o WithTop P)).comp
      ((h.obj k).map (boundedConeFlagEmbedding p).toOrderHom)
  rw [map_comp, map_map, map_map]
  rfl

/-- The global marked enriched coend at the original cone weight. -/
abbrev globalMarkedConeCoend (P : Type u) [PartialOrder P]
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) : MarkedSSet.{u} :=
  ((MarkedSimplicialPresheafDiagram.extend (coneFlagInclusion P)).obj F).value (coneTip P)

/-- The actual map from the bounded marked coend into the global marked coend. -/
def boundedCoendToGlobal (p : P)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :
    boundedMarkedConeCoend p ((MarkedSimplicialPresheafDiagram.restrict (boundedFlagInclusion p)).obj F) ⟶
      globalMarkedConeCoend P F :=
  markedCoendMapOfWeights (coneFlagInclusion (Set.Iic p)) (coneFlagInclusion P)
    (boundedFlagInclusion p) F (coneTip (Set.Iic p)) (coneTip P)
      _ (𝟙 _) (boundedConeWeightMap p) (boundedConeWeightCompatible p)

private def preimageConeSimplex {p a : P} (ha : a ≤ p) {n : SimplexCategoryᵒᵖ}
    (h : (nerve (EndpointChain (↑a : WithTop P) ⊤)).obj n) :
    (nerve (EndpointChain (↑(⟨a, ha⟩ : Set.Iic p) : WithTop (Set.Iic p)) ⊤)).obj n where
  obj k := preimageFlag (boundedConeFlagEmbedding p) (h.obj k)
  map e := homOfLE (preimageFlag_mono _ (h.map e).le)

private theorem preimageConeSimplex_image {p a : P} (ha : a ≤ p) {n : SimplexCategoryᵒᵖ}
    (h : (nerve (EndpointChain (↑a : WithTop P) ⊤)).obj n)
    (hh : ∀ (k : Fin (n.unop.len + 1)) (x : P), (x : WithTop P) ∈ (h.obj k).chain.finset → x ≤ p) :
    (nerveMap (mapOrderHom (boundedConeFlagEmbedding p).toOrderHom
      (↑(⟨a, ha⟩ : Set.Iic p)) ⊤).monotone.functor).app n (preimageConeSimplex ha h) = h := by
  apply nerve.ext_of_isThin
  funext k
  apply preimageFlag_image
  intro x hx
  cases x with
  | top => exact ⟨⊤, rfl⟩
  | coe x => exact ⟨↑(⟨x, hh k x hx⟩ : Set.Iic p), rfl⟩

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- Each simplex of the actual global coend comes from the bounded coend
over some original filtered stage. The chosen bound contains every flag
entry in the chosen representative of the simplex. -/
theorem exists_boundedCoendToGlobal_preimage [CategoryTheory.IsFiltered P]
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) (n : SimplexCategoryᵒᵖ)
    (z : (globalMarkedConeCoend P F).obj.obj n) :
    ∃ p : P, ∃ w, (boundedCoendToGlobal p F).hom.app n w = z := by
  refine Quot.inductionOn z ?_
  rintro ⟨x, h, v⟩
  let a := x.unop.val
  obtain ⟨p, hp⟩ := exists_bound_for_coneFlags (fun _ : PUnit ↦ a) (fun _ ↦ h)
  have ha : a ≤ p := hp PUnit.unit 0 a (h.obj 0).left
  let y : oppositeFlags (Set.Iic p) := op ⟨⟨a, ha⟩⟩
  let w := preimageConeSimplex ha h
  let G := (MarkedSimplicialPresheafDiagram.restrict (boundedFlagInclusion p)).obj F
  refine ⟨p, Quot.mk (Balance (coneFlagInclusion (Set.Iic p)) G.diagram.presheaf
    (coneTip (Set.Iic p)) n) ⟨y, w, v⟩, ?_⟩
  change Quot.mk (Balance (coneFlagInclusion P) F.diagram.presheaf (coneTip P) n)
      ⟨x, (boundedConeWeightMap p y).app n w,
        (component (𝟙 G : G ⟶ G).hom y).app n v⟩ =
    Quot.mk (Balance (coneFlagInclusion P) F.diagram.presheaf (coneTip P) n) ⟨x, h, v⟩
  rw [show (boundedConeWeightMap p y).app n w = h from
    preimageConeSimplex_image ha h (hp PUnit.unit)]
  change Quot.mk (Balance (coneFlagInclusion P) F.diagram.presheaf (coneTip P) n)
      ⟨x, h, (component (𝟙 G.diagram) y).app n v⟩ = _
  rw [component_id, NatTrans.id_app]
  rfl

abbrev boundedRestriction (p : P) (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :=
  (MarkedSimplicialPresheafDiagram.restrict (boundedFlagInclusion p)).obj F

private def boundOrderMap {p q : P} (h : p ≤ q) : Set.Iic p →o Set.Iic q :=
  ⟨fun x ↦ ⟨x.val, x.property.trans h⟩, fun _ _ h ↦ h⟩

private def boundOrderMapTip {p q : P} (h : p ≤ q) :
    WithTop (Set.Iic p) →o WithTop (Set.Iic q) :=
  ⟨WithTop.map (boundOrderMap h), by
    intro x y hxy
    cases x <;> cases y <;> simp_all [boundOrderMap]
    exact hxy⟩

private abbrev boundIndexMap {p q : P} (h : p ≤ q) :
    oppositeFlags (Set.Iic p) ⟶ oppositeFlags (Set.Iic q) :=
  oppositeFlagMap (boundOrderMap h)

private def boundWeightMap {p q : P} (h : p ≤ q) (x : oppositeFlags (Set.Iic p)) :
    (coneTip (Set.Iic p) ⟶[SSet.{u}] (coneFlagInclusion (Set.Iic p)).obj x) ⟶
      coneTip (Set.Iic q) ⟶[SSet.{u}] (coneFlagInclusion (Set.Iic q)).obj ((boundIndexMap h).obj x) :=
  nerveMap (mapOrderHom (boundOrderMapTip h) _ _).monotone.functor

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
private theorem boundWeightCompatible {p q : P} (h : p ≤ q) :
    CoendWeightCompatible (coneFlagInclusion (Set.Iic p)) (coneFlagInclusion (Set.Iic q))
      (boundIndexMap h) (coneTip (Set.Iic p)) (coneTip (Set.Iic q)) (boundWeightMap h) := by
  intro x y n g f
  apply nerve.ext_of_isThin
  funext k
  change (((f.obj k).map (boundedTipIncl p)).comp (g.obj k)).map (boundOrderMapTip h) =
    (((f.obj k).map (boundOrderMap h)).map (boundedTipIncl q)).comp
      ((g.obj k).map (boundOrderMapTip h))
  rw [map_comp, map_map, map_map]
  rfl

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
private def boundRestrictionMap {p q : P} (h : p ≤ q)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :
    boundedRestriction p F ⟶ restricted (boundIndexMap h) (boundedRestriction q F) := by
  let Fp := boundedRestriction p F
  let Fq := boundedRestriction q F
  let G := restricted (boundIndexMap h) Fq
  let a : Fp.diagram ⟶ G.diagram := SimplicialPresheaf.Transformation.ofAction
    (fun _ ↦ 𝟙 _) (by
      intro x y
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, v⟩
      change act Fp.diagram.presheaf f v = act G.diagram.presheaf f v
      have hx : mapH (boundedFlagInclusion p) f =
          mapH (boundedFlagInclusion q) (mapH (boundIndexMap h) f) := by
        apply nerve.ext_of_isThin
        funext k
        change (f.obj k).map (OrderHom.Subtype.val (fun b : P ↦ b ≤ p)) =
          ((f.obj k).map (boundOrderMap h)).map (OrderHom.Subtype.val (fun b : P ↦ b ≤ q))
        rw [map_map]
        rfl
      exact (restrict_act (boundedFlagInclusion p) F.diagram f v).trans
        ((congrArg (fun f ↦ act F.diagram.presheaf f v) hx).trans
          ((restrict_act (boundIndexMap h) Fq.diagram f v).trans
            (restrict_act (boundedFlagInclusion q) F.diagram (mapH (boundIndexMap h) f) v)).symm))
  refine ⟨a, ?_⟩
  intro x m hm
  rw [show component a x = 𝟙 _ from SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _,
    Category.comp_id]
  exact hm

/-- The bounded coend map induced by increasing the bound. -/
def boundedCoendOrderMap {p q : P} (h : p ≤ q)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :
    boundedMarkedConeCoend p (boundedRestriction p F) ⟶
      boundedMarkedConeCoend q (boundedRestriction q F) :=
  markedCoendMapOfWeights (coneFlagInclusion (Set.Iic p)) (coneFlagInclusion (Set.Iic q))
    (boundIndexMap h) (boundedRestriction q F) (coneTip (Set.Iic p)) (coneTip (Set.Iic q))
      (boundedRestriction p F) (boundRestrictionMap h F) (boundWeightMap h) (boundWeightCompatible h)

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
private theorem boundedCoendOrderMap_self (p : P)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :
    boundedCoendOrderMap (le_rfl : p ≤ p) F = 𝟙 _ := by
  let i := coneFlagInclusion (Set.Iic p)
  let d := coneTip (Set.Iic p)
  let G := boundedRestriction p F
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨x, h, v⟩
  change Quot.mk (Balance i G.diagram.presheaf d n)
      ⟨x, (boundWeightMap (le_rfl : p ≤ p) x).app n h,
        (component (boundRestrictionMap (le_rfl : p ≤ p) F).hom x).app n v⟩ =
    Quot.mk (Balance i G.diagram.presheaf d n) ⟨x, h, v⟩
  rw [show component (boundRestrictionMap (le_rfl : p ≤ p) F).hom x = 𝟙 _ from
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _, NatTrans.id_app]
  have hflag : (boundWeightMap (le_rfl : p ≤ p) x).app n h = h := by
    apply nerve.ext_of_isThin
    funext k
    change (h.obj k).map (boundOrderMapTip (le_rfl : p ≤ p)) = h.obj k
    ext y
    rw [mem_map]
    have hy (z : WithTop (Set.Iic p)) : boundOrderMapTip (le_rfl : p ≤ p) z = z := by
      cases z <;> rfl
    simp only [hy, exists_eq_right]
  rw [hflag]
  rfl

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
private theorem boundedCoendOrderMap_comp {p q r : P} (hp : p ≤ q) (hq : q ≤ r)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :
    boundedCoendOrderMap hp F ≫ boundedCoendOrderMap hq F =
      boundedCoendOrderMap (hp.trans hq) F := by
  let G := boundedRestriction p F
  let H := boundedRestriction r F
  let j := boundIndexMap (hp.trans hq)
  let i := coneFlagInclusion (Set.Iic r)
  let d := coneTip (Set.Iic r)
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨x, h, v⟩
  change Quot.mk (Balance i H.diagram.presheaf d n)
      ⟨j.obj x, (boundWeightMap hq ((boundIndexMap hp).obj x)).app n ((boundWeightMap hp x).app n h),
        (component (boundRestrictionMap hq F).hom ((boundIndexMap hp).obj x)).app n
          ((component (boundRestrictionMap hp F).hom x).app n v)⟩ =
    Quot.mk (Balance i H.diagram.presheaf d n)
      ⟨j.obj x, (boundWeightMap (hp.trans hq) x).app n h,
        (component (boundRestrictionMap (hp.trans hq) F).hom x).app n v⟩
  rw [show component (boundRestrictionMap hp F).hom x = 𝟙 _ from
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _,
    show component (boundRestrictionMap hq F).hom ((boundIndexMap hp).obj x) = 𝟙 _ from
      SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _,
    show component (boundRestrictionMap (hp.trans hq) F).hom x = 𝟙 _ from
      SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _]
  have hflag : (boundWeightMap hq ((boundIndexMap hp).obj x)).app n ((boundWeightMap hp x).app n h) =
      (boundWeightMap (hp.trans hq) x).app n h := by
    apply nerve.ext_of_isThin
    funext k
    change ((h.obj k).map (boundOrderMapTip hp)).map (boundOrderMapTip hq) =
      (h.obj k).map (boundOrderMapTip (hp.trans hq))
    rw [map_map]
    ext y
    rw [mem_map, mem_map]
    have hv (z : WithTop (Set.Iic p)) : boundOrderMapTip hq (boundOrderMapTip hp z) =
        boundOrderMapTip (hp.trans hq) z := by cases z <;> rfl
    change (∃ z ∈ (h.obj k).chain.finset, boundOrderMapTip hq (boundOrderMapTip hp z) = y) ↔ _
    simp only [hv]
  rw [hflag]
  rfl

/-- The genuine bounded coends form an ordinary filtered diagram. -/
def boundedMarkedCoendDiagram (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :
    P ⥤ MarkedSSet.{u} where
  obj p := boundedMarkedConeCoend p (boundedRestriction p F)
  map f := boundedCoendOrderMap (leOfHom f) F
  map_id p := boundedCoendOrderMap_self p F
  map_comp f g := (boundedCoendOrderMap_comp (leOfHom f) (leOfHom g) F).symm

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
private theorem boundedCoendOrderMap_toGlobal {p q : P} (h : p ≤ q)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :
    boundedCoendOrderMap h F ≫ boundedCoendToGlobal q F = boundedCoendToGlobal p F := by
  let H := boundedRestriction q F
  let d := coneTip P
  let i := coneFlagInclusion P
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨x, f, v⟩
  change Quot.mk (Balance i F.diagram.presheaf d n)
      ⟨(boundedFlagInclusion p).obj x, (boundedConeWeightMap q ((boundIndexMap h).obj x)).app n
        ((boundWeightMap h x).app n f),
        (component (𝟙 H.diagram) ((boundIndexMap h).obj x)).app n
          ((component (boundRestrictionMap h F).hom x).app n v)⟩ =
    Quot.mk (Balance i F.diagram.presheaf d n)
      ⟨(boundedFlagInclusion p).obj x, (boundedConeWeightMap p x).app n f,
        (component (𝟙 (boundedRestriction p F).diagram) x).app n v⟩
  rw [show component (boundRestrictionMap h F).hom x = 𝟙 _ from
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _, component_id, component_id]
  have hf : (boundedConeWeightMap q ((boundIndexMap h).obj x)).app n ((boundWeightMap h x).app n f) =
      (boundedConeWeightMap p x).app n f := by
    apply nerve.ext_of_isThin
    funext k
    change ((f.obj k).map (boundOrderMapTip h)).map (boundedConeFlagEmbedding q).toOrderHom =
      (f.obj k).map (boundedConeFlagEmbedding p).toOrderHom
    rw [map_map]
    ext y
    rw [mem_map, mem_map]
    have hv (z : WithTop (Set.Iic p)) :
        boundedConeFlagEmbedding q (boundOrderMapTip h z) = boundedConeFlagEmbedding p z := by
      cases z <;> rfl
    change (∃ z ∈ (f.obj k).chain.finset, boundedConeFlagEmbedding q (boundOrderMapTip h z) = y) ↔ _
    simp only [hv]
    rfl
  rw [hf]
  rfl

/-- All bounded inclusions into the global coend form a strict cocone with
the actual weights and stage values. -/
def boundedMarkedCoendCocone (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :
    Limits.Cocone (boundedMarkedCoendDiagram F) where
  pt := globalMarkedConeCoend P F
  ι := ⟨fun p ↦ boundedCoendToGlobal p F, fun _ _ f ↦
    (boundedCoendOrderMap_toGlobal (leOfHom f) F).trans (Category.id_comp _).symm⟩

section Generators

open SimplicialPresheafDiagram

variable (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) (n : SimplexCategoryᵒᵖ)

private abbrev GlobalGenerator :=
  Generator (coneFlagInclusion P) F.diagram.presheaf (coneTip P) n

private abbrev BoundedGenerator (p : P) :=
  Generator (coneFlagInclusion (Set.Iic p)) (boundedRestriction p F).diagram.presheaf
    (coneTip (Set.Iic p)) n

private abbrev GlobalBalance :=
  Balance (coneFlagInclusion P) F.diagram.presheaf (coneTip P) n

private abbrev BoundedBalance (p : P) :=
  Balance (coneFlagInclusion (Set.Iic p)) (boundedRestriction p F).diagram.presheaf
    (coneTip (Set.Iic p)) n

private def generatorToGlobal (p : P) : BoundedGenerator F n p → GlobalGenerator F n :=
  fun ⟨x, f, v⟩ ↦ ⟨(boundedFlagInclusion p).obj x, (boundedConeWeightMap p x).app n f, v⟩

private def generatorToBound {p q : P} (h : p ≤ q) :
    BoundedGenerator F n p → BoundedGenerator F n q :=
  fun ⟨x, f, v⟩ ↦ ⟨(boundIndexMap h).obj x, (boundWeightMap h x).app n f, v⟩

set_option backward.isDefEq.respectTransparency false in
private theorem generatorToGlobal_atBound {p q : P} (h : p ≤ q) (x : BoundedGenerator F n p) :
    generatorToGlobal F n q (generatorToBound F n h x) = generatorToGlobal F n p x := by
  obtain ⟨x, f, v⟩ := x
  change (⟨(boundedFlagInclusion p).obj x,
    (boundedConeWeightMap q ((boundIndexMap h).obj x)).app n ((boundWeightMap h x).app n f), v⟩ :
      GlobalGenerator F n) = ⟨(boundedFlagInclusion p).obj x, (boundedConeWeightMap p x).app n f, v⟩
  congr 2
  apply nerve.ext_of_isThin
  funext k
  change ((f.obj k).map (boundOrderMapTip h)).map (boundedConeFlagEmbedding q).toOrderHom =
    (f.obj k).map (boundedConeFlagEmbedding p).toOrderHom
  rw [map_map]
  ext y
  rw [mem_map, mem_map]
  have hv (z : WithTop (Set.Iic p)) :
      boundedConeFlagEmbedding q (boundOrderMapTip h z) = boundedConeFlagEmbedding p z := by
    cases z <;> rfl
  change (∃ z ∈ (f.obj k).chain.finset, boundedConeFlagEmbedding q (boundOrderMapTip h z) = y) ↔ _
  simp only [hv]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem generatorToGlobal_injective (p : P) : Function.Injective (generatorToGlobal F n p) := by
  rintro ⟨x, f, v⟩ ⟨y, g, w⟩ h
  have hx : x = y := by
    have he := congrArg Sigma.fst h
    apply Opposite.unop_injective
    exact congrArg Point.mk (Subtype.ext (congrArg (fun z : oppositeFlags P ↦ z.unop.val) he))
  subst y
  have he : ((boundedConeWeightMap p x).app n f, v) = ((boundedConeWeightMap p x).app n g, w) :=
    eq_of_heq ((Sigma.mk.inj_iff.1 h).2)
  obtain rfl : v = w := congrArg Prod.snd he
  congr 2
  have hh := congrArg Prod.fst he
  apply nerve.ext_of_isThin
  funext k
  have hk : (f.obj k).map (boundedConeFlagEmbedding p).toOrderHom =
      (g.obj k).map (boundedConeFlagEmbedding p).toOrderHom :=
    congrArg (fun u ↦ u.obj k) hh
  ext w
  have hm {a b : WithTop (Set.Iic p)} (c : EndpointChain a b) :
      boundedConeFlagEmbedding p w ∈ (c.map (boundedConeFlagEmbedding p).toOrderHom).chain.finset ↔
        w ∈ c.chain.finset := by
    rw [mem_map]
    constructor
    · rintro ⟨v, hv, e⟩
      exact (boundedConeFlagEmbedding p).injective e ▸ hv
    · exact fun h ↦ ⟨w, h, rfl⟩
  rw [← hm (f.obj k), ← hm (g.obj k), hk]

set_option backward.isDefEq.respectTransparency false in
private theorem generatorPreimageBelow (p : P) (z : GlobalGenerator F n)
    (hp : ∀ k (x : P), (x : WithTop P) ∈ (z.2.1.obj k).chain.finset → x ≤ p) :
    ∃ w, generatorToGlobal F n p w = z := by
  obtain ⟨x, h, v⟩ := z
  let a := x.unop.val
  have ha : a ≤ p := hp 0 a (h.obj 0).left
  let y : oppositeFlags (Set.Iic p) := op ⟨⟨a, ha⟩⟩
  let w := preimageConeSimplex ha h
  refine ⟨⟨y, w, v⟩, ?_⟩
  change (⟨x, (boundedConeWeightMap p y).app n w, v⟩ : GlobalGenerator F n) = ⟨x, h, v⟩
  rw [show (boundedConeWeightMap p y).app n w = h from preimageConeSimplex_image ha h hp]

private def preimageBaseSimplex {p a b : P} (ha : a ≤ p) (hb : b ≤ p)
    (f : (nerve (EndpointChain a b)).obj n) :
    (nerve (EndpointChain (⟨a, ha⟩ : Set.Iic p) ⟨b, hb⟩)).obj n where
  obj k := preimageFlag (OrderEmbedding.subtype (fun x : P ↦ x ≤ p)) (f.obj k)
  map e := homOfLE (preimageFlag_mono _ (f.map e).le)

private theorem preimageBaseSimplex_image {p a b : P} (ha : a ≤ p) (hb : b ≤ p)
    (f : (nerve (EndpointChain a b)).obj n)
    (hf : ∀ k x, x ∈ (f.obj k).chain.finset → x ≤ p) :
    (nerveMap (mapOrderHom (OrderHom.Subtype.val (fun x : P ↦ x ≤ p)) _ _).monotone.functor).app n
      (preimageBaseSimplex n ha hb f) = f := by
  apply nerve.ext_of_isThin
  funext k
  apply preimageFlag_image
  intro x hx
  exact ⟨⟨x, hf k x hx⟩, rfl⟩

private abbrev BoundRel (x y : GlobalGenerator F n) : Prop :=
  ∃ (p : P) (a b : BoundedGenerator F n p),
    generatorToGlobal F n p a = x ∧ generatorToGlobal F n p b = y ∧
      Quot.mk (BoundedBalance F n p) a = Quot.mk (BoundedBalance F n p) b

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem generatorBalance_to_bound [CategoryTheory.IsFiltered P]
    {x y : GlobalGenerator F n} (R : GlobalBalance F n x y) : BoundRel F n x y := by
  cases R with
  | @step x y h f v =>
    let i := coneFlagInclusion P
    let g := SimplicialPresheafDiagram.comp h (mapH i f)
    obtain ⟨p, hp⟩ := exists_bound_for_coneFlags (fun _ : PUnit ↦ y.unop.val) (fun _ ↦ g)
    have hh k (w : P) (hw : (w : WithTop P) ∈ (h.obj k).chain.finset) : w ≤ p := by
      apply hp PUnit.unit k w
      change (w : WithTop P) ∈ (((f.obj k).map
        (⟨fun z : P ↦ (z : WithTop P), fun _ _ l ↦ WithTop.coe_le_coe.2 l⟩ : P →o WithTop P)).comp
        (h.obj k)).chain.finset
      exact (mem_comp _ _ _).2 (Or.inr hw)
    have hf k (w : P) (hw : w ∈ (f.obj k).chain.finset) : w ≤ p := by
      apply hp PUnit.unit k w
      change (w : WithTop P) ∈ (((f.obj k).map
        (⟨fun z : P ↦ (z : WithTop P), fun _ _ l ↦ WithTop.coe_le_coe.2 l⟩ : P →o WithTop P)).comp
        (h.obj k)).chain.finset
      exact (mem_comp _ _ _).2 (Or.inl ((mem_map _ _ _).2 ⟨w, hw, rfl⟩))
    have hx : x.unop.val ≤ p := hh 0 x.unop.val (h.obj 0).left
    have hy : y.unop.val ≤ p := hf 0 y.unop.val (f.obj 0).left
    let x' : oppositeFlags (Set.Iic p) := op ⟨⟨x.unop.val, hx⟩⟩
    let y' : oppositeFlags (Set.Iic p) := op ⟨⟨y.unop.val, hy⟩⟩
    let j := coneFlagInclusion (Set.Iic p)
    let G := boundedRestriction p F
    let h' : H (coneTip (Set.Iic p)) (j.obj x') n := preimageConeSimplex hx h
    let f' : H x' y' n := preimageBaseSimplex n hy hx f
    have hH : (boundedConeWeightMap p x').app n h' = h := preimageConeSimplex_image hx h hh
    have hF : mapH (boundedFlagInclusion p) f' = f := preimageBaseSimplex_image n hy hx f hf
    let left : BoundedGenerator F n p := ⟨x', h', act G.diagram.presheaf f' v⟩
    let right : BoundedGenerator F n p := ⟨y', SimplicialPresheafDiagram.comp h' (mapH j f'), v⟩
    have hBal : BoundedBalance F n p left right :=
      Balance.step (i := j) (F := G.diagram.presheaf) (d := coneTip (Set.Iic p)) h' f' v
    refine ⟨p, left, right, ?_, ?_, Quot.sound hBal⟩
    · change (⟨x, (boundedConeWeightMap p x').app n h', act G.diagram.presheaf f' v⟩ :
        GlobalGenerator F n) = ⟨x, h, act F.diagram.presheaf f v⟩
      have he : act G.diagram.presheaf f' v = act F.diagram.presheaf (mapH (boundedFlagInclusion p) f') v :=
        restrict_act _ _ _ _
      rw [hH, he, hF]
      rfl
    · change (⟨y, (boundedConeWeightMap p y').app n
        (SimplicialPresheafDiagram.comp h' (mapH j f')), v⟩ : GlobalGenerator F n) = ⟨y, g, v⟩
      have he := boundedConeWeightCompatible p (x := x') (y := y') (n := n) h' f'
      rw [he, hH, hF]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem boundedCoendOrderMap_on_generator {p q : P} (h : p ≤ q)
    (z : BoundedGenerator F n p) :
    (boundedCoendOrderMap h F).hom.app n (Quot.mk (BoundedBalance F n p) z) =
      Quot.mk (BoundedBalance F n q) (generatorToBound F n h z) := by
  obtain ⟨x, f, v⟩ := z
  change Quot.mk (BoundedBalance F n q) ⟨(boundIndexMap h).obj x, (boundWeightMap h x).app n f,
    (component (boundRestrictionMap h F).hom x).app n v⟩ = _
  rw [show component (boundRestrictionMap h F).hom x = 𝟙 _ from
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _, NatTrans.id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem boundedCoendToGlobal_on_generator (p : P) (z : BoundedGenerator F n p) :
    (boundedCoendToGlobal p F).hom.app n (Quot.mk (BoundedBalance F n p) z) =
      Quot.mk (GlobalBalance F n) (generatorToGlobal F n p z) := by
  obtain ⟨x, f, v⟩ := z
  change Quot.mk (GlobalBalance F n) ⟨(boundedFlagInclusion p).obj x, (boundedConeWeightMap p x).app n f,
    (component (𝟙 (boundedRestriction p F).diagram) x).app n v⟩ = _
  rw [component_id, NatTrans.id_app]
  rfl

private theorem moveBoundedEquality {p q : P} (h : p ≤ q)
    {x y : BoundedGenerator F n p}
    (he : Quot.mk (BoundedBalance F n p) x = Quot.mk (BoundedBalance F n p) y) :
    Quot.mk (BoundedBalance F n q) (generatorToBound F n h x) =
      Quot.mk (BoundedBalance F n q) (generatorToBound F n h y) := by
  rw [← boundedCoendOrderMap_on_generator F n h x, ← boundedCoendOrderMap_on_generator F n h y, he]

private theorem eqvGen_to_bound [CategoryTheory.IsFiltered P] {x y : GlobalGenerator F n}
    (R : Relation.EqvGen (GlobalBalance F n) x y) : BoundRel F n x y := by
  induction R with
  | rel _ _ r => exact generatorBalance_to_bound F n r
  | refl x =>
    obtain ⟨p, hp⟩ := exists_bound_for_coneFlags (fun _ : PUnit ↦ x.1.unop.val) (fun _ ↦ x.2.1)
    obtain ⟨t, ht⟩ := generatorPreimageBelow F n p x (hp PUnit.unit)
    exact ⟨p, t, t, ht, ht, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨p, a, b, ha, hb, h⟩ := ih
    exact ⟨p, b, a, hb, ha, h.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨p, a, b, ha, hb, h₁⟩ := ih₁
    obtain ⟨q, c, d, hc, hd, h₂⟩ := ih₂
    let r := IsFiltered.max p q
    let hp : p ≤ r := leOfHom (IsFiltered.leftToMax p q)
    let hq : q ≤ r := leOfHom (IsFiltered.rightToMax p q)
    have hbc : generatorToBound F n hp b = generatorToBound F n hq c :=
      generatorToGlobal_injective F n r
        ((generatorToGlobal_atBound F n hp b).trans (hb.trans
          (hc.symm.trans (generatorToGlobal_atBound F n hq c).symm)))
    refine ⟨r, generatorToBound F n hp a, generatorToBound F n hq d,
      (generatorToGlobal_atBound F n hp a).trans ha,
      (generatorToGlobal_atBound F n hq d).trans hd, ?_⟩
    exact ((moveBoundedEquality F n hp h₁).trans (congrArg (Quot.mk _) hbc)).trans
      (moveBoundedEquality F n hq h₂)

/-- Equality of simplices in the global coend is already witnessed at a
common later bound. Every generating coend relation and every finite chain
of such relations lifts to the bounded coends. -/
theorem boundedCoendToGlobal_eventualEquality [CategoryTheory.IsFiltered P] {p q : P}
    (x : (boundedMarkedConeCoend p (boundedRestriction p F)).obj.obj n)
    (y : (boundedMarkedConeCoend q (boundedRestriction q F)).obj.obj n)
    (h : (boundedCoendToGlobal p F).hom.app n x = (boundedCoendToGlobal q F).hom.app n y) :
    ∃ (r : P) (hp : p ≤ r) (hq : q ≤ r),
      (boundedCoendOrderMap hp F).hom.app n x = (boundedCoendOrderMap hq F).hom.app n y := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep x
  obtain ⟨y, rfl⟩ := Quot.exists_rep y
  rw [boundedCoendToGlobal_on_generator, boundedCoendToGlobal_on_generator] at h
  obtain ⟨b, l, r, hl, hr, he⟩ := eqvGen_to_bound F n (Quot.eq.1 h)
  let s := IsFiltered.max p q
  let t := IsFiltered.max s b
  let hs : s ≤ t := leOfHom (IsFiltered.leftToMax s b)
  let hb : b ≤ t := leOfHom (IsFiltered.rightToMax s b)
  let hp : p ≤ t := (leOfHom (IsFiltered.leftToMax p q)).trans hs
  let hq : q ≤ t := (leOfHom (IsFiltered.rightToMax p q)).trans hs
  refine ⟨t, hp, hq, ?_⟩
  rw [boundedCoendOrderMap_on_generator, boundedCoendOrderMap_on_generator]
  have h₀ : generatorToBound F n hp x = generatorToBound F n hb l :=
    generatorToGlobal_injective F n t ((generatorToGlobal_atBound F n hp x).trans
      (hl.symm.trans (generatorToGlobal_atBound F n hb l).symm))
  have h₁ : generatorToBound F n hq y = generatorToBound F n hb r :=
    generatorToGlobal_injective F n t ((generatorToGlobal_atBound F n hq y).trans
      (hr.symm.trans (generatorToGlobal_atBound F n hb r).symm))
  rw [h₀, h₁]
  exact moveBoundedEquality F n hb he

end Generators

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- Every marked global edge comes from a marked edge at one original
bound, with the actual comparison on the endpoints and edge. -/
theorem exists_marked_boundedCoendToGlobal_preimage [CategoryTheory.IsFiltered P]
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P))
    (e : (Δ[1] : SSet.{u}) ⟶ (globalMarkedConeCoend P F).obj)
    (he : e ∈ (globalMarkedConeCoend P F).marked) :
    ∃ (p : P) (a : (Δ[1] : SSet.{u}) ⟶ (boundedMarkedConeCoend p (boundedRestriction p F)).obj),
      a ∈ (boundedMarkedConeCoend p (boundedRestriction p F)).marked ∧
      a ≫ (boundedCoendToGlobal p F).hom = e := by
  obtain ⟨x, h, a, ha, heq⟩ := (extensionMarked_iff_generator _ F e).1 he
  let z := (⟨x, h, SSet.yonedaEquiv a⟩ : GlobalGenerator F (op ⦋1⦌))
  obtain ⟨p, hp⟩ := exists_bound_for_coneFlags (fun _ : PUnit ↦ x.unop.val) (fun _ ↦ h)
  have hx : x.unop.val ≤ p := hp PUnit.unit 0 x.unop.val (h.obj 0).left
  let x' : oppositeFlags (Set.Iic p) := op ⟨⟨x.unop.val, hx⟩⟩
  let h' : H (coneTip (Set.Iic p)) ((coneFlagInclusion (Set.Iic p)).obj x') (op ⦋1⦌) :=
    preimageConeSimplex hx h
  let z' : BoundedGenerator F (op ⦋1⦌) p := ⟨x', h', SSet.yonedaEquiv a⟩
  let b : (Δ[1] : SSet.{u}) ⟶ (boundedMarkedConeCoend p (boundedRestriction p F)).obj :=
    SSet.yonedaEquiv.symm (Quot.mk (BoundedBalance F (op ⦋1⦌) p) z')
  refine ⟨p, b, ?_, ?_⟩
  · exact (extensionMarked_iff_generator _ _ _).2 ⟨x', h', a, ha, Equiv.apply_symm_apply _ _⟩
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, boundedCoendToGlobal_on_generator]
    have hz : generatorToGlobal F (op ⦋1⦌) p z' = z := by
      change (⟨x, (boundedConeWeightMap p x').app (op ⦋1⦌) h', SSet.yonedaEquiv a⟩ :
        GlobalGenerator F (op ⦋1⦌)) = z
      rw [show (boundedConeWeightMap p x').app (op ⦋1⦌) h' = h from
        preimageConeSimplex_image hx h (hp PUnit.unit)]
    exact (congrArg (Quot.mk _) hz).trans heq.symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual marked coend is the ordinary filtered colimit of its actual
bounded coends. The underlying simplices and marking have separate
finite-support witnesses. -/
def isColimit_boundedMarkedCoendCocone [CategoryTheory.IsFiltered P]
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) :
    IsColimit (boundedMarkedCoendCocone F) := by
  let c := boundedMarkedCoendCocone F
  let U := MarkedSSet.forget.{u}
  let hC : IsColimit (U.mapCocone c) :=
    evaluationJointlyReflectsColimits _ fun n ↦
      Types.FilteredColimit.isColimitOf _ _ (by
        intro z
        obtain ⟨p, w, h⟩ := exists_boundedCoendToGlobal_preimage F n z
        exact ⟨p, w, h.symm⟩) (by
        intro p q x y h
        obtain ⟨r, hp, hq, hr⟩ := boundedCoendToGlobal_eventualEquality F n x y h
        exact ⟨r, homOfLE hp, homOfLE hq, hr⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    refine ⟨hC.desc (U.mapCocone s), ?_⟩
    intro e he
    obtain ⟨p, a, ha, h⟩ := exists_marked_boundedCoendToGlobal_preimage F e he
    rw [← h, Category.assoc]
    have hfac : (boundedCoendToGlobal p F).hom ≫ hC.desc (U.mapCocone s) = (s.ι.app p).hom :=
      hC.fac (U.mapCocone s) p
    rw [hfac]
    exact (s.ι.app p).map_mem ha
  · intro s p
    apply MarkedSSet.hom_ext
    exact hC.fac (U.mapCocone s) p
  · intro s m hm
    apply MarkedSSet.hom_ext
    exact hC.uniq (U.mapCocone s) m.hom (fun p ↦ congrArg MarkedSSet.Hom.hom (hm p))

end

end HigherToposTheory.EndpointChain
