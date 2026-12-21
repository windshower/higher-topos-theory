module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter3.SharpRightAnodyne
import all HigherToposTheory.Chapter2.RightFibrationSimplexFiber
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section


open SimplicialPresheafDiagram MarkedSimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
private theorem translateIntoCoend {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    (F : MarkedSimplicialPresheafDiagram B) {x : B} {d : D}
    (h : H d (i.obj x) (op ⦋1⦌)) (e : (Δ[1] : SSet.{u}) ⟶ F.diagram.presheaf.value x) :
    SSet.yonedaEquiv (((SimplicialPresheafDiagram.extend i).obj F.diagram).presheaf.translateSimplex
      (SSet.yonedaEquiv.symm h) (e ≫ extendUnitComponent i F x)) =
      Quot.mk (Balance i F.diagram.presheaf d (op ⦋1⦌)) ⟨x, h, SSet.yonedaEquiv e⟩ := by
  rw [SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
  rw [show SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm h) (e ≫ extendUnitComponent i F x)) =
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm h), SSet.yonedaEquiv (e ≫ extendUnitComponent i F x))
      from rfl, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change act ((SimplicialPresheafDiagram.extend i).obj F.diagram).presheaf h
    ((extendUnitComponent i F x).app (op ⦋1⦌) (SSet.yonedaEquiv e)) = _
  have hu : extendUnitComponent i F x = unitValue i F.diagram.presheaf x := by
    change component (extensionUnit i F.diagram ≫
      (SimplicialPresheafDiagram.restrict i).map (𝟙 _)) x = _
    rw [CategoryTheory.Functor.map_id (SimplicialPresheafDiagram.restrict i),
      Category.comp_id, extensionUnit_component]
  rw [extend_act, hu]
  change Quot.mk (Balance i F.diagram.presheaf d (op ⦋1⦌))
      ⟨x, SimplicialPresheafDiagram.comp h (lid (i.obj x) _), SSet.yonedaEquiv e⟩ = _
  rw [comp_rid]

open SimplicialPresheafDiagram MarkedSimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
private theorem extensionMarked_iff_generator {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    (F : MarkedSimplicialPresheafDiagram B) {d : D}
    (e : (Δ[1] : SSet.{u}) ⟶ (((MarkedSimplicialPresheafDiagram.extend i).obj F).value d).obj) :
    e ∈ (MarkedSimplicialPresheafDiagram.extend i |>.obj F).marked d ↔
      ∃ (x : B) (h : H d (i.obj x) (op ⦋1⦌)) (a : (Δ[1] : SSet.{u}) ⟶ F.diagram.presheaf.value x),
        a ∈ F.marked x ∧ SSet.yonedaEquiv e =
          Quot.mk (Balance i F.diagram.presheaf d (op ⦋1⦌)) ⟨x, h, SSet.yonedaEquiv a⟩ := by
  constructor
  · rintro ⟨y, g, v, hv, rfl⟩
    rcases hv with ⟨z, rfl⟩ | ⟨x, rfl, a, ha, rfl⟩
    · refine Quot.inductionOn z ?_
      rintro ⟨x, h, w⟩
      let q := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      refine ⟨x, SimplicialPresheafDiagram.comp (SSet.yonedaEquiv g)
        ((y ⟶[SSet.{u}] i.obj x).map q h), SSet.const w, F.const_mem _ _, ?_⟩
      rw [SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
      change act ((SimplicialPresheafDiagram.extend i).obj F.diagram).presheaf (SSet.yonedaEquiv g)
        (Quot.mk (Balance i F.diagram.presheaf y (op ⦋1⦌))
          ⟨x, (y ⟶[SSet.{u}] i.obj x).map q h, (F.diagram.presheaf.value x).map q w⟩) = _
      rw [extend_act]
      rfl
    · simp only [eqToHom_refl, Category.comp_id]
      refine ⟨x, SSet.yonedaEquiv g, a, ha, ?_⟩
      have h := translateIntoCoend i F (SSet.yonedaEquiv g) a
      rw [Equiv.symm_apply_apply] at h
      exact h
  · rintro ⟨x, h, a, ha, he⟩
    refine ⟨i.obj x, SSet.yonedaEquiv.symm h, a ≫ extendUnitComponent i F x,
      Or.inr ⟨x, rfl, a, ha, by simp⟩, ?_⟩
    exact SSet.yonedaEquiv.injective (he.trans (translateIntoCoend i F h a).symm)


section CoendWeightChange

variable {B D B' D' : SmallSimplicialCategory.{u}}
variable (i : B ⟶ D) (i' : B' ⟶ D') (j : B ⟶ B')
variable (F : MarkedSimplicialPresheafDiagram B') (d : D) (d' : D')

abbrev restricted := (MarkedSimplicialPresheafDiagram.restrict j).obj F

open SimplicialPresheafDiagram in
/-- A change of the actual coend weights over an indexing functor respects
the balanced relations. -/
def CoendWeightCompatible
    (φ : ∀ x : B, (d ⟶[SSet.{u}] i.obj x) ⟶ (d' ⟶[SSet.{u}] i'.obj (j.obj x))) : Prop :=
  ∀ {x y : B} {n : SimplexCategoryᵒᵖ} (h : H d (i.obj x) n) (f : H x y n),
    (φ y).app n (SimplicialPresheafDiagram.comp h (mapH i f)) =
      SimplicialPresheafDiagram.comp ((φ x).app n h) (mapH i' (mapH j f))

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- The map of actual coends induced by a compatible change of weights.
The stage simplices and their markings are carried by restriction. -/
def markedCoendMapOfWeights
    (G : MarkedSimplicialPresheafDiagram B) (η : G ⟶ restricted j F)
    (φ : ∀ x : B, (d ⟶[SSet.{u}] i.obj x) ⟶ (d' ⟶[SSet.{u}] i'.obj (j.obj x)))
    (hφ : CoendWeightCompatible i i' j d d' φ) :
    ((MarkedSimplicialPresheafDiagram.extend i).obj G).value d ⟶
      ((MarkedSimplicialPresheafDiagram.extend i').obj F).value d' := by
  let push (n : SimplexCategoryᵒᵖ) : Generator i G.diagram.presheaf d n →
      Generator i' F.diagram.presheaf d' n :=
    fun ⟨x, h, v⟩ ↦ ⟨j.obj x, (φ x).app n h, (component η.hom x).app n v⟩
  have hpush n {x y} (e : Balance i G.diagram.presheaf d n x y) :
      Balance i' F.diagram.presheaf d' n (push n x) (push n y) := by
    cases e with
    | @step x y h f v =>
      change Balance i' F.diagram.presheaf d' n
        ⟨j.obj x, (φ x).app n h, (component η.hom x).app n (act G.diagram.presheaf f v)⟩
        ⟨j.obj y, (φ y).app n (SimplicialPresheafDiagram.comp h (mapH i f)), (component η.hom y).app n v⟩
      rw [hφ h f, mapValue_act η.hom]
      have ha : act (restricted j F).diagram.presheaf f ((η.hom.mapValue y).app n v) =
          act F.diagram.presheaf (mapH j f) ((η.hom.mapValue y).app n v) :=
        restrict_act j F.diagram f ((component η.hom y).app n v)
      rw [ha]
      exact Balance.step _ _ _
  let square : coendValue i G.diagram.presheaf d ⟶ coendValue i' F.diagram.presheaf d' :=
    ⟨fun n ↦ ↾(Quot.map (push n) (@hpush n)), by
      intro n m a
      apply ConcreteCategory.hom_ext
      intro z
      refine Quot.inductionOn z ?_
      rintro ⟨x, h, v⟩
      change Quot.mk (Balance i' F.diagram.presheaf d' m)
          ⟨j.obj x, (φ x).app m ((d ⟶[SSet.{u}] i.obj x).map a h),
            (component η.hom x).app m ((G.diagram.presheaf.value x).map a v)⟩ =
        Quot.mk (Balance i' F.diagram.presheaf d' m)
          ⟨j.obj x, (d' ⟶[SSet.{u}] i'.obj (j.obj x)).map a ((φ x).app n h),
            (F.diagram.presheaf.value (j.obj x)).map a ((component η.hom x).app n v)⟩
      rw [(φ x).naturality_apply, (component η.hom x).naturality_apply]
      rfl⟩
  refine ⟨square, ?_⟩
  intro e he
  obtain ⟨x, h, a, ha, heq⟩ := (extensionMarked_iff_generator i G e).1 he
  refine (extensionMarked_iff_generator i' F _).2
    ⟨j.obj x, (φ x).app _ h, a ≫ component η.hom x, η.map_mem x ha, ?_⟩
  rw [SSet.yonedaEquiv_comp, heq, SSet.yonedaEquiv_comp]
  rfl

end CoendWeightChange

variable {P : Type u} [PartialOrder P]

abbrev boundedMaximum (p : P) : oppositeFlags (Set.Iic p) :=
  op ⟨⟨p, le_rfl⟩⟩

abbrev coneTip (Q : Type u) [PartialOrder Q] : oppositeFlags (WithTop Q) :=
  op ⟨⊤⟩

private abbrev collapse (p : P) := oppositeFlagMap (collapseBoundedTip p)

private theorem collapse_inclusion_hom {p : P} {x y : oppositeFlags (Set.Iic p)}
    {n : SimplexCategoryᵒᵖ} (f : (x ⟶[SSet.{u}] y).obj n) :
    ((collapse p).map ((coneFlagInclusion (Set.Iic p)).obj x)
        ((coneFlagInclusion (Set.Iic p)).obj y)).app n
          (((coneFlagInclusion (Set.Iic p)).map x y).app n f) = f := by
  apply nerve.ext_of_isThin
  funext k
  change ((f.obj k).map (boundedTipIncl p)).map (collapseBoundedTip p) = f.obj k
  rw [map_map]
  ext z
  rw [mem_map]
  change (∃ a, a ∈ (f.obj k).chain.finset ∧ a = z) ↔ z ∈ (f.obj k).chain.finset
  simp

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- Projection from the genuine enriched coend at the added tip of a bounded
diagram to its given value at the bound. This evaluates the collapsed flag. -/
def boundedConeCoendProjection (p : P) (F : SimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    ((extend (coneFlagInclusion (Set.Iic p))).obj F).presheaf.value (coneTip (Set.Iic p)) ⟶
      F.presheaf.value (boundedMaximum p) := by
  let i := coneFlagInclusion (Set.Iic p)
  let d := coneTip (Set.Iic p)
  let k := collapse p
  let descend (n : SimplexCategoryᵒᵖ) : Generator i F.presheaf d n →
      (F.presheaf.value (boundedMaximum p)).obj n :=
    fun z ↦ act F.presheaf ((k.map d (i.obj z.1)).app n z.2.1) z.2.2
  have balanced (n : SimplexCategoryᵒᵖ) (x y) (h : Balance i F.presheaf d n x y) :
      descend n x = descend n y := by
    cases h with
    | @step x y h f v =>
      change act F.presheaf (mapH k h) (act F.presheaf f v) =
        act F.presheaf (mapH k (SimplicialPresheafDiagram.comp h (mapH i f))) v
      rw [mapH_comp]
      have hf : mapH k (mapH i f) = f := collapse_inclusion_hom f
      rw [hf]
      exact (act_comp F.presheaf (mapH k h) f v).symm
  refine ⟨fun n ↦ ↾(Quot.lift (descend n) (balanced n)), ?_⟩
  intro a b t
  apply ConcreteCategory.hom_ext
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨x, h, v⟩
  change act F.presheaf (mapH k ((d ⟶[SSet.{u}] i.obj x).map t h))
      ((F.presheaf.value x).map t v) =
    (F.presheaf.value (boundedMaximum p)).map t (act F.presheaf (mapH k h) v)
  rw [mapH_naturality, act_map]
  rfl

open SimplicialPresheafDiagram in
/-- Include the given bound value via its original flag consisting of the
bound and the added tip. -/
def boundedConeCoendSection (p : P) (F : SimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    F.presheaf.value (boundedMaximum p) ⟶
      ((extend (coneFlagInclusion (Set.Iic p))).obj F).presheaf.value (coneTip (Set.Iic p)) := by
  let i := coneFlagInclusion (Set.Iic p)
  let d := coneTip (Set.Iic p)
  let b := boundedMaximum p
  let h (n : SimplexCategoryᵒᵖ) : H d (i.obj b) n :=
    (Functor.const _).obj (edge (a := (↑(⟨p, le_rfl⟩ : Set.Iic p) : WithTop (Set.Iic p))) le_top)
  refine ⟨fun n ↦ ↾fun v ↦ Quot.mk (Balance i F.presheaf d n) ⟨b, h n, v⟩, ?_⟩
  intro n m f
  apply ConcreteCategory.hom_ext
  intro v
  change Quot.mk (Balance i F.presheaf d m) ⟨b, h m, (F.presheaf.value b).map f v⟩ =
    Quot.mk (Balance i F.presheaf d m) ⟨b, (d ⟶[SSet.{u}] i.obj b).map f (h n),
      (F.presheaf.value b).map f v⟩
  congr 1

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the bound is a strict retraction of the bound leg. -/
theorem boundedConeCoendSection_projection (p : P)
    (F : SimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    boundedConeCoendSection p F ≫ boundedConeCoendProjection p F = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  let b := boundedMaximum p
  let path : H (coneTip (Set.Iic p)) ((coneFlagInclusion (Set.Iic p)).obj b) n :=
    (Functor.const _).obj (edge (a := (↑(⟨p, le_rfl⟩ : Set.Iic p) : WithTop (Set.Iic p))) le_top)
  change act F.presheaf (mapH (collapse p) path) v = v
  have h : mapH (collapse p) path = lid b n := by
    apply nerve.ext_of_isThin
    funext k
    have ht : (mapH (collapse p) path).obj k = single (⟨p, le_rfl⟩ : Set.Iic p) :=
      eq_single _
    exact ht
  rw [h]
  exact act_id F.presheaf b v

private def mixBoundedFlag {p : P} (a : Set.Iic p) :
    Fin 2 × EndpointChain (↑a : WithTop (Set.Iic p)) ⊤ →o
      EndpointChain (↑a : WithTop (Set.Iic p)) ⊤ where
  toFun z := if z.1 = 0 then z.2
    else appendBoundedTip a (z.2.map (collapseBoundedTip p))
  monotone' := by
    intro x y h
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
    · simpa only [hx, hy, ite_true] using h.2
    · simpa only [hx, hy, ite_true, ite_false] using h.2.trans (appendCollapse_le a y.2)
    · exfalso
      exact hx (Fin.le_zero_iff.mp (hy ▸ h.1))
    · simpa only [hx, hy, ite_false] using (appendBoundedTip a).monotone (map_mono _ h.2)

private def mixConeSimplex {p : P} {a : Set.Iic p} {n : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj n)
    (s : (nerve (EndpointChain (↑a : WithTop (Set.Iic p)) ⊤)).obj n) :
    (nerve (EndpointChain (↑a : WithTop (Set.Iic p)) ⊤)).obj n :=
  { obj := fun k ↦ mixBoundedFlag a ((stdSimplex.objEquiv t).toOrderHom k, s.obj k)
    map := fun e ↦ homOfLE ((mixBoundedFlag a).monotone
      ⟨(stdSimplex.objEquiv t).toOrderHom.monotone e.le, (s.map e).le⟩) }

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- At the coend level the marked cone weights insert the bounded tip in
each flag. The construction uses the actual coend balance relation. -/
def boundedConeCoendCylinder (p : P)
    (F : SimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    (Δ[1] : SSet.{u}) ⊗ (((extend (coneFlagInclusion (Set.Iic p))).obj F).presheaf.value
      (coneTip (Set.Iic p))) ⟶
      ((extend (coneFlagInclusion (Set.Iic p))).obj F).presheaf.value (coneTip (Set.Iic p)) := by
  let i := coneFlagInclusion (Set.Iic p)
  let d := coneTip (Set.Iic p)
  let mix (n : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj n) :
      Generator i F.presheaf d n → Generator i F.presheaf d n :=
    fun ⟨x, h, v⟩ ↦ ⟨x, mixConeSimplex (a := x.unop.val) t h, v⟩
  have hb (n : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj n) (x y)
      (h : Balance i F.presheaf d n x y) :
      Balance i F.presheaf d n (mix n t x) (mix n t y) := by
    cases h with
    | @step x y h f v =>
      have hm : mixConeSimplex (a := y.unop.val) t
          (SimplicialPresheafDiagram.comp h (mapH i f)) =
        SimplicialPresheafDiagram.comp (x := d) (y := i.obj x) (z := i.obj y)
          (mixConeSimplex (a := x.unop.val) t h) (mapH i f) := by
        apply nerve.ext_of_isThin
        funext l
        change (if (stdSimplex.objEquiv t).toOrderHom l = 0 then
            ((f.obj l).map (boundedTipIncl p)).comp (h.obj l)
          else appendBoundedTip y.unop.val
            ((((f.obj l).map (boundedTipIncl p)).comp (h.obj l)).map (collapseBoundedTip p))) =
          ((f.obj l).map (boundedTipIncl p)).comp
            (if (stdSimplex.objEquiv t).toOrderHom l = 0 then h.obj l
             else appendBoundedTip x.unop.val ((h.obj l).map (collapseBoundedTip p)))
        split
        · rfl
        · exact boundedTipInsertion_comp y.unop.val x.unop.val
            ((f.obj l).map (boundedTipIncl p)) (h.obj l)
      change Balance i F.presheaf d n ⟨x, mixConeSimplex (a := x.unop.val) t h, act F.presheaf f v⟩
        ⟨y, mixConeSimplex (a := y.unop.val) t (SimplicialPresheafDiagram.comp h (mapH i f)), v⟩
      rw [hm]
      exact Balance.step _ _ _
  refine ⟨fun n ↦ ↾fun z ↦ Quot.map (mix n z.1) (hb n z.1) z.2, ?_⟩
  intro n m a
  apply ConcreteCategory.hom_ext
  rintro ⟨t, z⟩
  refine Quot.inductionOn z ?_
  rintro ⟨x, h, v⟩
  change Quot.mk (Balance i F.presheaf d m)
      ⟨x, mixConeSimplex (a := x.unop.val) ((Δ[1] : SSet.{u}).map a t)
        ((d ⟶[SSet.{u}] i.obj x).map a h), (F.presheaf.value x).map a v⟩ =
    Quot.mk (Balance i F.presheaf d m)
      ⟨x, (d ⟶[SSet.{u}] i.obj x).map a (mixConeSimplex (a := x.unop.val) t h),
        (F.presheaf.value x).map a v⟩
  congr 1

abbrev coneIntervalVertex (t : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ t)

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- At the first endpoint the balanced cylinder is the identity. -/
theorem boundedConeCoendCylinder_zero (p : P)
    (F : SimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    lift (SSet.const (coneIntervalVertex 0)) (𝟙 _) ≫ boundedConeCoendCylinder p F = 𝟙 _ := by
  let i := coneFlagInclusion (Set.Iic p)
  let d := coneTip (Set.Iic p)
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨x, h, v⟩
  let t : (Δ[1] : SSet.{u}).obj n :=
    (Δ[1] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (coneIntervalVertex 0)
  change Quot.mk (Balance i F.presheaf d n) ⟨x, mixConeSimplex (a := x.unop.val) t h, v⟩ =
    Quot.mk (Balance i F.presheaf d n) ⟨x, h, v⟩
  have ht : mixConeSimplex (a := x.unop.val) t h = h := by
    apply nerve.ext_of_isThin
    funext l
    change (if (0 : Fin 2) = 0 then h.obj l else
      appendBoundedTip x.unop.val ((h.obj l).map (collapseBoundedTip p))) = h.obj l
    exact ite_eq_left rfl
  rw [ht]

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- At the second endpoint the balanced cylinder factors through the actual
bound value. The equality is one use of the coend balance relation. -/
theorem boundedConeCoendCylinder_one (p : P)
    (F : SimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    lift (SSet.const (coneIntervalVertex 1)) (𝟙 _) ≫ boundedConeCoendCylinder p F =
      boundedConeCoendProjection p F ≫ boundedConeCoendSection p F := by
  let i := coneFlagInclusion (Set.Iic p)
  let d := coneTip (Set.Iic p)
  let b := boundedMaximum p
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨x, h, v⟩
  let path : H d (i.obj b) n :=
    (Functor.const _).obj (edge (a := (↑(⟨p, le_rfl⟩ : Set.Iic p) : WithTop (Set.Iic p))) le_top)
  let t : (Δ[1] : SSet.{u}).obj n :=
    (Δ[1] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (coneIntervalVertex 1)
  let g : H b x n := mapH (collapse p) h
  have ht : (mixConeSimplex (a := x.unop.val) t h : H d (i.obj x) n) =
      SimplicialPresheafDiagram.comp path (mapH i g) := by
    apply nerve.ext_of_isThin
    funext l
    change (if (1 : Fin 2) = 0 then h.obj l else
      appendBoundedTip x.unop.val ((h.obj l).map (collapseBoundedTip p))) = _
    rw [ite_eq_right (by decide)]
    rfl
  change Quot.mk (Balance i F.presheaf d n) ⟨x, mixConeSimplex (a := x.unop.val) t h, v⟩ =
    Quot.mk (Balance i F.presheaf d n) ⟨b, path, act F.presheaf g v⟩
  rw [ht]
  exact (Quot.sound (Balance.step path g v)).symm

/-- The marked enriched coend of the given bounded diagram at its added tip. -/
abbrev boundedMarkedConeCoend (p : P)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) : MarkedSSet.{u} :=
  ((MarkedSimplicialPresheafDiagram.extend (coneFlagInclusion (Set.Iic p))).obj F).value
    (coneTip (Set.Iic p))

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- The marked coend projection preserves the given marking on the bound. -/
def boundedMarkedConeCoendProjection (p : P)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    boundedMarkedConeCoend p F ⟶ F.value (boundedMaximum p) := by
  refine ⟨boundedConeCoendProjection p F.diagram, ?_⟩
  intro e he
  obtain ⟨x, h, a, ha, hh⟩ := (extensionMarked_iff_generator _ F e).1 he
  let g := SSet.yonedaEquiv.symm (mapH (collapse p) h)
  have H : e ≫ boundedConeCoendProjection p F.diagram =
      F.diagram.presheaf.translateSimplex g a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, hh, SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
    change act F.diagram.presheaf (mapH (collapse p) h) (SSet.yonedaEquiv a) =
      act F.diagram.presheaf (SSet.yonedaEquiv g) (SSet.yonedaEquiv a)
    rw [Equiv.apply_symm_apply]
  rw [H]
  exact F.action_mem g ha


open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- The bound leg of the marked coend uses the original marked stage. -/
def boundedMarkedConeCoendSection (p : P)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    F.value (boundedMaximum p) ⟶ boundedMarkedConeCoend p F := by
  refine ⟨boundedConeCoendSection p F.diagram, ?_⟩
  intro e he
  apply (extensionMarked_iff_generator _ F _).2
  let path : H (coneTip (Set.Iic p)) ((coneFlagInclusion (Set.Iic p)).obj (boundedMaximum p))
      (op ⦋1⦌) :=
    (Functor.const _).obj (edge (a := (↑(⟨p, le_rfl⟩ : Set.Iic p) : WithTop (Set.Iic p))) le_top)
  refine ⟨boundedMaximum p, path, e, he, ?_⟩
  rw [SSet.yonedaEquiv_comp]
  rfl

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- The bounded coend cylinder keeps the original marked stage simplex
and changes only its cone flag. -/
def boundedMarkedConeCoendCylinder (p : P)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ boundedMarkedConeCoend p F ⟶
      boundedMarkedConeCoend p F := by
  let i := coneFlagInclusion (Set.Iic p)
  let d := coneTip (Set.Iic p)
  refine ⟨boundedConeCoendCylinder p F.diagram, ?_⟩
  intro e he
  let left := e ≫ fst (Δ[1] : SSet.{u}) (boundedMarkedConeCoend p F).obj
  let right := e ≫ snd (Δ[1] : SSet.{u}) (boundedMarkedConeCoend p F).obj
  have hm : right ∈ (boundedMarkedConeCoend p F).marked := he.2
  obtain ⟨x, h, a, ha, hh⟩ := (extensionMarked_iff_generator i F right).1 hm
  let t := SSet.yonedaEquiv left
  apply (extensionMarked_iff_generator i F _).2
  refine ⟨x, mixConeSimplex (a := x.unop.val) t h, a, ha, ?_⟩
  rw [SSet.yonedaEquiv_comp]
  have heq : SSet.yonedaEquiv e = (t, SSet.yonedaEquiv right) := by
    apply Prod.ext
    · exact (SSet.yonedaEquiv_comp e (fst _ _)).symm
    · exact (SSet.yonedaEquiv_comp e (snd _ _)).symm
  rw [heq, hh]
  rfl

/-- The specified endpoint of the maximally marked interval cylinder. -/
def markedCylinderEnd (M : MarkedSSet.{u}) (t : Fin 2) :
    M ⟶ MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ M :=
  lift (MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map (stdSimplex.δ t.rev)) (𝟙 M)

theorem markedCylinderEnd_snd (M : MarkedSSet.{u}) (t : Fin 2) :
    markedCylinderEnd M t ≫ snd _ _ = 𝟙 M :=
  lift_snd _ _

theorem markedCylinderEnd_fst (M : MarkedSSet.{u}) (t : Fin 2) :
    markedCylinderEnd M t ≫ fst _ _ =
      MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map (stdSimplex.δ t.rev) :=
  lift_fst _ _

set_option backward.isDefEq.respectTransparency false in
private theorem markedCylinderEnd_one_markedAnodyne (M : MarkedSSet.{u}) :
    MarkedSSet.markedAnodyne (markedCylinderEnd M (1 : Fin 2)) := by
  let a := MarkedSSet.sharp.map (stdSimplex.δ.{u} (0 : Fin 2))
  have ha : MarkedSSet.markedAnodyne (a ▷ M) :=
    MarkedSSet.markedAnodyne_whiskerRight
      (MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne rightAnodyneExtensions_terminalCoface) M
  let e := (isTerminalTensorUnit (C := MarkedSSet.{u})).uniqueUpToIso MarkedSSet.isTerminalSharpPoint
  let j : M ≅ MarkedSSet.sharp.obj (Δ[0] : SSet.{u}) ⊗ M :=
    (λ_ M).symm ≪≫ (MonoidalCategory.tensorIso e (Iso.refl M))
  have hs : j.hom ≫ a ▷ M = markedCylinderEnd M (1 : Fin 2) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [markedCylinderEnd, lift_fst, Category.assoc, whiskerRight_fst]
      exact (Category.assoc j.hom _ a).symm.trans
        (congrArg (· ≫ a) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
    · simp only [markedCylinderEnd, lift_snd, Category.assoc, whiskerRight_snd, j, Iso.trans_hom,
        Iso.symm_hom, MonoidalCategory.tensorIso_hom, tensorHom_snd, Iso.refl_hom, Category.comp_id]
      exact (λ_ M).inv_hom_id
  rw [← hs]
  exact MarkedSSet.markedAnodyne.comp_mem _ _ (MorphismProperty.of_isIso _ _) ha

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- A strict retraction whose other composite is joined to the identity by
a marked cylinder gives an absolute Cartesian equivalence of its section. -/
theorem absoluteCartesianEquivalence_of_marked_retraction {T M : MarkedSSet.{u}}
    (s : T ⟶ M) (r : M ⟶ T)
    (h : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ M ⟶ M)
    (h₀ : markedCylinderEnd M 0 ≫ h = 𝟙 M)
    (h₁ : markedCylinderEnd M 1 ≫ h = r ≫ s)
    (hsr : s ≫ r = 𝟙 T) :
    MarkedSSet.absoluteCartesianEquivalences s := by
  obtain ⟨model, _, hmodel, -⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let : HomotopicalAlgebra.ModelCategory MarkedSSet.{u} := model
  let W := MarkedSSet.absoluteCartesianEquivalences.{u}
  let : W.ContainsIdentities := by
    change MarkedSSet.absoluteCartesianEquivalences.ContainsIdentities
    rw [← hmodel]
    infer_instance
  let : W.IsStableUnderRetracts := by
    change MarkedSSet.absoluteCartesianEquivalences.IsStableUnderRetracts
    rw [← hmodel]
    infer_instance
  have he₁ : W (markedCylinderEnd M 1) :=
    MarkedSSet.absoluteCartesianEquivalences_of_markedAnodyne _ (markedCylinderEnd_one_markedAnodyne M)
  have hp : W (snd (MarkedSSet.sharp.obj (Δ[1] : SSet.{u})) M) := by
    apply W.of_precomp _ _ he₁
    rw [markedCylinderEnd_snd]
    exact MorphismProperty.id_mem W _
  have he₀ : W (markedCylinderEnd M 0) := by
    apply W.of_postcomp _ _ hp
    rw [markedCylinderEnd_snd]
    exact MorphismProperty.id_mem W _
  have hw : W h := W.of_precomp _ _ he₀ (h₀ ▸ MorphismProperty.id_mem W M)
  have hrs : W (r ≫ s) := h₁ ▸ W.comp_mem _ _ he₁ hw
  apply W.of_retract ?_ hrs
  refine ⟨Arrow.homMk s (𝟙 M) ?_, Arrow.homMk r (𝟙 M) ?_, ?_⟩
  · change s ≫ (r ≫ s) = s ≫ 𝟙 M
    rw [Category.comp_id, ← Category.assoc, hsr, Category.id_comp]
  · exact (Category.comp_id (r ≫ s)).symm
  · apply Arrow.hom_ext
    · exact hsr
    · exact Category.comp_id (𝟙 M)

/-- The bound leg of the marked coend is a Cartesian equivalence through the
literal original bound flag. -/
theorem boundedMarkedConeCoendSection_absoluteCartesianEquivalence (p : P)
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags (Set.Iic p))) :
    MarkedSSet.absoluteCartesianEquivalences (boundedMarkedConeCoendSection p F) := by
  apply absoluteCartesianEquivalence_of_marked_retraction _
    (boundedMarkedConeCoendProjection p F) (boundedMarkedConeCoendCylinder p F)
  · exact MarkedSSet.hom_ext (boundedConeCoendCylinder_zero p F.diagram)
  · exact MarkedSSet.hom_ext (boundedConeCoendCylinder_one p F.diagram)
  · exact MarkedSSet.hom_ext (boundedConeCoendSection_projection p F.diagram)

end

end HigherToposTheory.EndpointChain
