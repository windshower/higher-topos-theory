module

public import HigherToposTheory.Chapter3.MarkedRelativeNerve
public import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
public import HigherToposTheory.Chapter3.CartesianTrivialFibrations
public import HigherToposTheory.Chapter3.RelativeNerveQuillen
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherToposTheory.Chapter3.MarkedPrismBaseChange
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import all HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
import all HigherToposTheory.Chapter3.RelativeNerve
import all HigherToposTheory.Chapter3.MarkedSliceAdjunctions
import all HigherToposTheory.Chapter3.MarkedRelativeNerve
import Mathlib.CategoryTheory.LiftingProperties.Over

/-!
# The left adjoint of the marked relative nerve

In [HTT Remark 3.2.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=217)
a simplex in the value of the left adjoint
has an input coordinate and a map from its last vertex to the value's
index. An edge is marked when its input coordinate is marked. The terminal
identity in each ordinary slice exhibits the marked counit as an absolute
Cartesian equivalence on diagrams with naturally marked quasicategory values.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

local notation "U" => MarkedSSet.forgetOver (nerve C)

/-- The value of the marked left adjoint with the marking pulled back from the input. -/
def markedLeftAdjointValue (X : MarkedSSetOver (nerve C)) (c : C) : MarkedSSet.{u} :=
  X.left.comap (leftAdjointValueToInput ((U).obj X) c)

set_option backward.isDefEq.respectTransparency false in
/-- The action on indices changes the arrow to the index and preserves the input marking. -/
def markedLeftAdjointObj (X : MarkedSSetOver (nerve C)) : C ⥤ MarkedSSet.{u} where
  obj := markedLeftAdjointValue X
  map {c d} f :=
    { hom := (leftAdjointObj ((U).obj X)).map f
      map_mem {e} he := by
        change e ≫ leftAdjointValueToInput ((U).obj X) c ∈ X.left.marked at he
        change (e ≫ (leftAdjointObj ((U).obj X)).map f) ≫
          leftAdjointValueToInput ((U).obj X) d ∈ X.left.marked
        erw [Category.assoc]
        exact he }
  map_id c := MarkedSSet.hom_ext ((leftAdjointObj ((U).obj X)).map_id c)
  map_comp f g := MarkedSSet.hom_ext ((leftAdjointObj ((U).obj X)).map_comp f g)

set_option backward.isDefEq.respectTransparency false in
/-- The original marked left adjoint on the slice over the sharply marked nerve. -/
def markedLeftAdjointFunctor : MarkedSSetOver (nerve C) ⥤ (C ⥤ MarkedSSet.{u}) where
  obj := markedLeftAdjointObj
  map {X Y} f :=
    { app := fun c ↦
        { hom := (leftAdjointFunctor.map ((U).map f)).app c
          map_mem {e} he := by
            change e ≫ leftAdjointValueToInput ((U).obj X) c ∈ X.left.marked at he
            change (e ≫ (leftAdjointFunctor.map ((U).map f)).app c) ≫
              leftAdjointValueToInput ((U).obj Y) c ∈ Y.left.marked
            erw [Category.assoc]
            have h : (leftAdjointFunctor.map ((U).map f)).app c ≫
                leftAdjointValueToInput ((U).obj Y) c =
                  leftAdjointValueToInput ((U).obj X) c ≫ f.left.hom := rfl
            erw [h, ← Category.assoc]
            exact f.left.map_mem he }
      naturality c d g := MarkedSSet.hom_ext ((leftAdjointFunctor.map ((U).map f)).naturality g) }
  map_id X := by
    apply NatTrans.ext
    funext c
    apply MarkedSSet.hom_ext
    change (leftAdjointFunctor.map ((U).map (𝟙 X))).app c = 𝟙 _
    rw [(U).map_id, leftAdjointFunctor.map_id]
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext c
    apply MarkedSSet.hom_ext
    change (leftAdjointFunctor.map ((U).map (f ≫ g))).app c =
      (leftAdjointFunctor.map ((U).map f)).app c ≫ (leftAdjointFunctor.map ((U).map g)).app c
    rw [(U).map_comp, leftAdjointFunctor.map_comp, NatTrans.comp_app]

set_option backward.isDefEq.respectTransparency false in
/-- Last-vertex evaluation of the original unit retains the entire input edge. -/
theorem unitMap_edgeTargetValue_toInput (X : Over (nerve C))
    (e : (Δ[1] : SSet.{u}) ⟶ X.left) :
    edgeTargetValue (e ≫ unitMap X) ≫ leftAdjointValueToInput X
      ((SSet.yonedaEquiv (e ≫ unitMap X)).base.obj 1) = e := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  unfold edgeTargetValue
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv.symm (prefixGenerator X x _ rfl (Fin.last 1)) ≫
    leftAdjointValueToInput X _ = SSet.yonedaEquiv.symm x
  erw [SSet.yonedaEquiv_symm_comp]
  exact congrArg SSet.yonedaEquiv.symm (by
    change X.left.map (prefixInclusion (le_refl 1)).op x = x
    rw [prefixInclusion_self]
    simp)

set_option backward.isDefEq.respectTransparency false in
/-- The original simplicial unit preserves markings at the terminal value of each edge. -/
def markedLeftAdjointUnit :
    𝟭 (MarkedSSetOver (nerve C)) ⟶ markedLeftAdjointFunctor ⋙ markedRelativeNerveFunctor where
  app X := Over.homMk
    { hom := unitMap ((U).obj X)
      map_mem {e} he :=
        (mem_markedRelativeNerve_iff _ _).2 (by
          change edgeTargetValue (e ≫ unitMap ((U).obj X)) ≫ leftAdjointValueToInput ((U).obj X) _ ∈
            X.left.marked
          rw [unitMap_edgeTargetValue_toInput]
          exact he) }
    (MarkedSSet.hom_ext (unitMap_projection ((U).obj X)))
  naturality X Y f :=
    Over.OverMorphism.ext (MarkedSSet.hom_ext
      (congrArg Over.Hom.left (leftAdjointUnit.naturality ((U).map f))))

set_option backward.isDefEq.respectTransparency false in
private theorem counit_edge (F : C ⥤ SSet.{u}) (c : C)
    (e : (Δ[1] : SSet.{u}) ⟶ (leftAdjointObj (relativeNerveFunctor.obj F)).obj c) :
    ∃ (f : (SSet.yonedaEquiv (e ≫ leftAdjointValueToInput
        (relativeNerveFunctor.obj F) c)).base.obj 1 ⟶ c),
      e ≫ (counitMap F).app c =
        edgeTargetValue (e ≫ leftAdjointValueToInput (relativeNerveFunctor.obj F) c) ≫ F.map f := by
  obtain ⟨⟨s, σ, hσ, f⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  change s.base = σ at hσ
  subst σ
  have h : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (⟨s, s.base, rfl, f⟩ : LeftAdjointSimplex (relativeNerveFunctor.obj F) c (op ⦋1⦌)) ≫
        leftAdjointValueToInput (relativeNerveFunctor.obj F) c) = s := by
    erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  refine ⟨eqToHom (congrArg (fun τ : Simplex F 1 ↦ τ.base.obj 1) h) ≫ f, ?_⟩
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change counitValue (⟨s, s.base, rfl, f⟩ :
    LeftAdjointSimplex (relativeNerveFunctor.obj F) c (op ⦋1⦌)) = _
  rw [counitValue_mk]
  unfold edgeTargetValue
  rw [SSet.yonedaEquiv_comp]
  revert h
  generalize SSet.yonedaEquiv (SSet.yonedaEquiv.symm
     (⟨s, s.base, rfl, f⟩ : LeftAdjointSimplex (relativeNerveFunctor.obj F) c (op ⦋1⦌)) ≫
       leftAdjointValueToInput (relativeNerveFunctor.obj F) c) = t
  intro hh
  subst t
  erw [Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original counit carries a marked input edge to its target value
transported along the arrow to the chosen index. -/
def markedLeftAdjointCounit :
    markedRelativeNerveFunctor (C := C) ⋙ markedLeftAdjointFunctor ⟶ 𝟭 (C ⥤ MarkedSSet.{u}) where
  app F :=
    { app := fun c ↦
        { hom := (counitMap (F ⋙ MarkedSSet.forget)).app c
          map_mem {e} he := by
            obtain ⟨f, hf⟩ := counit_edge (F ⋙ MarkedSSet.forget) c e
            change e ≫ (counitMap (F ⋙ MarkedSSet.forget)).app c ∈ (F.obj c).marked
            rw [hf]
            exact (F.map f).map_mem ((mem_markedRelativeNerve_iff F _).1 he) }
      naturality c d f := MarkedSSet.hom_ext ((counitMap (F ⋙ MarkedSSet.forget)).naturality f) }
  naturality F G f := by
    apply NatTrans.ext
    funext c
    apply MarkedSSet.hom_ext
    exact congrArg (fun t ↦ t.app c) (leftAdjointCounit.naturality
      (Functor.whiskerRight f MarkedSSet.forget))

set_option backward.isDefEq.respectTransparency false in
/-- The marked adjunction with the source's original marked relative nerve. -/
def markedAdjunction : markedLeftAdjointFunctor (C := C) ⊣ markedRelativeNerveFunctor where
  unit := markedLeftAdjointUnit
  counit := markedLeftAdjointCounit
  left_triangle_components X := by
    apply NatTrans.ext
    funext c
    apply MarkedSSet.hom_ext
    exact congrArg (fun t ↦ t.app c) (adjunction.left_triangle_components ((U).obj X))
  right_triangle_components F := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    exact congrArg Over.Hom.left (adjunction.right_triangle_components (F ⋙ MarkedSSet.forget))

/-- The unit of the marked adjunction preserves and reflects the input marking. -/
theorem markedAdjunction_unit_edge_mem_iff (X : MarkedSSetOver (nerve C))
    (e : (Δ[1] : SSet.{u}) ⟶ X.left.obj) :
    e ≫ (markedAdjunction.unit.app X).left.hom ∈
        (markedRelativeNerveFunctor.obj (markedLeftAdjointFunctor.obj X)).left.marked ↔
      e ∈ X.left.marked := by
  change edgeTargetValue (e ≫ unitMap ((U).obj X)) ≫ leftAdjointValueToInput ((U).obj X) _ ∈
      X.left.marked ↔ _
  erw [unitMap_edgeTargetValue_toInput]
  rfl

private theorem marked_trivialFibration_underlying {P Q : MarkedSSet.{u}} (p : P ⟶ Q)
    (hp : MarkedSSet.cofibrations.rlp p) :
    trivialKanFibrations p.hom ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ P.obj, e ≫ p.hom ∈ Q.marked → e ∈ P.marked := by
  let P' := MarkedSSetOver.mk P (SSet.stdSimplex.isTerminalObj₀.from P.obj)
  let Q' := MarkedSSetOver.mk Q (SSet.stdSimplex.isTerminalObj₀.from Q.obj)
  let p' : P' ⟶ Q' := Over.homMk p (by
    apply MarkedSSet.hom_ext
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hp' : (MarkedSSet.cofibrationsOver (Δ[0] : SSet.{u})).rlp p' := by
    intro A B i hi
    let : HasLiftingProperty i.left p'.left := hp i.left hi
    exact HasLiftingProperty.over i p'
  obtain ⟨h₁, h₂⟩ := (MarkedSSet.rlp_cofibrationsOver_iff p').1 hp'
  exact ⟨(trivialKanFibrations_iff p.hom).2 fun n ↦ h₁ (SSet.boundary n).ι inferInstance, h₂⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original marked left adjoint takes marked slice cofibrations to
maps lifting against the objectwise right class of marked cofibrations. -/
theorem hasLiftingProperty_markedLeftAdjoint_map {X Y : MarkedSSetOver (nerve C)}
    (f : X ⟶ Y) (hf : MarkedSSet.cofibrationsOver (nerve C) f)
    {P Q : C ⥤ MarkedSSet.{u}} (p : P ⟶ Q)
    (hp : ∀ c, MarkedSSet.cofibrations.rlp (p.app c)) :
    HasLiftingProperty (markedLeftAdjointFunctor.map f) p := by
  let p₀ := Functor.whiskerRight p MarkedSSet.forget
  have hf₀ : Mono ((U).map f).left := (MarkedSSet.cofibrations_iff _).1 hf
  let : HasLiftingProperty (leftAdjointFunctor.map ((U).map f)) p₀ :=
    hasLiftingProperty_leftAdjoint_map ((U).map f) hf₀ p₀
      (fun c ↦ (marked_trivialFibration_underlying (p.app c) (hp c)).1)
  constructor
  intro a b sq
  let a₀ := Functor.whiskerRight a MarkedSSet.forget
  let b₀ := Functor.whiskerRight b MarkedSSet.forget
  have sq₀ : CommSq a₀ (leftAdjointFunctor.map ((U).map f)) p₀ b₀ :=
    ⟨congrArg (fun q ↦ Functor.whiskerRight q MarkedSSet.forget) sq.w⟩
  let l : markedLeftAdjointFunctor.obj Y ⟶ P :=
    { app c :=
        { hom := sq₀.lift.app c
          map_mem {e} he := by
            apply (marked_trivialFibration_underlying (p.app c) (hp c)).2
            have heq : sq₀.lift.app c ≫ (p.app c).hom = (b.app c).hom :=
              congrArg (fun q ↦ q.app c) sq₀.fac_right
            erw [Category.assoc, heq]
            exact (b.app c).map_mem he }
      naturality c d g := MarkedSSet.hom_ext (sq₀.lift.naturality g) }
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply NatTrans.ext
    funext c
    exact MarkedSSet.hom_ext (congrArg (fun q ↦ q.app c) sq₀.fac_left)
  · apply NatTrans.ext
    funext c
    exact MarkedSSet.hom_ext (congrArg (fun q ↦ q.app c) sq₀.fac_right)

section Counit

open MarkedSSet LeanFormalizations.Quasicategories Limits MorphismProperty

set_option backward.isDefEq.respectTransparency false

/-- The old name of `MarkedSSet.isPullback_of_marked_iff`, which now lives in
`Chapter3/MarkedLimits` next to its converse `MarkedSSet.mem_marked_iff_of_isPullback`. A square
of marked simplicial sets is a pullback when its underlying square is a pullback and an edge of
the corner is marked exactly when both of its projections are.

The old name was private. This public copy keeps open Book #1192, which reaches the old name
through `import all`, building in either merge order. It can be removed once #1192 lands. -/
theorem isPullback_of_marked_iff {A B D E : MarkedSSet.{u}}
    {i : A ⟶ B} {j : A ⟶ D} {p : B ⟶ E} {q : D ⟶ E}
    (h : IsPullback i.hom j.hom p.hom q.hom)
    (hm : ∀ e : (Δ[1] : SSet.{u}) ⟶ A.obj,
      e ∈ A.marked ↔ e ≫ i.hom ∈ B.marked ∧ e ≫ j.hom ∈ D.marked) :
    IsPullback i j p q :=
  MarkedSSet.isPullback_of_marked_iff h hm

private theorem rlp_op_markedRelativeNerveProjection (F : C ⥤ MarkedSSet.{u})
    (hF : ∀ c, (F.obj c).obj.Quasicategory)
    (hm : ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
      e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    markedAnodyne.rlp (oppositeFunctor.map (markedRelativeNerveProjection F)) := by
  let G := F ⋙ MarkedSSet.forget
  let p := relativeNerveProjection G
  let p' := SSet.opFunctor.map p
  have hc : IsCocartesianFibration p := isCocartesianFibration_relativeNerveProjection hF
  have hc' : IsCartesianFibration p' := (isCartesianFibration_iff_shared p').2
    ((cocartesianFibrations_iff_op_cartesianFibrations p).1
      ((isCocartesianFibration_iff_shared p).1 hc))
  let q := (sharpHomEquiv (markedRelativeNerve F).op (nerve C).op).symm p'
  let e : Arrow.mk (oppositeFunctor.map (markedRelativeNerveProjection F)) ≅ Arrow.mk q :=
    Arrow.isoMk (Iso.refl _) (sharpOppositeIso (nerve C)) (MarkedSSet.hom_ext (by
      change 𝟙 _ ≫ p' = p' ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  apply (markedAnodyne.rlp.arrow_iso_iff e).2
  refine (rlp_markedAnodyne_toSharp_iff _ _).2 ⟨hc', fun a ↦ ?_⟩
  change a ∈ (markedRelativeNerve F).op.marked ↔ IsCartesianEdge p' a
  rw [MarkedSSet.mem_op_marked_iff, mem_markedRelativeNerve_iff, hm]
  change IsEquivalenceInTarget (MarkedSSet.unopEdge a) ↔ IsCartesianEdge p' a
  rw [← isCocartesianEdge_iff_isEquivalenceInTarget hF,
    isCocartesianEdge_iff_shared, isCartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
    opEdgeMap_unopEdge]

private theorem markedRelativeNerve_fiberInclusion_mem_iff (F : C ⥤ MarkedSSet.{u}) (c : C)
    (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj) :
    e ≫ relativeNerveFiberInclusion (F ⋙ MarkedSSet.forget) c ∈ (markedRelativeNerve F).marked ↔
      e ∈ (F.obj c).marked := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [mem_markedRelativeNerve_iff]
  unfold edgeTargetValue
  erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change (constantBaseSimplex (F ⋙ MarkedSSet.forget) c ⦋1⦌ x).value (Fin.last 1) ∈
      (F.obj c).marked ↔ _
  rw [lastValue_constantBaseSimplex]
  rfl

/-- The exact inclusion into the value of the left adjoint at the chosen index. -/
def markedRelativeNerveFiberToLeftAdjointValue (F : C ⥤ MarkedSSet.{u}) (c : C) :
    F.obj c ⟶ markedLeftAdjointValue (markedRelativeNerveFunctor.obj F) c where
  hom := (relativeNerveFiberIso (F ⋙ MarkedSSet.forget) c).inv ≫
    strictFiberToLeftAdjointValue (relativeNerveFunctor.obj (F ⋙ MarkedSSet.forget)) c
  map_mem {e} he := by
    let G := F ⋙ MarkedSSet.forget
    change (e ≫ _) ≫ leftAdjointValueToInput (relativeNerveFunctor.obj G) c ∈
      (markedRelativeNerve F).marked
    rw [Category.assoc, Category.assoc, strictFiberToLeftAdjointValue_toInput]
    have hπ : (relativeNerveFiberIso G c).inv ≫
        pullback.fst (relativeNerveProjection G) (nervePoint c) =
        relativeNerveFiberInclusion G c := (isPullback_relativeNerveFiber G c).isoPullback_hom_fst
    change (e ≫ (relativeNerveFiberIso G c).inv) ≫
      pullback.fst (relativeNerveProjection G) (nervePoint c) ∈ (markedRelativeNerve F).marked
    rw [Category.assoc, hπ]
    exact (markedRelativeNerve_fiberInclusion_mem_iff F c e).2 he

private theorem markedRelativeNerveFiberToLeftAdjointValue_counit
    (F : C ⥤ MarkedSSet.{u}) (c : C) :
    markedRelativeNerveFiberToLeftAdjointValue F c ≫ (markedAdjunction.counit.app F).app c =
      𝟙 (F.obj c) := by
  apply MarkedSSet.hom_ext
  exact relativeNerveFiberIso_inv_strictFiberToLeftAdjointValue_counit (F ⋙ MarkedSSet.forget) c

private theorem markedAnodyne_markedRelativeNerveFiberToLeftAdjointValue
    (F : C ⥤ MarkedSSet.{u}) (hF : ∀ c, (F.obj c).obj.Quasicategory)
    (hm : ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
      e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct) (c : C) :
    markedAnodyne (markedRelativeNerveFiberToLeftAdjointValue F c) := by
  let G := F ⋙ MarkedSSet.forget
  let X := relativeNerveFunctor.obj G
  let V := markedLeftAdjointValue (markedRelativeNerveFunctor.obj F) c
  let Z := markedRelativeNerve F
  let p := markedRelativeNerveProjection F
  let b := sharp.map (nerveMap (Over.forget c))
  let j := sharp.map (terminalIdentity c)
  let a : V ⟶ Z := comapHom Z (leftAdjointValueToInput X c)
  let v : V ⟶ sharp.obj (nerve (Over c)) :=
    (sharpHomEquiv V _).symm (leftAdjointValueToOverNerve X c)
  let i := markedRelativeNerveFiberToLeftAdjointValue F c
  let u : F.obj c ⟶ sharp.obj (Δ[0] : SSet.{u}) := isTerminalSharpPoint.from _
  have hV : IsPullback v a b p :=
    MarkedSSet.isPullback_of_marked_iff (isPullback_leftAdjointValue X c).flip
    (fun _ ↦ ⟨fun h ↦ ⟨trivial, h⟩, And.right⟩)
  have hInput : (i ≫ a).hom = relativeNerveFiberInclusion G c := by
    change ((relativeNerveFiberIso G c).inv ≫ strictFiberToLeftAdjointValue X c) ≫
      leftAdjointValueToInput X c = _
    rw [Category.assoc, strictFiberToLeftAdjointValue_toInput]
    exact (isPullback_relativeNerveFiber G c).isoPullback_hom_fst
  have hPoint : i ≫ v = u ≫ j := by
    apply MarkedSSet.hom_ext
    change ((relativeNerveFiberIso G c).inv ≫ strictFiberToLeftAdjointValue X c) ≫
      leftAdjointValueToOverNerve X c = u.hom ≫ terminalIdentity c
    rw [Category.assoc, strictFiberToLeftAdjointValue_toOverNerve, ← Category.assoc]
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hF' : IsPullback u (i ≫ a) (j ≫ b) p := by
    apply MarkedSSet.isPullback_of_marked_iff
    · change IsPullback u.hom (i ≫ a).hom
        (terminalIdentity c ≫ nerveMap (Over.forget c)) (relativeNerveProjection G)
      rw [hInput, terminalIdentity_forget]
      have hu : u.hom = SSet.stdSimplex.isTerminalObj₀.from (F.obj c).obj :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hu]
      exact (isPullback_relativeNerveFiber G c).flip
    · intro e
      rw [hInput]
      exact ⟨fun h ↦ ⟨trivial, (markedRelativeNerve_fiberInclusion_mem_iff F c e).2 h⟩,
        fun h ↦ (markedRelativeNerve_fiberInclusion_mem_iff F c e).1 h.2⟩
  have hJ : rightAnodyneExtensions (terminalIdentity c) := by
    have ht : IsFinal (nerve (Over c)) (nerveEquiv.symm (Over.mk (𝟙 c))) :=
      (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨Over.mkIdTerminal⟩
    exact ht.rightAnodyneExtensions_point
  let k := (baseChangeTotal p).map (Over.homMk j : Over.mk (j ≫ b) ⟶ Over.mk b)
  have hk : markedAnodyne k :=
    markedAnodyne_baseChangeTotal_sharp_rightAnodyne p
      (rlp_op_markedRelativeNerveProjection F hF hm) hJ b
  have hcomp : i ≫ hV.isoPullback.hom = hF'.isoPullback.hom ≫ k := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, hPoint]
      have h : k ≫ pullback.fst b p = pullback.fst (j ≫ b) p ≫ j := pullback.lift_fst _ _ _
      rw [Category.assoc, h, ← Category.assoc, IsPullback.isoPullback_hom_fst]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd]
      have h : k ≫ pullback.snd b p = pullback.snd (j ≫ b) p := pullback.lift_snd _ _ _
      rw [Category.assoc, h, IsPullback.isoPullback_hom_snd]
  apply (markedAnodyne.cancel_right_of_respectsIso i hV.isoPullback.hom).1
  rw [hcomp]
  exact markedAnodyne.comp_mem _ _ (markedAnodyne.of_isIso _) hk

/-- The literal marked counit is an absolute Cartesian equivalence for diagrams
of quasicategories marked at precisely their equivalences. -/
theorem absoluteCartesianEquivalences_markedCounit_app
    (F : C ⥤ MarkedSSet.{u}) (hF : ∀ c, (F.obj c).obj.Quasicategory)
    (hm : ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
      e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct) (c : C) :
    absoluteCartesianEquivalences ((markedAdjunction.counit.app F).app c) := by
  apply absoluteCartesianEquivalences.of_precomp _ _
    (absoluteCartesianEquivalences_of_markedAnodyne _
      (markedAnodyne_markedRelativeNerveFiberToLeftAdjointValue F hF hm c))
  rw [markedRelativeNerveFiberToLeftAdjointValue_counit]
  change IsCartesianEquivalence (overPointFunctor.map (𝟙 (F.obj c)))
  rw [CategoryTheory.Functor.map_id]
  exact isCartesianEquivalence_of_isIso _

end Counit

end

end HigherToposTheory.RelativeNerve
