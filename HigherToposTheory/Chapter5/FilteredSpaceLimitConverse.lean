module

public import HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
import all HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.SliceCategoricalEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter5.FilteredPosetTestConverse
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import Mathlib.CategoryTheory.ShrinkYoneda
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

/-!
# Detecting filteredness by space colimits

For [HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=413),
the printed two-variable Hom defines the corepresentable diagrams on the
original index. Preserving the limit of those diagrams gives a point in
the total space of the limit diagram. Evaluation at the strict identity
of its image in the index gives a section of the relevant point slice and
hence a right cone on the given diagram.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ## Limits and the point in the total space -/

private theorem nonempty_vertices_of_kanHomotopyIso {X Y : SSet.{u}}
    (e : toKanHomotopyCategory.obj X ≅ toKanHomotopyCategory.obj Y)
    (hx : Nonempty (X _⦋0⦌)) : Nonempty (Y _⦋0⦌) := by
  let F := Localization.lift π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components
    toKanHomotopyCategory.{u}
  let E := Localization.fac π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components
    toKanHomotopyCategory.{u}
  obtain ⟨x⟩ := hx
  have y : π₀ Y := (E.inv.app X ≫ F.map e.hom ≫ E.hom.app Y) (π₀.mk x)
  induction y using π₀.rec with
  | mk y => exact ⟨y⟩

private theorem nonempty_limitApex_of_weaklyContractible_values {K : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) (hq : IsLimitDiagram q)
    (h : ∀ x : K _⦋0⦌, IsWeaklyContractible
      (spaces.vertexEquiv ((simplicialLeftConeDiagram.app K ≫ q).app _ x)).obj) :
    Nonempty ((liftedLimitApex q) _⦋0⦌) := by
  let b := simplicialLeftConeDiagram.app K ≫ q
  let p := pointedSpacesProjection.{u}
  let r := pullback.snd p b
  have hr : leftFibrations r := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback p b) leftFibrations_pointedSpacesProjection
  have ht : trivialKanFibrations r := by
    refine trivialKanFibrations_of_isLeftFibration_of_contractibleFibers r
      ((isLeftFibration_iff_leftFibrations r).2 hr) fun t ↦ ?_
    let x := SSet.yonedaEquiv t
    let y := b.app (op ⦋0⦌) x
    let Y := spaces.vertexEquiv y
    have he : t ≫ b = SSet.const y := by
      change t ≫ b = SSet.const (b.app _ (SSet.yonedaEquiv t))
      rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    let e : pullback r t ≅ pointedSpaceFiber (spaces.ofKan Y) :=
      pullbackLeftPullbackSndIso p b t ≪≫ pullbackSymmetry p (t ≫ b) ≪≫
        eqToIso (congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦ pullback f p) he) ≪≫
        eqToIso (congrArg pointedSpaceFiber (spaces.ofKan_vertexEquiv y).symm)
    have hY := (isWeaklyContractible_ulift_iff Y.obj).2 (h x)
    have hP : IsWeaklyContractible (pointedSpaceFiber (spaces.ofKan Y)) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_of_homotopyInverse (liftedSpaceToPointedFiber_inverse Y))).1 hY
    let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
    let : (pullback r t).KanComplex := kanComplex_pullback_of_leftFibrations r hr t
    apply (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1
    rw [show terminal.from (pullback r t) =
      stdSimplex.isTerminalObj₀.from (pullback r t) ≫ terminal.from _ from terminalIsTerminal.hom_ext _ _]
    have := isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal
      (terminal.from (Δ[0] : SSet.{u + 1}))
    exact trivialKanFibrations.comp_mem _ _
      ((trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _).2
        ((isWeaklyContractible_iff_of_iso e).2 hP))
      (trivialKanFibrations.of_isIso _)
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ ht)
  have hs' : (s ≫ pullback.fst p b) ≫ p = b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  exact nonempty_vertices_of_kanHomotopyIso (canonicalLimitSectionsIso q hq)
    ⟨(PointwiseKanExtension.strictSectionVertexEquiv p b).symm ⟨_, hs'⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_limitDiagram_spaceFamily {K I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (q : K ⟶ functorSimplicialSet I spaces.{u}) :
    ∃ c : simplicialLeftCone K ⟶ functorSimplicialSet I spaces.{u},
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c := by
  let O := SSet.opFunctor.{u + 1}
  let C := spaces.{u}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : MonoidalClosedFunctor O := cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts
    O SSet.opEquivalence.toAdjunction
  let e := (expComparison O I).app C
  let : IsIso e := NatIso.isIso_app_of_isIso _ _
  let : C.op.Quasicategory := quasicategory_op (X := C)
  let : ((ihom I ⋙ O).obj C).Quasicategory := quasicategory_op (X := (ihom I).obj C)
  let : ((O ⋙ ihom (O.obj I)).obj C).Quasicategory := functorSimplicialSet_quasicategory I.op C.op
  let : FunctorToTypes.Small.{u} K.op := fun d ↦ (inferInstance : Small.{u} (K.obj _))
  obtain ⟨r, hr, hlim⟩ := exists_colimitDiagram_functorSimplicialSet (O.map q ≫ e)
    (fun x ↦ exists_colimitDiagram_opSpaces _)
  let c := O.preimage ((simplicialLeftConeOpIso K).hom ≫ r ≫ inv e)
  have hc : O.map c = (simplicialLeftConeOpIso K).hom ≫ r ≫ inv e := O.map_preimage _
  have hce : oppositeLimitConeDiagram c ≫ e = r := by
    change (simplicialLeftConeOpIso K).inv ≫ O.map c ≫ e = r
    rw [hc]
    simp [Category.assoc]
  refine ⟨c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).2 ?_⟩
  · apply O.map_injective
    rw [Functor.map_comp, hc, ← simplicialLeftConeOpIso_inv_diagram]
    simp only [Iso.inv_hom_id_assoc, Category.assoc]
    rw [← Category.assoc (simplicialRightConeDiagram.app K.op), hr]
    simp [Category.assoc]
  · exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e) _).1 (hce ▸ hlim)

private theorem nonempty_total_of_preservation {K I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] {κ : Cardinal.{u}}
    (h : PreservesKappaSmallSpaceLimits (spaceColimitFunctor I) κ)
    (hK : HasCardinalLT K.N κ) (b : K ⟶ functorSimplicialSet I spaces.{u})
    (c : simplicialLeftCone K ⟶ functorSimplicialSet I spaces.{u})
    (hc : simplicialLeftConeDiagram.app K ≫ c = b) (hlim : IsLimitDiagram c)
    (hb : ∀ x : K _⦋0⦌, IsWeaklyContractible
      (spaces.vertexEquiv ((b ≫ spaceColimitFunctor I).app _ x)).obj) :
    Nonempty ((pullback pointedSpacesProjection
      ((SSet.functionSpaceVertexEquiv I spaces.{u}).symm
        (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c)))) _⦋0⦌) := by
  let d := (SSet.functionSpaceVertexEquiv I spaces.{u}).symm
    (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c))
  obtain ⟨hbase, hcolim, hapex⟩ := spaceColimitFunctor_vertex d
  let r := spaceColimitCone I ≫ evalAtVertex (SSet.functionSpaceVertexEquiv _ _ d) spaces.{u}
  let q := c ≫ spaceColimitFunctor I
  have hq : IsLimitDiagram q := h hK c hlim
  have hv : Nonempty ((liftedLimitApex q) _⦋0⦌) :=
    nonempty_limitApex_of_weaklyContractible_values q hq (by simpa [q, ← Category.assoc, hc] using hb)
  have hApex : liftedLimitApex q = liftedColimitApex r := by
    change (SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app K ≫ c ≫ spaceColimitFunctor I))).obj = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    change _ = (SSet.uliftFunctor.{u + 1,u}).obj (spaces.vertexEquiv (colimitConeApex r)).obj
    rw [show SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c) =
        SSet.functionSpaceVertexEquiv I spaces.{u} d from (Equiv.apply_symm_apply _ _).symm]
    rw [hapex]
  have ht := nonempty_vertices_of_kanHomotopyIso (pointedColimitApexTotalIso r hcolim)
    (hApex ▸ hv)
  change simplicialRightConeDiagram.app I ≫ r = d at hbase
  exact (congrArg (fun f : I ⟶ spaces.{u} ↦
    Nonempty ((pullback pointedSpacesProjection f) _⦋0⦌)) hbase) ▸ ht

/-! ## The coherent corepresentable family in the space-value universe -/

private abbrev U := SSet.uliftFunctor.{u + 1, u}

private def shrinkLiftIso (X : SSet.{u + 1}) [FunctorToTypes.Small.{u} X] :
    X ≅ U.obj (FunctorToTypes.shrink.{u} X) :=
  NatIso.ofComponents (fun d ↦ ((equivShrink.{u} (X.obj d)).trans Equiv.ulift.symm).toIso) (by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro x
    change ULift.up (equivShrink.{u} _ (X.map f x)) =
      ULift.up (equivShrink.{u} _ (X.map f ((equivShrink.{u} _).symm (equivShrink.{u} _ x))))
    rw [Equiv.symm_apply_apply])

private def liftOpIso (A : SSet.{u}) : (U.obj A).op ≅ U.obj A.op :=
  NatIso.ofComponents (fun _ ↦
    (SSet.opObjEquiv.trans (Equiv.ulift.trans (SSet.opObjEquiv.symm.trans Equiv.ulift.symm))).toIso)
    (by intros; rfl)

private def liftTensor (A B : SSet.{u}) : U.obj A ⊗ U.obj B ⟶ U.obj (A ⊗ B) where
  app _ := ↾fun s ↦ ULift.up (s.1.down, s.2.down)
  naturality _ _ _ := rfl

local instance smallOppositeInstance (I : SSet.{u + 1}) [h : FunctorToTypes.Small.{u} I] :
    FunctorToTypes.Small.{u} I.op := fun _ ↦ h _

private abbrev SmallOpposite (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] : SSet.{u} :=
  FunctorToTypes.shrink.{u} I.op

private def originalOppositeIso (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    I ≅ U.obj (SmallOpposite I).op :=
  (opFunctorCompOpFunctorIso.app I).symm ≪≫
    opFunctor.mapIso (shrinkLiftIso I.op) ≪≫ liftOpIso (SmallOpposite I)

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev EnrichedOp := NativeCoherentOpposite.O

private def covariantHomLabel {B : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (a : B) :
    EnrichedFunctor SSet.{u} B KanCat.{u} :=
  (NativeCoherentOpposite.toOpOpHom B).comp _ (reverseKanLabel
    (presheafLabel (op a : EnrichedOp B) (fun (b : EnrichedOp B) ↦ hB a b.unop)))

set_option backward.isDefEq.respectTransparency false in
private theorem hom_fixed_source {D B : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (a : B) (F : D ⟶ B) :
    (SimplicialCategoryProduct.pair (constantLabel D (EnrichedOp B) (op a)) F).comp SSet.{u} (coherentTwoVariableHom B hB) =
      F.comp SSet.{u} (covariantHomLabel hB a) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  change _ ≫ MonoidalClosed.curry (homAction (op a, F.obj x) (op a, F.obj y)) =
    _ ≫ 𝟙 _ ≫ MonoidalClosed.curry ((β_ _ _).hom ≫ (𝟙 _) ▷ _ ≫ eComp SSet.{u}
      (op (F.obj y) : EnrichedOp B) (op (F.obj x)) (op a))
  rw [Category.id_comp, eComp_op_eq, id_whiskerRight, Category.id_comp]
  change _ = F.map x y ≫ MonoidalClosed.curry
    ((β_ (a ⟶[SSet.{u}] F.obj x) (F.obj x ⟶[SSet.{u}] F.obj y)).hom ≫
      (β_ (F.obj x ⟶[SSet.{u}] F.obj y) (a ⟶[SSet.{u}] F.obj x)).hom ≫
        eComp SSet.{u} a (F.obj x) (F.obj y))
  rw [SymmetricCategory.symmetry_assoc]
  apply uncurry_injective
  simp only [uncurry_natural_left, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, f⟩
  change cmp (x := a) (y := a) (z := F.obj y) (idAt a d)
      (cmp (x := a) (y := F.obj x) (z := F.obj y) h ((F.map x y).app d f)) =
    cmp (x := a) (y := F.obj x) (z := F.obj y) h ((F.map x y).app d f)
  exact id_cmp _

set_option backward.isDefEq.respectTransparency false in
private theorem topUnit_op_const (A : SSet.{u}) (a : A.op _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) (s : (Δ[0] : SSet.{u}).obj d) :
    (SSet.opFunctor.map (topUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom).app d
        ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A.op).app d s) =
      constantLabel (cosimplicialThickening.obj d.unop) (EnrichedOp (realizationSingularCategory A))
        (op (vertex coherentRealization coherentRealizationObjectsIso (SSet.opObjEquiv a))) := by
  let f := SSet.opFunctor.map (topUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom
  have hf : (coherentNerveVertexEquiv (EnrichedOp (realizationSingularCategory A))) (f.app (op ⦋0⦌) a) =
      op (vertex coherentRealization coherentRealizationObjectsIso (SSet.opObjEquiv a)) := by
    let B := realizationSingularCategory A
    have aux := topUnit_const A (SSet.opObjEquiv a) (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hsource : (SSet.const (SSet.opObjEquiv a) : (Δ[0] : SSet.{u}) ⟶ A).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = SSet.opObjEquiv a := by
      change SSet.yonedaEquiv (SSet.const (SSet.opObjEquiv a)) = _
      exact SSet.yonedaEquiv_const _
    rw [hsource] at aux
    rw [coherentNerveVertexEquiv_eval]
    change (op ((topUnit A).app (op ⦋0⦌) (SSet.opObjEquiv a) |>.obj
        ((NativeCoherentOpposite.revForward ⦋0⦌).obj ⟨⟨0⟩⟩).unop) : EnrichedOp B) = _
    rw [aux]
    rfl
  change ((SSet.const a ≫ f).app d) s = _
  rw [SSet.const_comp]
  change (SimplicialThickening.functor (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap).comp _
    (f.app (op ⦋0⦌) a) = _
  rw [← enrichedFunctor_pointThickening_eq_constant
    (C := ForgetEnrichment SSet.{u} (EnrichedOp (realizationSingularCategory A))) (f.app (op ⦋0⦌) a)]
  rw [coherentNerveVertexEquiv_eval] at hf
  rw [← hf]
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp [constantLabel, EnrichedOver.constant]

private def fixedSourcePrintedYoneda {A : SSet.{u}} (a : A.op _⦋0⦌) :
    U.obj A ⟶ spaces.{u} :=
  U.map (lift (SSet.const a) (𝟙 A)) ≫ printedYonedaMap A

set_option backward.isDefEq.respectTransparency false in
private theorem fixedSourcePrintedYoneda_eq {A : SSet.{u}} (a : A.op _⦋0⦌) :
    fixedSourcePrintedYoneda a = U.map (topUnit A) ≫ liftedSimplicialNerveMap
      (covariantHomLabel (rsKan A) (vertex coherentRealization coherentRealizationObjectsIso (SSet.opObjEquiv a))) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  change (printedYonedaMap A).app d (ULift.up
    ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A.op).app d
      ((SSet.const (X := A) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).app d s), s)) = _
  rw [printedYonedaMap_simplex, topUnit_op_const]
  exact hom_fixed_source (rsKan A) _ ((topUnit A).app d s)

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_covariantHomNerve {B : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (a : B) :
    SSet.opFunctor.map (liftedSimplicialNerveMap (covariantHomLabel hB a)) ≫
        (simplicialNerveOppositeIso KanCat.{u}).hom =
      U.map (reversedNerveIso B).hom ≫
        liftedSimplicialNerveMap (presheafLabel (op a : EnrichedOp B) (fun (b : EnrichedOp B) ↦ hB a b.unop)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let F := (SSet.opObjEquiv s).down
  let v := NativeCoherentOpposite.revForward.{u} d.unop
  let G := covariantHomLabel hB a
  let H := presheafLabel (op a : EnrichedOp B) (fun (b : EnrichedOp B) ↦ hB a b.unop)
  change v.comp _ (enrichedOppositeFunctor (F.comp _ G)) =
    (v.comp _ (enrichedOppositeFunctor F)).comp _ H
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  change v.map x y ≫ _ ≫ (𝟙 _ ≫ _) = (v.map x y ≫ _) ≫ _
  simp only [Category.assoc, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isWeaklyContractible_colimitApex_of_fixedSourcePrintedYoneda
    {I : SSet.{u + 1}} {A : SSet.{u}} (k : I ≅ U.obj A) (a : A.op _⦋0⦌)
    (q : simplicialRightCone I ⟶ spaces.{u}) (hq : IsColimitDiagram q)
    (hbase : simplicialRightConeDiagram.app I ≫ q = k.hom ≫ fixedSourcePrintedYoneda a) :
    IsWeaklyContractible (spaces.vertexEquiv (colimitConeApex q)).obj := by
  let B := realizationSingularCategory A
  let D := EnrichedOp B
  let v : D := op (vertex coherentRealization coherentRealizationObjectsIso (SSet.opObjEquiv a))
  let hD (x y : D) : (x ⟶[SSet.{u}] y).KanComplex := rsKan A y.unop x.unop
  let M := simplicialNerveFunctor.obj (coherentYonedaLift D)
  let O := SSet.opFunctor.{u + 1}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let t : I.op ⟶ M := O.map k.hom ≫ O.map (U.map (topUnit A)) ≫ U.map (reversedNerveIso B).hom ≫
    (coherentYonedaLiftNerveIso D).hom
  let i : I ⟶ M.op := O.preimage (t ≫ (opFunctorCompOpFunctorIso.app M).inv)
  have hi : O.map i ≫ (opFunctorCompOpFunctorIso.app M).hom = t := by
    dsimp only [i]
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hte : categoricalEquivalences t := by
    have hUnit : categoricalEquivalences (topUnit A) :=
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences
    refine categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) ?_
    refine categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_op_iff _).2 (categoricalEquivalences_uliftFunctor_map hUnit)) ?_
    exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (MorphismProperty.of_isIso _ _)
  have hie : SimplicialMap.IsCategoricalEquivalence i := by
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply (categoricalEquivalences_op_iff i).1
    rw [← categoricalEquivalences.cancel_right_of_respectsIso _ (opFunctorCompOpFunctorIso.app M).hom]
    change categoricalEquivalences (O.map i ≫ (opFunctorCompOpFunctorIso.app M).hom)
    rwa [hi]
  have hh : k.hom ≫ fixedSourcePrintedYoneda a =
      coherentCovariantYonedaDiagram i v (fun x ↦ hD x v) := by
    apply O.map_injective
    apply (cancel_mono (simplicialNerveOppositeIso KanCat.{u}).hom).1
    rw [coherentCovariantYonedaDiagram_op]
    change O.map (k.hom ≫ fixedSourcePrintedYoneda a) ≫ _ = (O.map i ≫ _) ≫ _
    rw [hi, fixedSourcePrintedYoneda_eq, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [opposite_covariantHomNerve]
    dsimp only [t]
    simp only [Category.assoc]
    rw [liftedRepresentableNerve]
  exact isWeaklyContractible_colimitApex_of_equivalent_coherentCovariantYoneda hD i hie v q hq
    (by rw [hbase, hh]; exact AreHomotopic.refl _)

private def corepresentableFamily {K I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (f : K ⟶ I) : K.op ⟶ functorSimplicialSet I spaces.{u} :=
  let A := SmallOpposite I
  curry (lift (snd I K.op ≫ opFunctor.map f ≫ (shrinkLiftIso I.op).hom ≫
    U.map (opFunctorCompOpFunctorIso.app A).inv) (fst I K.op ≫ (originalOppositeIso I).hom) ≫
      liftTensor A.op.op A.op ≫ printedYonedaMap A.op)

/-- The family of corepresentable diagrams is indexed by the original opposite
quasicategory. The degreewise shrinking is used to form its space values. -/
def coherentCorepresentableFamily (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    I.op ⟶ functorSimplicialSet I spaces.{u} :=
  corepresentableFamily (𝟙 I)

/-- A coherent limit cone of the corepresentables selected by the actual
opposite of an indexing diagram. -/
def coherentCorepresentableLimitCone {K I : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    [FunctorToTypes.Small.{u} I] (f : K ⟶ I) :
    simplicialLeftCone K.op ⟶ functorSimplicialSet I spaces.{u} :=
  (exists_limitDiagram_spaceFamily (opFunctor.map f ≫ coherentCorepresentableFamily I)).choose

/-- The chosen cone extends the original restriction of the corepresentable family. -/
theorem coherentCorepresentableLimitCone_base {K I : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    [FunctorToTypes.Small.{u} I] (f : K ⟶ I) :
    simplicialLeftConeDiagram.app K.op ≫ coherentCorepresentableLimitCone f =
      opFunctor.map f ≫ coherentCorepresentableFamily I :=
  (exists_limitDiagram_spaceFamily (opFunctor.map f ≫ coherentCorepresentableFamily I)).choose_spec.1

/-- The chosen cone is a limit in the actual space-valued functor quasicategory. -/
theorem isLimitDiagram_coherentCorepresentableLimitCone {K I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} I] (f : K ⟶ I) :
    IsLimitDiagram (coherentCorepresentableLimitCone f) :=
  (exists_limitDiagram_spaceFamily (opFunctor.map f ≫ coherentCorepresentableFamily I)).choose_spec.2

set_option backward.isDefEq.respectTransparency false in
private theorem corepresentableFamily_eq {K I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (f : K ⟶ I) : corepresentableFamily f = opFunctor.map f ≫ coherentCorepresentableFamily I := by
  apply uncurry_injective
  simp only [coherentCorepresentableFamily, corepresentableFamily, uncurry_natural_left,
    uncurry_curry]
  simp only [← Category.assoc]
  congr 2

set_option backward.isDefEq.respectTransparency false in
private theorem corepresentableFamily_atIndex {K I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (f : K ⟶ I) (x : I _⦋0⦌) :
    corepresentableFamily f ≫ evalAtVertex x spaces.{u} =
      (opFunctor.map f ≫ (shrinkLiftIso I.op).hom) ≫ printedCovariantYonedaRestriction
        (SSet.opObjEquiv (((originalOppositeIso I).hom.app (op ⦋0⦌) x).down)) := by
  let A := SmallOpposite I
  let x' : A.op _⦋0⦌ := ((originalOppositeIso I).hom.app (op ⦋0⦌) x).down
  rw [comp_evalAtVertex, corepresentableFamily, uncurry_curry]
  have hx : (SSet.const x : K.op ⟶ I) ≫ (originalOppositeIso I).hom = SSet.const (ULift.up x') :=
    SSet.const_comp _ _
  rw [← Category.assoc (lift (SSet.const x) (𝟙 K.op)), comp_lift]
  simp only [lift_fst_assoc, lift_snd_assoc, Category.id_comp, hx]
  rw [printedCovariantYonedaRestriction]
  simp only [← Category.assoc]
  apply congrArg (· ≫ printedYonedaMap A.op)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change ULift.up (_, _) = ULift.up (_, _)
  congr 2

set_option backward.isDefEq.respectTransparency false in
private theorem corepresentableFamily_atShape {K I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (f : K ⟶ I) (x : K.op _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv I spaces.{u}).symm ((corepresentableFamily f).app _ x) =
      (originalOppositeIso I).hom ≫ fixedSourcePrintedYoneda (A := (SmallOpposite I).op)
        (((opFunctor.map f ≫ (shrinkLiftIso I.op).hom ≫
          U.map (opFunctorCompOpFunctorIso.app (SmallOpposite I)).inv).app (op ⦋0⦌) x).down) := by
  let g := opFunctor.map f ≫ (shrinkLiftIso I.op).hom ≫
    U.map (opFunctorCompOpFunctorIso.app (SmallOpposite I)).inv
  let y := (g.app (op ⦋0⦌) x).down
  have hy : (SSet.const x : I ⟶ K.op) ≫ g = SSet.const (ULift.up y) := SSet.const_comp _ _
  refine (transposeFamily_apply (I := I) (T := K.op) (C := spaces.{u})
    (corepresentableFamily f) x).symm.trans ?_
  rw [comp_evalAtVertex, transposeFamily, uncurry_curry,
    corepresentableFamily, uncurry_curry]
  simp only [← Category.assoc]
  rw [Category.assoc (lift (SSet.const x) (𝟙 I)), comp_lift]
  simp only [Category.assoc, braiding_hom_fst_assoc, braiding_hom_snd_assoc]
  rw [← Category.assoc (lift (SSet.const x) (𝟙 I)), comp_lift]
  simp only [lift_fst_assoc, lift_snd_assoc, Category.id_comp]
  change lift ((SSet.const x : I ⟶ K.op) ≫ g) (originalOppositeIso I).hom ≫ _ = _
  rw [hy, fixedSourcePrintedYoneda]
  simp only [← Category.assoc]
  apply congrArg (· ≫ printedYonedaMap (SmallOpposite I).op)
  rfl

/-! ## Strict point slices and the original cone -/

set_option backward.isDefEq.respectTransparency false in
private theorem leftCone_of_pointUndercategoryLift {K C : SSet.{u}} {g : K ⟶ C}
    (t : (Δ[0] : SSet.{u}) ⟶ C) (l : K ⟶ simplicialUndercategory t)
    (hl : l ≫ simplicialUndercategoryProjection t = g) :
    ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = g := by
  let E := simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})
  let l' := l ≫ (simplicialUndercategoryIsoShared t).hom
  let cj := (E.homEquiv K (Under.mk t)).symm l'
  have h := simplicialJoinUnderLeft_homEquiv_projection cj
  rw [Equiv.apply_symm_apply] at h
  exact ⟨cj.right, h.symm.trans (by
    change (l ≫ (simplicialUndercategoryIsoShared t).hom) ≫ joinExtensionsProjection t = g
    rwa [Category.assoc, simplicialUndercategoryIsoShared_projection])⟩

set_option backward.isDefEq.respectTransparency false in
private theorem corepresentableColumn_hasLeftCone {K I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] [I.Quasicategory]
    (f : K ⟶ I) (x : I _⦋0⦌)
    (s : K.op ⟶ simplicialUndercategory onePointSpaceVertex.{u})
    (hs : s ≫ pointedSpacesProjection =
        corepresentableFamily f ≫ evalAtVertex x spaces.{u}) :
    Nonempty ((simplicialOvercategory (opFunctor.map f)) _⦋0⦌) := by
  let A := SmallOpposite I
  let y : A _⦋0⦌ := SSet.opObjEquiv (((originalOppositeIso I).hom.app (op ⦋0⦌) x).down)
  let g := opFunctor.map f ≫ (shrinkLiftIso I.op).hom
  let B := realizationSingularCategory A.op
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  let i := realizationSingularCovariantPresentation A
  let a := i.app (op ⦋0⦌) (ULift.up y)
  let t : (Δ[0] : SSet.{u+1}) ⟶ D := SSet.const a
  let p := simplicialUndercategoryProjection t
  let hKan (a b : coherentYonedaLift B) : (a ⟶[SSet.{u+1}] b).KanComplex :=
    (kanComplex_ulift_iff (a.down ⟶[SSet.{u}] b.down)).2 (rsKan A.op a.down b.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u+1} (coherentYonedaLift B)) _ _ hKan
  let : D.Quasicategory := quasicategory_op
  let : I.op.Quasicategory := quasicategory_op
  let e : Over.mk (pullback.snd p i) ≅
      Over.mk (pullback.snd pointedSpacesProjection (printedCovariantYonedaRestriction y)) :=
    (printedCovariantYonedaRestriction_eq y).symm ▸ realizationSingularCovariantYonedaPullbackIso y
  have hs' : s ≫ pointedSpacesProjection = g ≫ printedCovariantYonedaRestriction y :=
    hs.trans (corepresentableFamily_atIndex f x)
  let l := pullback.lift s g hs' ≫ e.inv.left ≫ pullback.fst p i
  have hl : l ≫ p = g ≫ i := by
    change (pullback.lift s g hs' ≫ e.inv.left ≫ pullback.fst p i) ≫ p = _
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.inv.left,
      show e.inv.left ≫ pullback.snd p i = _ from e.inv.w]
    change pullback.lift s g hs' ≫ pullback.snd _ _ ≫ i = g ≫ i
    rw [pullback.lift_snd_assoc]
  obtain ⟨c, hc⟩ := leftCone_of_pointUndercategoryLift t l hl
  let j : I.op ⟶ D := (shrinkLiftIso I.op).hom ≫ i
  have hj : SimplicialMap.IsCategoricalEquivalence j :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (shrinkLiftIso I.op).hom).comp
      (realizationSingularCovariantPresentation_isCategoricalEquivalence A)
  exact ((hj.simplicialOvercategoryPostcomp (opFunctor.map f)).nonempty_vertices_iff).2
    ⟨(simplicialOvercategoryVertexEquiv _).symm ⟨c, hc.trans (Category.assoc _ _ _)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem originalRightCone_of_oppositeLeftCone {K I : SSet.{u}} (f : K ⟶ I)
    (c : simplicialLeftCone K.op ⟶ I.op)
    (hc : simplicialLeftConeDiagram.app K.op ≫ c = opFunctor.map f) :
    ∃ d : simplicialRightCone K ⟶ I, simplicialRightConeDiagram.app K ≫ d = f := by
  let e := opFunctorCompOpFunctorIso
  let r := simplicialRightConeFunctor.map (e.app K).inv
  refine ⟨r ≫ oppositeLimitConeDiagram c ≫ (e.app I).hom, ?_⟩
  rw [← Category.assoc, ← Category.assoc]
  change ((simplicialRightConeDiagram.app K ≫ r) ≫ oppositeLimitConeDiagram c) ≫ (e.app I).hom = f
  have hn : simplicialRightConeDiagram.app K ≫ r =
      (e.app K).inv ≫ simplicialRightConeDiagram.app K.op.op :=
    (simplicialRightConeDiagram.naturality (e.app K).inv).symm
  rw [hn]
  simp only [oppositeLimitConeDiagram, Category.assoc, simplicialLeftConeOpIso_inv_diagram_assoc,
    ← Functor.map_comp, hc]
  change (e.app K).inv ≫ (opFunctor ⋙ opFunctor).map f ≫ (e.app I).hom = f
  have he : (opFunctor ⋙ opFunctor).map f ≫ (e.app I).hom = (e.app K).hom ≫ f :=
    e.hom.naturality f
  rw [he, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem limitApexEvaluation {K I : SSet.{u + 1}}
    (c : simplicialLeftCone K ⟶ functorSimplicialSet I spaces.{u})
    (x : I _⦋0⦌) :
    (SSet.const x : Δ[0] ⟶ I) ≫ ((SSet.functionSpaceVertexEquiv I spaces.{u}).symm
      (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c))) =
      simplicialLeftConePoint.app K ≫ c ≫ evalAtVertex x spaces.{u} := by
  let t := simplicialLeftConePoint.app K
  let a := SSet.yonedaEquiv t
  change SSet.const x ≫ (SSet.functionSpaceVertexEquiv I spaces.{u}).symm
    (SSet.yonedaEquiv (t ≫ c)) = t ≫ c ≫ _
  rw [SSet.yonedaEquiv_comp, ← transposeFamily_apply, comp_evalAtVertex, transposeFamily,
    uncurry_curry, comp_evalAtVertex]
  have h : (SSet.const x : Δ[0] ⟶ I) ≫
      lift (SSet.const a) (𝟙 I) ≫ (β_ _ _).hom =
      t ≫ lift (SSet.const x) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, braiding_hom_snd, lift_snd]
      rw [lift_fst, SSet.comp_const, Category.comp_id, ← SSet.yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply]
  calc
    _ = ((SSet.const x : Δ[0] ⟶ I) ≫ lift (SSet.const a) (𝟙 I) ≫ (β_ _ _).hom) ≫
        uncurry c := by rw [Category.assoc, Category.assoc]
    _ = _ := by rw [h, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_section_of_limitTotalVertex {K I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] [I.Quasicategory]
    (c : simplicialLeftCone K ⟶ functorSimplicialSet I spaces.{u}) (hc : IsLimitDiagram c)
    (v : (pullback pointedSpacesProjection
      ((SSet.functionSpaceVertexEquiv I spaces.{u}).symm
        (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c)))) _⦋0⦌) :
    ∃ (x : I _⦋0⦌) (s : K ⟶ simplicialUndercategory onePointSpaceVertex.{u}),
      s ≫ pointedSpacesProjection = simplicialLeftConeDiagram.app K ≫ c ≫ evalAtVertex x spaces.{u} := by
  let d := (SSet.functionSpaceVertexEquiv I spaces.{u}).symm
    (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c))
  let E := pullback pointedSpacesProjection d
  let v' : (Δ[0] : SSet.{u + 1}) ⟶ E := SSet.yonedaEquiv.symm v
  let x := SSet.yonedaEquiv (v' ≫ pullback.snd pointedSpacesProjection d)
  let q := c ≫ evalAtVertex x spaces.{u}
  let y := SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)
  let Y := spaces.vertexEquiv y
  have hq := isLimitDiagram_evalAtVertex_spaceFamily hc x
  have hx : v' ≫ pullback.snd pointedSpacesProjection d = SSet.const x :=
    (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero x)
  have hy : (SSet.const x : Δ[0] ⟶ I) ≫ d = SSet.const y := by
    rw [limitApexEvaluation, ← SSet.yonedaEquiv_symm_zero]
    exact (Equiv.symm_apply_apply _ _).symm
  let p := pointedSpacesProjection.{u}
  let r := pullback.snd p d
  let point : (Δ[0] : SSet.{u + 1}) ⟶ I := SSet.const x
  let w₀ : (Δ[0] : SSet.{u + 1}) ⟶ pullback r point :=
    pullback.lift v' (𝟙 _) (hx.trans (Category.id_comp _).symm)
  have hr : leftFibrations r := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback p d) leftFibrations_pointedSpacesProjection
  let ev := pointUndercategorySectionEvaluation r x
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms
    (rlp_monomorphisms_pointUndercategorySectionEvaluation r hr x)
  have hIdentity : (w₀ ≫ s) ≫ ev = w₀ := by
    rw [Category.assoc, hs, Category.comp_id]
  let e : pullback r point ≅ pointedSpaceFiber (spaces.ofKan Y) :=
    pullbackLeftPullbackSndIso p d point ≪≫ pullbackSymmetry p (point ≫ d) ≪≫
      eqToIso (congrArg (fun a : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦ pullback a p) hy) ≪≫
      eqToIso (congrArg pointedSpaceFiber (spaces.ofKan_vertexEquiv y).symm)
  -- Recover the original vertex by evaluating the lift at the strict identity of x.
  let w : (Δ[0] : SSet.{u + 1}) ⟶ pointedSpaceFiber (spaces.ofKan Y) :=
    ((w₀ ≫ s) ≫ ev) ≫ e.hom
  have hw : w = w₀ ≫ e.hom := congrArg (· ≫ e.hom) hIdentity
  obtain ⟨g, _, _⟩ := liftedSpaceToPointedFiber_inverse Y
  have hz : Nonempty ((liftedLimitApex q) _⦋0⦌) :=
    ⟨SSet.yonedaEquiv (w ≫ g)⟩
  obtain ⟨z⟩ := nonempty_vertices_of_kanHomotopyIso (canonicalLimitSectionsIso q hq).symm hz
  let S := (PointwiseKanExtension.strictSectionVertexEquiv pointedSpacesProjection
    (simplicialLeftConeDiagram.app K ≫ q)) z
  exact ⟨x, S.val, S.property⟩

set_option backward.isDefEq.respectTransparency false in
/-- The colimit-side preservation hypothesis gives right cones on every
κ-small simplicial diagram in the original index. -/
theorem isKappaFiltered_of_preservesKappaSmallSpaceLimits_spaceColimitFunctor {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] [I.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (h : PreservesKappaSmallSpaceLimits (spaceColimitFunctor I) κ) : IsKappaFiltered I κ := by
  refine ⟨inferInstance, hκ, ?_⟩
  intro K hK f
  let b := opFunctor.map f ≫ coherentCorepresentableFamily I
  have hbFamily : b = corepresentableFamily f := (corepresentableFamily_eq f).symm
  have hKop := (hasCardinalLT_nondegenerate_op_iff K κ).2 hK
  let : FunctorToTypes.Small.{u} K := small_simplicialSet_of_hasCardinalLT hK
  have hb (x : K.op _⦋0⦌) :
      IsWeaklyContractible (spaces.vertexEquiv ((b ≫ spaceColimitFunctor I).app _ x)).obj := by
    let d := (SSet.functionSpaceVertexEquiv I spaces.{u}).symm (b.app (op ⦋0⦌) x)
    let r := spaceColimitCone I ≫ evalAtVertex (b.app (op ⦋0⦌) x) spaces.{u}
    obtain ⟨hbase, hcolim, hapex⟩ := spaceColimitFunctor_vertex d
    have hd : SSet.functionSpaceVertexEquiv I spaces.{u} d = b.app (op ⦋0⦌) x :=
      Equiv.apply_symm_apply _ _
    rw [hd] at hbase hcolim hapex
    change IsWeaklyContractible (spaces.vertexEquiv ((spaceColimitFunctor I).app _ (b.app _ x))).obj
    rw [hapex]
    let A := SmallOpposite I
    let k := originalOppositeIso I
    have hr : simplicialRightConeDiagram.app I ≫ r =
        k.hom ≫ fixedSourcePrintedYoneda
          (((opFunctor.map f ≫ (shrinkLiftIso I.op).hom ≫
            U.map (opFunctorCompOpFunctorIso.app A).inv).app (op ⦋0⦌) x).down) :=
      hbase.trans (by
        change (SSet.functionSpaceVertexEquiv I spaces.{u}).symm (b.app (op ⦋0⦌) x) = _
        exact (congrArg (fun F : K.op ⟶ functorSimplicialSet I spaces.{u} ↦
          (SSet.functionSpaceVertexEquiv I spaces.{u}).symm (F.app (op ⦋0⦌) x)) hbFamily).trans
            (corepresentableFamily_atShape f x))
    exact isWeaklyContractible_colimitApex_of_fixedSourcePrintedYoneda k _ r hcolim hr
  let c := coherentCorepresentableLimitCone f
  have hc := coherentCorepresentableLimitCone_base f
  have hlim := isLimitDiagram_coherentCorepresentableLimitCone f
  obtain ⟨v⟩ := nonempty_total_of_preservation h hKop b c hc hlim hb
  obtain ⟨x, s, hs⟩ := exists_section_of_limitTotalVertex c hlim v
  have hs' : s ≫ pointedSpacesProjection = b ≫ evalAtVertex x spaces.{u} := by
    rwa [← Category.assoc, hc] at hs
  obtain ⟨z⟩ := corepresentableColumn_hasLeftCone f x s (by rwa [← hbFamily])
  let c' := (simplicialOvercategoryVertexEquiv (opFunctor.map f)) z
  exact originalRightCone_of_oppositeLeftCone f c'.val c'.property

/-- HTT Proposition 5.3.3.3 for a quasicategory small in the universe of
the values of its space-valued diagrams. -/
theorem isKappaFiltered_iff_preservesKappaSmallSpaceLimits_spaceColimitFunctor {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] [I.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaFiltered I κ ↔ PreservesKappaSmallSpaceLimits (spaceColimitFunctor I) κ :=
  ⟨IsKappaFiltered.preservesKappaSmallSpaceLimits_spaceColimitFunctor,
    isKappaFiltered_of_preservesKappaSmallSpaceLimits_spaceColimitFunctor hκ⟩

end

end HigherToposTheory
