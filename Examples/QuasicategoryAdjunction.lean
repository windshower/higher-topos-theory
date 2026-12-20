module

import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import LeanFormalizations.Quasicategories.CoherentCylinder
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.HomotopicMorphisms

import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd tensorProductIsBinaryProduct)
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.QuasicategoryAdjunctionExamples

noncomputable section

private abbrev Point := (Δ[0] : SSet.{2})
private abbrev Interval := (Δ[1] : SSet.{2})
private abbrev endpoint (i : Fin 2) : Point ⟶ Interval := SSet.const (stdSimplex.obj₀Equiv.symm i)

private def endpointIso (i : Fin 2) : Point ≅ correspondenceFiber (𝟙 Interval) i where
  hom := pullback.lift (endpoint i) (𝟙 Point) (by rw [Category.comp_id, Category.id_comp])
  inv := pullback.snd _ _
  hom_inv_id := pullback.lift_snd _ _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      simpa only [Category.comp_id] using
        (pullback.condition (f := 𝟙 Interval) (g := endpoint i)).symm
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

private def correspondence : IntervalCorrespondence Point Point where
  total := Interval
  projection := 𝟙 Interval
  source := (endpointIso 0).hom
  target := (endpointIso 1).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

private def cylinder : correspondence.Cylinder correspondence.sourceInclusion correspondence.targetInclusion where
  hom := snd Point Interval
  over := Category.comp_id _
  atSource := by
    change IntervalCorrespondence.intervalFace Point 0 ≫ snd Point Interval =
      (endpointIso 0).hom ≫ pullback.fst (𝟙 Interval) (endpoint 0)
    rw [IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd]
    exact (pullback.lift_fst _ _ _).symm
  atTarget := by
    change IntervalCorrespondence.intervalFace Point 1 ≫ snd Point Interval =
      (endpointIso 1).hom ≫ pullback.fst (𝟙 Interval) (endpoint 1)
    rw [IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd]
    exact (pullback.lift_fst _ _ _).symm

/-- The identity functor on the point is adjoint to itself through the
identity of the walking arrow and its actual endpoint fibers. -/
example : IsQuasicategoryLeftAdjoint (𝟙 Point) (𝟙 Point) := by
  unfold IsQuasicategoryLeftAdjoint
  let hPoint : Point.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 Point) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  have hLeft : correspondence.IsAssociatedLeft (𝟙 Point) :=
    ⟨by simpa only [Category.id_comp] using cylinder, fun _ ↦
      isCartesianEdge_of_isIso (SSet.opFunctor.map (𝟙 Interval)) _⟩
  let : IsIso correspondence.source := by
    change IsIso (endpointIso 0).hom
    infer_instance
  let : InnerFibration correspondence.projection := (isCartesianFibration_of_isIso (𝟙 Interval)).innerFibration
  refine ⟨{ toIntervalCorrespondence := correspondence
            sourceQuasicategory := hPoint
            targetQuasicategory := hPoint
            cartesian := isCartesianFibration_of_isIso (𝟙 Interval)
            cocartesian := correspondence.isCocartesianFibration_of_associatedLeft hLeft }, hLeft, ?_⟩
  exact ⟨by simpa only [Category.id_comp] using cylinder, fun _ ↦ isCartesianEdge_of_isIso (𝟙 Interval) _⟩

private abbrev projection : Interval ⊗ Interval ⟶ Interval := snd _ _

private abbrev productCorrespondence : IntervalCorrespondence Interval Interval where
  total := Interval ⊗ Interval
  projection := projection
  source := (productFiberIso Interval 0).hom
  target := (productFiberIso Interval 1).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

private def productCylinder :
    productCorrespondence.Cylinder productCorrespondence.sourceInclusion
      productCorrespondence.targetInclusion where
  hom := 𝟙 _
  over := Category.id_comp _
  atSource := by
    change IntervalCorrespondence.intervalFace Interval 0 ≫ 𝟙 _ =
      (productFiberIso Interval 0).hom ≫ pullback.fst _ _
    rw [Category.comp_id, productFiberIso, pullback.lift_fst]
  atTarget := by
    change IntervalCorrespondence.intervalFace Interval 1 ≫ 𝟙 _ =
      (productFiberIso Interval 1).hom ≫ pullback.fst _ _
    rw [Category.comp_id, productFiberIso, pullback.lift_fst]

private theorem productPullback :
    IsPullback (fst Interval Interval) projection
      (terminal.from Interval) (terminal.from Interval) :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _) terminalIsTerminal

/-- The walking arrow has its identity adjunction through a product with
nonterminal endpoint fibers. Each component uses the same forward interval
edge with its chosen vertex in the other factor. -/
example : IsQuasicategoryLeftAdjoint (𝟙 Interval) (𝟙 Interval) := by
  let e := stdSimplex.isoNerve.{2} 1
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  let : Interval.Quasicategory := quasicategory_of_innerFibration e.hom
  let : (opFunctor.obj Interval).Quasicategory := quasicategory_op
  let p : Interval ⟶ ⊤_ SSet.{2} := terminal.from Interval
  have hCart : IsCartesianFibration p := (isCartesianFibration_iff_shared p).2
    ((LeanFormalizations.Quasicategories.cartesianFibrations_iff_op_cocartesianFibrations p).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
        (terminalIsTerminal.isTerminalObj opFunctor)))
  have hProjection := isCartesianFibration_of_isPullback productPullback hCart
  have hComponent (x : Interval _⦋0⦌) :
      IntervalCorrespondence.intervalEdge x ≫ productCylinder.hom ≫ fst Interval Interval = SSet.const x := by
    rw [productCylinder, Category.id_comp, IntervalCorrespondence.intervalEdge,
      CartesianMonoidalCategory.lift_fst]
  have hLeft : productCorrespondence.IsAssociatedLeft (𝟙 Interval) := by
    have hEdge (x : Interval _⦋0⦌) :
        IsCocartesianEdge projection (IntervalCorrespondence.intervalEdge x ≫ productCylinder.hom) := by
      let : InnerFibration p := hCart.innerFibration
      let : (⊤_ SSet.{2}).Quasicategory :=
        (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
      apply (isCocartesianEdge_iff_shared _ _).2
      apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback productPullback
      rw [Category.assoc, hComponent]
      exact LeanFormalizations.Quasicategories.isCocartesianEdge_const p x
    unfold IntervalCorrespondence.IsAssociatedLeft
    rw [Category.id_comp]
    exact ⟨productCylinder, hEdge⟩
  let : IsIso productCorrespondence.source := inferInstanceAs (IsIso (productFiberIso Interval 0).hom)
  let : InnerFibration productCorrespondence.projection := hProjection.innerFibration
  have hRight : productCorrespondence.IsAssociatedRight (𝟙 Interval) := by
    have hEdge (x : Interval _⦋0⦌) :
        IsCartesianEdge projection (IntervalCorrespondence.intervalEdge x ≫ productCylinder.hom) := by
      apply isCartesianEdge_of_isPullback productPullback
      rw [Category.assoc, hComponent]
      exact hCart.isCartesianEdge_const x
    unfold IntervalCorrespondence.IsAssociatedRight
    rw [Category.id_comp]
    exact ⟨productCylinder, hEdge⟩
  exact ⟨{ toIntervalCorrespondence := productCorrespondence
           sourceQuasicategory := inferInstance
           targetQuasicategory := inferInstance
           cartesian := hProjection
           cocartesian := productCorrespondence.isCocartesianFibration_of_associatedLeft hLeft }, hLeft, hRight⟩

private abbrev J := coherentIso.{2}
private abbrev collapse : J ⊗ Interval ⟶ Interval := snd _ _

private theorem collapse_rlp : (monomorphisms SSet.{2}).rlp collapse :=
  (monomorphisms SSet.{2}).rlp.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct J Interval)
      terminalIsTerminal) coherentIso.rlp_terminal_from

private def expandedCorrespondence : IntervalCorrespondence Point Point where
  total := J ⊗ Interval
  projection := collapse
  source := coherentIso.sourceInclusion ≫ (productFiberIso J 0).hom
  target := coherentIso.sourceInclusion ≫ (productFiberIso J 1).hom
  sourceEquivalence := categoricalEquivalences.comp_mem _ _
    coherentIso.categoricalEquivalence_sourceInclusion (categoricalEquivalences.of_isIso _)
  targetEquivalence := categoricalEquivalences.comp_mem _ _
    coherentIso.categoricalEquivalence_sourceInclusion (categoricalEquivalences.of_isIso _)

private theorem expandedProjection_cocartesian : IsCocartesianFibration collapse := by
  apply (isCocartesianFibration_iff_shared _).2
  apply LeanFormalizations.Quasicategories.cocartesianFibrations_of_leftFibrations
  rintro _ _ _ ⟨i, hi⟩
  exact collapse_rlp _ inferInstance

private theorem expanded_source : expandedCorrespondence.sourceInclusion ≫ collapse =
    correspondence.sourceInclusion := by
  change (coherentIso.sourceInclusion ≫ (productFiberIso J 0).hom ≫ pullback.fst _ _) ≫ collapse =
    (endpointIso 0).hom ≫ pullback.fst _ _
  rw [Category.assoc, Category.assoc, productFiberIso, pullback.lift_fst_assoc, lift_snd,
    SSet.comp_const, endpointIso, pullback.lift_fst]

private theorem expanded_target : expandedCorrespondence.targetInclusion ≫ collapse =
    correspondence.targetInclusion := by
  change (coherentIso.sourceInclusion ≫ (productFiberIso J 1).hom ≫ pullback.fst _ _) ≫ collapse =
    (endpointIso 1).hom ≫ pullback.fst _ _
  rw [Category.assoc, Category.assoc, productFiberIso, pullback.lift_fst_assoc, lift_snd,
    SSet.comp_const, endpointIso, pullback.lift_fst]

-- A comparison with nontrivial strict fibers: the coherent interval has
-- distinct vertices, both projecting to the same vertex of the base.
example : expandedCorrespondence.IsAssociatedLeft (𝟙 Point) ∧
    correspondence.IsAssociatedLeft (𝟙 Point) ∧ ¬ IsIso collapse := by
  have hLeft : correspondence.IsAssociatedLeft (𝟙 Point) :=
    ⟨by simpa only [Category.id_comp] using cylinder, fun _ ↦
      isCartesianEdge_of_isIso (SSet.opFunctor.map (𝟙 Interval)) _⟩
  have hCart : IsCocartesianFibration correspondence.projection :=
    isCartesianFibration_of_isIso (SSet.opFunctor.map (𝟙 Interval))
  have hTransfer := CartesianIntervalCorrespondence.isAssociatedLeft_iff_of_equivalence
    expandedCorrespondence correspondence collapse (𝟙 Point) (Category.comp_id _) expanded_source expanded_target
    (categoricalEquivalence_of_rlp_monomorphisms collapse_rlp) expandedProjection_cocartesian hCart
  refine ⟨hTransfer.2 hLeft, hTransfer.1 (hTransfer.2 hLeft), ?_⟩
  intro hIso
  let : IsIso collapse := hIso
  let a : Interval ⟶ J ⊗ Interval := lift (SSet.const coherentIso.x₀) (𝟙 Interval)
  let b : Interval ⟶ J ⊗ Interval := lift (SSet.const coherentIso.x₁) (𝟙 Interval)
  have hab : a = b := (cancel_mono collapse).1 (by simp only [a, b, collapse, lift_snd])
  have hconst := congrArg (fun s : Interval ⟶ J ⊗ Interval ↦ s ≫ fst J Interval) hab
  dsimp only [a, b] at hconst
  rw [lift_fst, lift_fst] at hconst
  apply coherentIso_x₀_ne_x₁
  simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using
    congrArg (fun f : Interval ⟶ J ↦ yonedaEquiv (endpoint 0 ≫ f)) hconst

end

end HigherToposTheory.QuasicategoryAdjunctionExamples
