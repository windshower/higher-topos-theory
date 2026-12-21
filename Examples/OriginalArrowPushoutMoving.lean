module

import HigherToposTheory.Chapter6.SpacesArrowPushouts
import HigherToposTheory.Chapter1.WeakContractibility
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanCube
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanSquare

/-!
A supplied square whose horizontal legs collapse the walking isomorphism
to a point while the two vertical legs are identities. The original
descent theorem applies to its literal four edges.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet HomotopicalAlgebra
open HigherToposTheory OriginalArrowSquare RelativeNerve
open LeanFormalizations.Quasicategories (arrowEndpoint kanComplex_standardPoint)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance : (SSet.coherentIso.{0}).KanComplex := coherentIso_kanComplex

private abbrev X := SSet.coherentIso.{0}
private abbrev Y := (Δ[0] : SSet.{0})
local instance : Y.KanComplex := kanComplex_standardPoint
private abbrev p : X ⟶ Y := stdSimplex.isTerminalObj₀.from X

private def firstCoordinate : ArrowCubeIndex.{0} ⥤ Fin 2 where
  obj x := x.1.down.1
  map f := homOfLE (leOfHom f.1).1
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev F : ArrowCubeIndex.{0} ⥤ SSet.{0} :=
  firstCoordinate ⋙ ComposableArrows.mk₁ p

private theorem hF (x : ArrowCubeIndex.{0}) : (F.obj x).KanComplex := by
  change ((ComposableArrows.mk₁ p).obj (firstCoordinate.obj x)).KanComplex
  generalize firstCoordinate.obj x = i
  fin_cases i
  · exact coherentIso_kanComplex
  · exact kanComplex_standardPoint

private abbrev H := kanCubeArrowDiagram F
private abbrev s := kanCubeNerve F hF

set_option backward.isDefEq.respectTransparency false in
private theorem endpoint_vertical_isIso (k : Fin 2) :
    IsIso ((kanCubeEndpoint F k).map squareWest) ∧ IsIso ((kanCubeEndpoint F k).map squareEast) := by
  constructor
  · change IsIso ((ComposableArrows.mk₁ p).map
      (firstCoordinate.map (cubeProdHom squareWest (𝟙 (ULift.up k)))))
    have he : firstCoordinate.map (cubeProdHom squareWest (𝟙 (ULift.up k))) = 𝟙 (0 : Fin 2) :=
      Subsingleton.elim _ _
    rw [he, (ComposableArrows.mk₁ p).map_id (0 : Fin 2)]
    exact inferInstanceAs (IsIso (𝟙 X))
  · change IsIso ((ComposableArrows.mk₁ p).map
      (firstCoordinate.map (cubeProdHom squareEast (𝟙 (ULift.up k)))))
    have he : firstCoordinate.map (cubeProdHom squareEast (𝟙 (ULift.up k))) = 𝟙 (1 : Fin 2) :=
      Subsingleton.elim _ _
    rw [he, (ComposableArrows.mk₁ p).map_id (1 : Fin 2)]
    exact inferInstanceAs (IsIso (𝟙 Y))

set_option backward.isDefEq.respectTransparency false in
private theorem moving_isPushout : IsPushoutSquare s := by
  apply (isPushoutSquare_spaceArrows_iff s).2
  have atEndpoint (k : Fin 2) :
      IsPushoutSquare (kanSquareDiagramNerve (kanCubeEndpoint F k) (fun x ↦ hF (x, ULift.up k))) := by
    let G := kanCubeEndpoint F k
    let c := opFunctor.mapCocone (kanSquareCocone G)
    let f₁ : kanSpanRoot.{0} ⟶ kanSpanLeft := homOfLE (ULift.up_le.2 (by decide))
    let f₂ : kanSpanRoot.{0} ⟶ kanSpanRight := homOfLE (ULift.up_le.2 (by decide))
    let : IsIso (G.map squareWest) := (endpoint_vertical_isIso k).1
    let : IsIso (G.map squareEast) := (endpoint_vertical_isIso k).2
    let D := (squareSpanInclusion ⋙ G) ⋙ opFunctor
    let : IsIso (D.map f₂) :=
      inferInstanceAs (IsIso (opFunctor.map (G.map squareWest)))
    let : IsIso (c.ι.app kanSpanLeft) :=
      inferInstanceAs (IsIso (opFunctor.map (G.map squareEast)))
    let : Mono (D.map f₂) := inferInstance
    have pushout :
        IsPushout (D.map f₁) (D.map f₂) (c.ι.app kanSpanLeft) (c.ι.app kanSpanRight) :=
      IsPushout.of_vert_isIso ⟨(c.w f₁).trans (c.w f₂).symm⟩
    have hc (x : SpanPoset.{0}) : (D.obj x).KanComplex := by
      let : (G.obj (squareSpanInclusion.obj x)).KanComplex :=
        hF (squareSpanInclusion.obj x, ULift.up k)
      exact inferInstanceAs (G.obj (squareSpanInclusion.obj x)).op.KanComplex
    apply (isPushoutSquare_iff_weakEquivalence_relativeNerveCoconeMap G (fun x ↦ hF (x, ULift.up k))).2
    apply (weakEquivalence_relativeNerveCoconeMap_iff_pushout_desc c hc f₁ f₂).2
    let q := pushout.isoPushout.inv
    have he : q = Limits.pushout.desc (c.ι.app kanSpanLeft) (c.ι.app kanSpanRight)
        ((c.w f₁).trans (c.w f₂).symm) := by
      apply Limits.pushout.hom_ext
      · exact pushout.inl_isoPushout_inv.trans (Limits.pushout.inl_desc _ _ _).symm
      · exact pushout.inr_isoPushout_inv.trans (Limits.pushout.inr_desc _ _ _).symm
    rw [← he]
    infer_instance
  rw [kanCubeNerve_endpoint, kanCubeNerve_endpoint]
  exact ⟨atEndpoint 0, atEndpoint 1⟩

set_option backward.isDefEq.respectTransparency false in
private theorem structure_map (x : SquarePoset.{0}) :
    (H.obj x).hom = 𝟙 (H.obj x).left := by
  change (ComposableArrows.mk₁ p).map
    (firstCoordinate.map (cubeProdHom (𝟙 x) cubeIntervalArrow)) =
      𝟙 ((ComposableArrows.mk₁ p).obj x.down.1)
  have he : firstCoordinate.map (cubeProdHom (𝟙 x) cubeIntervalArrow) = 𝟙 x.down.1 :=
    Subsingleton.elim _ _
  rw [he, (ComposableArrows.mk₁ p).map_id x.down.1]

set_option backward.isDefEq.respectTransparency false in
private theorem moving_modelCartesian {x y : SquarePoset.{0}} (f : x ⟶ y) :
    IsKanHomotopyCartesian ((H ⋙ opFunctor.mapArrow).map f) := by
  apply (isKanHomotopyCartesian_iff_opMapArrow (H.map f)).1
  have eq : (H.map f).right = (H.map f).left := by
    change (ComposableArrows.mk₁ p).map
      (firstCoordinate.map (cubeProdHom f (𝟙 (ULift.up 1)))) = (ComposableArrows.mk₁ p).map
        (firstCoordinate.map (cubeProdHom f (𝟙 (ULift.up 0))))
    exact congrArg (ComposableArrows.mk₁ p).map (Subsingleton.elim _ _)
  let : Fibration (H.obj y).hom := by rw [structure_map]; infer_instance
  apply isKanHomotopyCartesian_of_isPullback
  rw [structure_map x, structure_map y, eq]
  exact IsPullback.id_vert _

private theorem moving_cartesian (v : Bool) (i : Fin 2) :
    Cartesian (axisInclusion v i ≫ s) :=
  (originalArrowCartesian_iff_kanCubeFace_model F hF (AreHomotopic.refl _) v i).2
    (moving_modelCartesian _)

private theorem north_not_mono : ¬ Mono (H.map squareNorth).left := by
  have h : (H.map squareNorth).left = p := by
    change (ComposableArrows.mk₁ p).map
      (firstCoordinate.map (cubeProdHom squareNorth (𝟙 (ULift.up 0)))) = p
    rw [show firstCoordinate.map (cubeProdHom squareNorth (𝟙 (ULift.up 0))) =
      homOfLE (by decide : (0 : Fin 2) ≤ 1) from Subsingleton.elim _ _]
    rfl
  rw [h]
  intro inst
  let : Mono p := inst
  have e : (SSet.const SSet.coherentIso.x₀ : Y ⟶ X) = SSet.const SSet.coherentIso.x₁ :=
    (cancel_mono p).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact coherentIso_x₀_ne_x₁
    ((SSet.yonedaEquiv_const SSet.coherentIso.x₀).symm.trans
      ((congrArg (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)) e).trans
        (SSet.yonedaEquiv_const SSet.coherentIso.x₁)))

example :
    IsPushoutSquare s ∧ Cartesian (horizontal 0 ≫ s) ∧ Cartesian (vertical 0 ≫ s) ∧
      Cartesian (horizontal 1 ≫ s) ∧ Cartesian (vertical 1 ≫ s) ∧ ¬ Mono (H.map squareNorth).left := by
  have hN : Cartesian (horizontal 0 ≫ s) := moving_cartesian false 0
  have hW : Cartesian (vertical 0 ≫ s) := moving_cartesian true 0
  obtain ⟨hS, hE⟩ := originalArrowPushout s moving_isPushout hN hW
  exact ⟨moving_isPushout, hN, hW, hS, hE, north_not_mono⟩
