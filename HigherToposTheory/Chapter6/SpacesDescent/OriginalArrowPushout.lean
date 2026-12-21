module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowRelativePushout
public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowSquareFaces
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanCube
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.RealizedKanComparison

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance originalArrowPushoutKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

open OriginalArrowSquare

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary pushout of the two model relative-nerve arrows maps by
componentwise weak equivalences to the supplied model apex. -/
theorem kanCubeNerve_pushoutApex_weakEquivalences
    (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex)
    (hs : IsPushoutSquare (kanCubeNerve F hF)) :
    let c := kanSquareCocone (kanCubeArrowDiagram F ⋙ SSet.opFunctor.mapArrow)
    WeakEquivalence (relativeNerveArrowCocone c).left ∧
      WeakEquivalence (relativeNerveArrowCocone c).right := by
  obtain ⟨hP₀, hP₁⟩ := (isPushoutSquare_spaceArrows_iff (kanCubeNerve F hF)).1 hs
  rw [kanCubeNerve_endpoint] at hP₀ hP₁
  exact ⟨(isPushoutSquare_iff_weakEquivalence_relativeNerveCoconeMap (kanCubeEndpoint F 0)
    (fun _ ↦ hF _)).1 hP₀,
    (isPushoutSquare_iff_weakEquivalence_relativeNerveCoconeMap (kanCubeEndpoint F 1)
      (fun _ ↦ hF _)).1 hP₁⟩

set_option backward.isDefEq.respectTransparency false in
/-- Read a supplied Cartesian test as the homotopy-Cartesian condition on
the corresponding strict model face. -/
theorem originalArrowCartesian_iff_kanCubeFace_model {s : SpaceArrowSquare.{u}}
    (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex)
    (comparison : AreHomotopic s (kanCubeNerve F hF)) (v : Bool) (i : Fin 2) :
    Cartesian (axisInclusion v i ≫ s) ↔
      IsKanHomotopyCartesian ((kanCubeArrowDiagram F ⋙ SSet.opFunctor.mapArrow).map
        ((squareAxis v i).map cubeIntervalArrow)) := by
  let H := kanCubeArrowDiagram F
  let a := H.map ((squareAxis v i).map cubeIntervalArrow)
  let : (H.obj ((squareAxis v i).obj (ULift.up 0))).left.KanComplex := hF (_, ULift.up 0)
  let : (H.obj ((squareAxis v i).obj (ULift.up 0))).right.KanComplex := hF (_, ULift.up 1)
  let : (H.obj ((squareAxis v i).obj (ULift.up 1))).left.KanComplex := hF (_, ULift.up 0)
  let : (H.obj ((squareAxis v i).obj (ULift.up 1))).right.KanComplex := hF (_, ULift.up 1)
  exact (OriginalArrowSquare.cartesian_iff_model_of_comparison comparison (axisInclusion v i) a
    (kanCubeNerve_face_strictSquare F hF v i)).trans (isKanHomotopyCartesian_iff_opMapArrow a)

set_option backward.isDefEq.respectTransparency false in
/-- Apply the model pushout theorem using the given cocone and the four
tests on the supplied square. -/
theorem originalArrowPushout_of_kanCubeModel {s : SpaceArrowSquare.{u}}
    (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex)
    (hA : WeakEquivalence (relativeNerveArrowCocone
      (kanSquareCocone (kanCubeArrowDiagram F ⋙ SSet.opFunctor.mapArrow))).left)
    (hB : WeakEquivalence (relativeNerveArrowCocone
      (kanSquareCocone (kanCubeArrowDiagram F ⋙ SSet.opFunctor.mapArrow))).right)
    (modelEdge : ∀ (v : Bool) (i : Fin 2), Cartesian (axisInclusion v i ≫ s) ↔
      IsKanHomotopyCartesian ((kanCubeArrowDiagram F ⋙ SSet.opFunctor.mapArrow).map
        ((squareAxis v i).map cubeIntervalArrow)))
    (hNorth : Cartesian (horizontal 0 ≫ s)) (hWest : Cartesian (vertical 0 ≫ s)) :
    Cartesian (horizontal 1 ≫ s) ∧ Cartesian (vertical 1 ≫ s) := by
  let H := kanCubeArrowDiagram F
  let G := H ⋙ SSet.opFunctor.mapArrow
  let c := kanSquareCocone G
  have hcL (x : SpanPoset.{u}) : ((squareSpanInclusion ⋙ G).obj x).left.KanComplex := by
    let : (H.obj (squareSpanInclusion.obj x)).left.KanComplex :=
      hF (squareSpanInclusion.obj x, ULift.up 0)
    exact inferInstanceAs (H.obj (squareSpanInclusion.obj x)).left.op.KanComplex
  have hcR (x : SpanPoset.{u}) : ((squareSpanInclusion ⋙ G).obj x).right.KanComplex := by
    let : (H.obj (squareSpanInclusion.obj x)).right.KanComplex :=
      hF (squareSpanInclusion.obj x, ULift.up 1)
    exact inferInstanceAs (H.obj (squareSpanInclusion.obj x)).right.op.KanComplex
  let f₁ : kanSpanRoot.{u} ⟶ kanSpanLeft := homOfLE (ULift.up_le.2 (by decide))
  let f₂ : kanSpanRoot.{u} ⟶ kanSpanRight := homOfLE (ULift.up_le.2 (by decide))
  obtain ⟨hE, hS⟩ := kanHomotopyCartesian_of_relativeNerveArrowCocone
    KanModelStructure.rightProper c hcL hcR f₁ f₂ hA hB
      ((modelEdge false 0).1 hNorth) ((modelEdge true 0).1 hWest)
  exact ⟨(modelEdge false 1).2 hS, (modelEdge true 1).2 hE⟩

end
end HigherToposTheory
