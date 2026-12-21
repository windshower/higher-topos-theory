module

import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter4.CoequalizerCoproductColimits
import Mathlib.CategoryTheory.WithTerminal.Basic

/-! A walking parallel pair has distinct, noncoequalizable arrows. After
adjoining a terminal object its nerve admits a cone over the same moving pair. -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

private abbrev Pair := AsSmall.{0} WalkingParallelPair
private abbrev Target := WithTerminal WalkingParallelPair

private abbrev testDiagram : coequalizerShape.{0} ⟶ nerve Target :=
  nerveMap ((AsSmall.down : Pair ⥤ WalkingParallelPair) ⋙ WithTerminal.incl)

private abbrev testEdge (f : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) :
    (Δ[1] : SSet.{0}) ⟶ coequalizerShape.{0} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((AsSmall.up (C := WalkingParallelPair)).map f))

private theorem movingEdges :
    testEdge WalkingParallelPairHom.left ≫ testDiagram ≠
      testEdge WalkingParallelPairHom.right ≫ testDiagram := by
  intro h
  have he (f : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) :
      SSet.yonedaEquiv (testEdge f ≫ testDiagram) =
        ComposableArrows.mk₁ ((WithTerminal.incl (C := WalkingParallelPair)).map f) := by
    refine (SSet.yonedaEquiv_comp (testEdge f) testDiagram).trans ?_
    have h₁ : SSet.yonedaEquiv (testEdge f) =
        ComposableArrows.mk₁ ((AsSmall.up (C := WalkingParallelPair)).map f) :=
      (SSet.yonedaEquiv (X := coequalizerShape.{0}) (n := ⦋1⦌)).apply_symm_apply _
    have h₂ := congrArg (fun x ↦ testDiagram.app (op ⦋1⦌) x) h₁
    exact h₂.trans (nerveMap_app_mk₁ _ _)
  have hm : ComposableArrows.mk₁ ((WithTerminal.incl (C := WalkingParallelPair)).map WalkingParallelPairHom.left) =
      ComposableArrows.mk₁ ((WithTerminal.incl (C := WalkingParallelPair)).map WalkingParallelPairHom.right) :=
    (he WalkingParallelPairHom.left).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (he WalkingParallelPairHom.right))
  have hh := congrArg (fun x : ComposableArrows Target 1 ↦ ComposableArrows.arrowEquiv x) hm
  have hh' : Arrow.mk ((WithTerminal.incl (C := WalkingParallelPair)).map WalkingParallelPairHom.left) =
      Arrow.mk ((WithTerminal.incl (C := WalkingParallelPair)).map WalkingParallelPairHom.right) := hh
  have hf := (Arrow.mk_inj _ _).1 hh'
  have hne : WalkingParallelPairHom.left ≠ WalkingParallelPairHom.right := by decide
  exact hne ((WithTerminal.incl (C := WalkingParallelPair)).map_injective hf)

example : ∃ q : simplicialRightCone coequalizerShape.{0} ⟶ nerve Target,
    simplicialRightConeDiagram.app _ ≫ q = testDiagram ∧
      testEdge WalkingParallelPairHom.left ≫ simplicialRightConeDiagram.app _ ≫ q ≠
        testEdge WalkingParallelPairHom.right ≫ simplicialRightConeDiagram.app _ ≫ q := by
  obtain ⟨q, hq⟩ := exists_rightCone_nerve_of_isFiltered finite_coequalizerShape testDiagram
  refine ⟨q, hq, ?_⟩
  change testEdge WalkingParallelPairHom.left ≫
      (simplicialRightConeDiagram.app coequalizerShape.{0} ≫ q) ≠
    testEdge WalkingParallelPairHom.right ≫
      (simplicialRightConeDiagram.app coequalizerShape.{0} ≫ q)
  rw [hq]
  exact movingEdges

private noncomputable def boundaryDiagram : (∂Δ[2] : SSet.{0}) ⟶ nerve Target :=
  (∂Δ[2]).ι ≫ SSet.yonedaEquiv.symm
    (ComposableArrows.mk₂ ((WithTerminal.incl (C := WalkingParallelPair)).map WalkingParallelPairHom.left)
      ((WithTerminal.starTerminal : IsTerminal (WithTerminal.star : Target)).from _))

example : ∃ q : simplicialRightCone (∂Δ[2] : SSet.{0}) ⟶ nerve Target,
    simplicialRightConeDiagram.app _ ≫ q = boundaryDiagram :=
  exists_rightCone_nerve_of_isFiltered inferInstance boundaryDiagram

example : ¬ IsFiltered (nerve WalkingParallelPair) := by
  intro h
  let h' := isFiltered_nerve_iff_ordinary.1 h
  obtain ⟨X, u, hu⟩ := h'.cocone_maps WalkingParallelPairHom.left WalkingParallelPairHom.right
  cases X
  · change WalkingParallelPairHom .one .zero at u
    cases u
  · change WalkingParallelPairHom .one .one at u
    cases u
    rw [walkingParallelPairHom_id, Category.comp_id, Category.comp_id] at hu
    exact (by decide : WalkingParallelPairHom.left ≠ WalkingParallelPairHom.right) hu

end HigherToposTheory.Examples
