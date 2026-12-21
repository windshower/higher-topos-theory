module

import HigherToposTheory.Chapter5.FixedShapeTowerColimits
import HigherToposTheory.Chapter4.FiniteColimits
import Mathlib.CategoryTheory.Functor.OfSequence

/-! A strict countable tower of squares whose transitions swap the two axes. -/

open CategoryTheory Limits Opposite SSet MorphismProperty HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev Square := Fin 2 × Fin 2
private abbrev squareNerve := nerve Square

private def swapFunctor : Square ⥤ Square where
  obj x := x.swap
  map f := (f.2, f.1)

private def swapAxes : squareNerve ⟶ squareNerve := nerveMap swapFunctor

private theorem swapAxes_twice : swapAxes ≫ swapAxes = 𝟙 squareNerve := by
  have h : swapFunctor ⋙ swapFunctor = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun x ↦ by cases x; rfl) (fun _ _ _ ↦
      Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  change nerveFunctor.map (swapFunctor.toCatHom ≫ swapFunctor.toCatHom) =
    𝟙 (nerveFunctor.obj (Cat.of Square))
  rw [show swapFunctor.toCatHom ≫ swapFunctor.toCatHom = 𝟙 (Cat.of Square) from Cat.Hom.ext h,
    CategoryTheory.Functor.map_id]

private abbrev tower : ℕᵒᵖ ⥤ SSet.{0} := Functor.ofOpSequence (X := fun _ ↦ squareNerve) (fun _ ↦ swapAxes)

private def verticalArrow : ((0, 0) : Square) ⟶ (0, 1) :=
  (𝟙 (0 : Fin 2), homOfLE (show (0 : Fin 2) ≤ 1 from by decide))

private def vertical : (Δ[1] : SSet.{0}) ⟶ squareNerve :=
  SSet.yonedaEquiv.symm (nerve.edgeMk verticalArrow).edge

private def diagrams : ℕ → ((Δ[1] : SSet.{0}) ⟶ squareNerve) :=
  Nat.rec vertical (fun _ p ↦ p ≫ swapAxes)

private def diagram : (Δ[1] : SSet.{0}) ⟶ limit tower := by
  let legs : (Functor.const ℕᵒᵖ).obj (Δ[1] : SSet.{0}) ⟶ tower :=
    NatTrans.ofOpSequence diagrams (fun n ↦ by
      change 𝟙 _ ≫ diagrams n = diagrams (n + 1) ≫ tower.map _
      rw [Category.id_comp, Functor.ofOpSequence_map_homOfLE_succ]
      change diagrams n = (diagrams n ≫ swapAxes) ≫ swapAxes
      rw [Category.assoc, swapAxes_twice, Category.comp_id])
  exact limit.lift tower ⟨_, legs⟩

private def endpoint (p : (Δ[1] : SSet.{0}) ⟶ squareNerve) : Square :=
  nerveEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ p))

private abbrev projection (n : ℕ) : limit tower ⟶ squareNerve := limit.π tower (op n)

private theorem diagram_projection (n : ℕ) : diagram ≫ projection n = diagrams n := by
  unfold diagram
  exact limit.lift_π _ (op n)

private theorem movingEndpoints :
    endpoint (diagram ≫ projection 0) = (0, 1) ∧
      endpoint (diagram ≫ projection 1) = (1, 0) := by
  rw [diagram_projection 0, diagram_projection 1]
  constructor
  · rw [show diagrams 0 = vertical from rfl, endpoint, stdSimplex.yonedaEquiv_δ_comp]
    rw [vertical, Equiv.apply_symm_apply]
    rfl
  · rw [show diagrams 1 = vertical ≫ swapAxes from rfl, endpoint, ← Category.assoc,
      SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, vertical, Equiv.apply_symm_apply]
    rfl

-- The original diagram changes its second and then its first coordinate.
-- The actual colimit cone has those projected diagrams and is colimiting in
-- the limit and at every stage.
example : ∃ c : simplicialJoin (Δ[1] : SSet.{0}) Δ[0] ⟶ limit tower,
    simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫ c = diagram ∧ IsColimitDiagram c ∧
    (∀ n : ℕ, IsColimitDiagram (c ≫ limit.π tower (op n))) ∧
    endpoint (simplicialJoinInl _ _ ≫ c ≫ projection 0) ≠
      endpoint (simplicialJoinInl _ _ ≫ c ≫ projection 1) := by
  obtain ⟨_, hcolim, hproject⟩ := colimitDiagrams_limit_categoricalFibrationTower tower
    (fun _ ↦ inferInstanceAs squareNerve.Quasicategory) (fun n ↦ by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      let : IsIso swapAxes := ⟨⟨swapAxes, swapAxes_twice, swapAxes_twice⟩⟩
      exact categoricalFibrations.of_isIso swapAxes) (fun _ p ↦ exists_isColimitDiagram_stdSimplex (C := squareNerve) 1 p)
    (fun n c hc ↦ by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact isColimitDiagram_postcomp_stdSimplex swapAxes 1 c hc)
  obtain ⟨c, hbase, hc⟩ := hcolim diagram
  refine ⟨c, hbase, hc, (hproject c).1 hc, ?_⟩
  rw [← Category.assoc, ← Category.assoc, hbase, movingEndpoints.1, movingEndpoints.2]
  decide
