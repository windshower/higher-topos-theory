module

import HigherToposTheory.Chapter6.CategoryOfSimplicesFiberProduct

/-!
Narrow public import for the fiber product description of the category of simplices in HTT
Notation 6.1.2.5. The statements below use only what the module exports, and the descriptions of
the functor hold by `rfl` across the module boundary.
-/

open CategoryTheory Limits SSet HigherToposTheory
open CategoryTheory.Limits.CategoricalPullback
open scoped Simplicial

universe u

variable {K : SSet.{u}}

example (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.fiberProductEquivalence K).functor.obj x).fst = ⦋x.dim⦌ :=
  rfl

example (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.fiberProductEquivalence K).functor.obj x).snd = Over.mk x.simplex :=
  rfl

example (y : CategoricalPullback SSet.stdSimplex.{u} (Over.forget K)) :
    ((CategoryOfSimplices.fiberProductEquivalence K).inverse.obj y).simplex =
      y.iso.hom ≫ y.snd.hom :=
  rfl

example : (CategoryOfSimplices.fiberProductEquivalence K).functor.IsEquivalence :=
  inferInstance

example : (CategoryOfSimplices.toStrictFiberProduct K).IsEquivalence :=
  inferInstance

example (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.toStrictFiberProduct K).obj x).obj =
      (CategoryOfSimplices.fiberProductEquivalence K).functor.obj x :=
  rfl

example : List Lean.Name :=
  [ ``costructuredArrowToCategoricalPullback,
    ``categoricalPullbackToCostructuredArrow,
    ``costructuredArrowEquivCategoricalPullback,
    ``costructuredArrowEquivCategoricalPullback_functor,
    ``costructuredArrowToCategoricalPullback_comp_π₁,
    ``costructuredArrowToCategoricalPullback_comp_π₂,
    ``CategoryOfSimplices.fiberProductEquivalence,
    ``CategoryOfSimplices.fiberProductEquivalence_functor_obj,
    ``CategoryOfSimplices.fiberProductEquivalence_functor_comp_π₁,
    ``CategoryOfSimplices.fiberProductEquivalence_functor_comp_π₂,
    ``strictPullbackObjects,
    ``CategoryOfSimplices.toStrictFiberProduct,
    ``CategoryOfSimplices.bijective_toStrictFiberProduct_obj]
