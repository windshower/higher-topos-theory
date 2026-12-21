module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.ClassifyingObjects

/-!
Import regression test for `HigherToposTheory.Chapter6.ClassifyingObjects` (HTT Definition
6.1.6.1). The predicates are exposed with their defining statements, and the subobject
classifier predicate for the ∞-category of spaces, in `SSet.{u + 1}`, elaborates at the
discrete two-point space of Example 6.1.6.2.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

example {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    ClassifiesArrowClass S f ↔ ∃ v : (arrowClassPullbackSubcategory S : SSet.{u}) _⦋0⦌,
      arrowVertexEquiv X v.1.1 = f ∧ SimplicialMap.IsHFinal v :=
  Iff.rfl

example {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) (y : X _⦋0⦌) :
    IsClassifyingObject S y ↔ ∃ f : (Δ[1] : SSet.{u}) ⟶ X,
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) = y ∧ ClassifiesArrowClass S f :=
  Iff.rfl

example {X : SSet.{u}} [X.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ X) :
    f ∈ monomorphismArrows X ↔ IsMonomorphism (Edge.mk' (SSet.yonedaEquiv f)) :=
  Iff.rfl

example {X : SSet.{u}} [X.Quasicategory] (y : X _⦋0⦌) :
    IsSubobjectClassifier y ↔ IsClassifyingObject (monomorphismArrows X) y :=
  Iff.rfl

/-- The statement of HTT Example 6.1.6.2 at the Book's universe convention. -/
example : Prop :=
  IsSubobjectClassifier (spaces.ofKan (discreteKan (ULift.{u} Bool)))

example : List Lean.Name :=
  [ ``HigherToposTheory.arrowClassPullbackVertex
  , ``HigherToposTheory.arrowVertexEquiv_arrowClassPullbackVertex
  , ``HigherToposTheory.eq_arrowClassPullbackVertex
  , ``HigherToposTheory.arrowVertexEquiv_mem_of_arrowClassPullback
  , ``HigherToposTheory.arrowClassPullbackTarget_app_zero
  , ``HigherToposTheory.isPullbackStableArrowClass_monomorphismArrows
  , ``HigherToposTheory.ClassifiesArrowClass.mem
  , ``HigherToposTheory.classifiesArrowClass_iff
  , ``HigherToposTheory.isClassifyingObject_iff
  , ``HigherToposTheory.classifiesArrowClass_tfae ]
