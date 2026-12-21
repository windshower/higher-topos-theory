module

import HigherToposTheory

/-! The sole-root client uses a moving ordinal operator and a moving target
map through the original representable comparison in carrier universe one. -/

open CategoryTheory HigherToposTheory Opposite
open scoped Simplicial

universe v w

noncomputable example (C : Type v) [Category.{w} C] (X : NonemptyFinLinOrd.{1}ᵒᵖ ⥤ C) :
    (finiteOrderedSimplicialDiagramEquivalence.{1, v, w} C).inverse.obj
      ((finiteOrderedSimplicialDiagramEquivalence.{1, v, w} C).functor.obj X) ≅ X :=
  (finiteOrderedSimplicialDiagramEquivalence.{1, v, w} C).unitIso.symm.app X

private abbrev two : NonemptyFinLinOrd.{1} := finiteOrdinalFunctor.obj ⦋1⦌
private abbrev three : NonemptyFinLinOrd.{1} := finiteOrdinalFunctor.obj ⦋2⦌

private def shift : two ⟶ three :=
  NonemptyFinLinOrd.ofHom ⟨fun x ↦ ULift.up x.down.succ, fun _ _ h ↦ Nat.succ_le_succ h⟩

private noncomputable abbrev diagram :=
  yoneda ⋙ (finiteOrderedSimplicialDiagramEquivalence (Type 1)).functor

-- The two endpoints move from 0 and 1 to 1 and 2.
example (i : Fin 2) :
    (orderedSimplexEquiv (J := three) ⦋1⦌
      ((finiteOrderedSimplexYonedaIso.hom.app three).app (op ⦋1⦌)
        ((diagram.map shift).app (op ⦋1⦌) (𝟙 two))) i).down.val = i.val + 1 := by
  rfl

-- Restricting along the zeroth coface reads back the last endpoint.
example :
    (orderedSimplexEquiv (J := three) ⦋0⦌
      ((finiteOrderedSimplexYonedaIso.hom.app three).app (op ⦋0⦌)
        ((diagram.obj three).map (SimplexCategory.δ (0 : Fin 2)).op
          ((diagram.map shift).app (op ⦋1⦌) (𝟙 two)))) 0).down.val = 2 := by
  rfl
