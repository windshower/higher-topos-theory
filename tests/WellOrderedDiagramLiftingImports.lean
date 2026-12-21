module

import HigherToposTheory

open CategoryTheory Limits Opposite HomotopicalAlgebra
open HigherToposTheory.WellOrderedDiagram

example : List Lean.Name := [``projectiveCofibrations_iff_relativeLatchingMap,
  ``projectiveFibrations_llp_iff_relativeLatchingMap, ``injectiveFibrations_iff_relativeMatchingMap,
  ``injectiveCofibrations_rlp_iff_relativeMatchingMap, ``latchingIsoOppositeMatching]

universe w u v

example {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A]
    [HasColimitsOfSize.{w, w} A] [HasLimitsOfSize.{w, w} A] (j : J) {F G : Jᵒᵖ ⥤ A} (f : F ⟶ G) :
    (pushout.inl _ _) ≫ relativeLatchingMap j f.rightOp = (f.app (op j)).op ∧
      relativeMatchingMap j f ≫ pullback.snd _ _ = matchingMap j F :=
  ⟨inl_relativeLatchingMap j f.rightOp, relativeMatchingMap_snd j f⟩
