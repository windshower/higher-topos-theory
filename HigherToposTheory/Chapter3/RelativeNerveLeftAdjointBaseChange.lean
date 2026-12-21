module

public import HigherToposTheory.Chapter3.RelativeNerveBaseChange
public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Base change for the left adjoint of the relative nerve

[HTT Remark 3.2.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215)
(April 2017, printed p. 197). For a functor `g : C ⥤ D` of small categories, the left
adjoint `F•(D)` applied after composing with `N(g)` agrees with `g!` applied after
`F•(C)`, where `g!` is left Kan extension along `g`.

The square of right adjoints commutes by Remark 3.2.5.7
(`relativeNerveBaseChangeIso`). We take the isomorphism of left adjoints to be its
conjugate (mate) with respect to the composite adjunctions
`F•(C) ⋙ g! ⊣ g^* ⋙ N•(C)` and `N(g)_! ⋙ F•(D) ⊣ N•(D) ⋙ N(g)^*`.
`leftAdjointBaseChangeIsoOfAdjunction` accepts any left adjoint of restriction along
`g`. `leftAdjointBaseChangeIso` uses Mathlib's left Kan extension functor `g.lan`,
whose existence follows from the colimits of simplicial sets indexed by the small
comma categories `CostructuredArrow g d`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (g : C ⥤ D)

/-- The composite adjunction `F•(C) ⋙ L ⊣ g^* ⋙ N•(C)` for a left adjoint `L` of
restriction along `g`. -/
abbrev leftAdjointThenExtendAdjunction {L : (C ⥤ SSet.{u}) ⥤ (D ⥤ SSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D SSet.{u}).obj g) :
    leftAdjointFunctor ⋙ L ⊣
      (Functor.whiskeringLeft C D SSet.{u}).obj g ⋙ relativeNerveFunctor :=
  adjunction.comp adj

/-- The composite adjunction `N(g)_! ⋙ F•(D) ⊣ N•(D) ⋙ N(g)^*`, where `N(g)_!` composes
the structure map with `N(g)` and `N(g)^*` pulls back along `N(g)`. -/
abbrev pushforwardThenLeftAdjointAdjunction :
    Over.map (nerveMap g) ⋙ leftAdjointFunctor (C := D) ⊣
      relativeNerveFunctor ⋙ Over.pullback (nerveMap g) :=
  (Over.mapPullbackAdj (nerveMap g)).comp adjunction

/-- HTT Remark 3.2.5.8 for an arbitrary left adjoint `L` of restriction along `g`: the
conjugate of the base-change isomorphism of Remark 3.2.5.7. -/
def leftAdjointBaseChangeIsoOfAdjunction {L : (C ⥤ SSet.{u}) ⥤ (D ⥤ SSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D SSet.{u}).obj g) :
    Over.map (nerveMap g) ⋙ leftAdjointFunctor (C := D) ≅ leftAdjointFunctor ⋙ L :=
  (conjugateIsoEquiv (leftAdjointThenExtendAdjunction g adj)
    (pushforwardThenLeftAdjointAdjunction g)).symm (relativeNerveBaseChangeIso g)

/-- The isomorphism of left adjoints is conjugate to the base-change isomorphism of right
adjoints. Since conjugation is a bijection, this determines it. -/
theorem conjugateIsoEquiv_leftAdjointBaseChangeIsoOfAdjunction
    {L : (C ⥤ SSet.{u}) ⥤ (D ⥤ SSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D SSet.{u}).obj g) :
    conjugateIsoEquiv (leftAdjointThenExtendAdjunction g adj)
        (pushforwardThenLeftAdjointAdjunction g) (leftAdjointBaseChangeIsoOfAdjunction g adj) =
      relativeNerveBaseChangeIso g :=
  Equiv.apply_symm_apply _ _

/-- The unit description of the conjugate: transposing the component at `X` of the
isomorphism of left adjoints gives the composite of the two units with the base-change
isomorphism of right adjoints. -/
theorem unit_leftAdjointBaseChangeIsoOfAdjunction_hom
    {L : (C ⥤ SSet.{u}) ⥤ (D ⥤ SSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D SSet.{u}).obj g) (X : Over (nerve C)) :
    adjunction.unit.app X ≫
        relativeNerveFunctor.map (adj.unit.app (leftAdjointFunctor.obj X)) ≫
          (relativeNerveBaseChangeIso g).hom.app (L.obj (leftAdjointFunctor.obj X)) =
      (Over.mapPullbackAdj (nerveMap g)).unit.app X ≫
        (Over.pullback (nerveMap g)).map (adjunction.unit.app ((Over.map (nerveMap g)).obj X)) ≫
          (Over.pullback (nerveMap g)).map
            (relativeNerveFunctor.map
              ((leftAdjointBaseChangeIsoOfAdjunction g adj).hom.app X)) := by
  have h := unit_conjugateEquiv_symm (leftAdjointThenExtendAdjunction g adj)
    (pushforwardThenLeftAdjointAdjunction g) (relativeNerveBaseChangeIso g).hom X
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app, Category.assoc] at h
  exact h.trans (Category.assoc _ _ _)

/-- HTT Remark 3.2.5.8: `F•(D)` after composition with `N(g)` is canonically isomorphic to
left Kan extension `g!` after `F•(C)`. -/
def leftAdjointBaseChangeIso :
    Over.map (nerveMap g) ⋙ leftAdjointFunctor (C := D) ≅ leftAdjointFunctor ⋙ g.lan :=
  leftAdjointBaseChangeIsoOfAdjunction g (g.lanAdjunction SSet.{u})

/-- The left Kan extension version is the conjugate of the base-change isomorphism. -/
theorem conjugateIsoEquiv_leftAdjointBaseChangeIso :
    conjugateIsoEquiv (leftAdjointThenExtendAdjunction g (g.lanAdjunction SSet.{u}))
        (pushforwardThenLeftAdjointAdjunction g) (leftAdjointBaseChangeIso g) =
      relativeNerveBaseChangeIso g :=
  conjugateIsoEquiv_leftAdjointBaseChangeIsoOfAdjunction g _

end

end HigherToposTheory.RelativeNerve
