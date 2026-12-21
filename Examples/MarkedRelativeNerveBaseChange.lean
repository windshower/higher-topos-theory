module

import HigherToposTheory.Chapter3.MarkedRelativeNerveBaseChange
import Mathlib.Order.Fin.Basic

/-!
# Examples for HTT Remarks 3.2.5.13 and 3.2.5.14

The reindexed marked relative nerve carries exactly the marking pulled back from the
original marked relative nerve. Along a fully faithful functor, restricting the marked
left adjoint of the composite with `N(g)` recovers the marked left adjoint, as in the
unmarked case.
-/

open CategoryTheory
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

universe u

namespace MarkedRelativeNerveBaseChangeExamples

noncomputable section

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

-- An edge of the reindexed marked relative nerve is marked exactly when its image under
-- reindexing is marked: the second projection lands in a sharply marked nerve.
example (g : C ⥤ D) (F : D ⥤ MarkedSSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ (markedRelativeNerve (g ⋙ F)).obj) :
    e ∈ (markedRelativeNerve (g ⋙ F)).marked ↔
      e ≫ (markedRelativeNerveReindex g F).hom ∈ (markedRelativeNerve F).marked :=
  (MarkedSSet.mem_marked_iff_of_isPullback (isPullback_markedRelativeNerveReindex g F) e).trans
    (and_iff_left (MarkedSSet.mem_sharp_marked _ _))

-- The adjunction of HTT Remark 3.2.5.13 lies over that of Remark 3.2.5.5: after forgetting
-- markings, its unit and counit are the unit and counit on the underlying objects.
example (X : MarkedSSetOver (nerve C)) :
    ((MarkedSSet.forgetOver (nerve C)).map (markedAdjunction.unit.app X)).left =
      (adjunction.unit.app ((MarkedSSet.forgetOver (nerve C)).obj X)).left :=
  rfl

example (F : C ⥤ MarkedSSet.{u}) (c : C) :
    ((markedAdjunction.counit.app F).app c).hom =
      (adjunction.counit.app (F ⋙ MarkedSSet.forget)).app c :=
  rfl

/-- For fully faithful `g`, restricting `F⁺•(D)` of `N(g) ∘ X` along `g` recovers
`F⁺•(C)` of `X`. -/
def markedRestrictPushforwardIso (g : C ⥤ D) [g.Full] [g.Faithful]
    (X : MarkedSSetOver (nerve C)) :
    markedLeftAdjointFunctor.obj X ≅
      g ⋙ markedLeftAdjointFunctor.obj ((Over.map (MarkedSSet.sharp.map (nerveMap g))).obj X) :=
  asIso (g.lanUnit.app (markedLeftAdjointFunctor.obj X)) ≪≫
    Functor.isoWhiskerLeft g ((markedLeftAdjointBaseChangeIso g).app X).symm

/-- The order embedding `[1] ⟶ [2]` that skips the middle vertex. -/
private abbrev skipMiddle : Fin 2 ⥤ Fin 3 :=
  (Fin.succAboveOrderEmb (1 : Fin 3)).monotone.functor

-- The sharply marked identity of `N([1])` over itself.
example : markedLeftAdjointFunctor.obj (MarkedSSetOver.mk (MarkedSSet.sharp.obj (nerve (Fin 2)))
      (𝟙 (nerve (Fin 2)))) ≅
    skipMiddle ⋙ markedLeftAdjointFunctor.obj
      ((Over.map (MarkedSSet.sharp.map (nerveMap skipMiddle))).obj
        (MarkedSSetOver.mk (MarkedSSet.sharp.obj (nerve (Fin 2))) (𝟙 (nerve (Fin 2))))) :=
  markedRestrictPushforwardIso skipMiddle _

end

end MarkedRelativeNerveBaseChangeExamples
