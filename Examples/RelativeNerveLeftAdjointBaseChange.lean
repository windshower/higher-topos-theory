module

import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointBaseChange
import Mathlib.Order.Fin.Basic

/-!
# Examples for HTT Remark 3.2.5.8

Along a fully faithful functor `g`, the unit `F ⟶ g^* g! F` of left Kan extension is
invertible. Combined with the base-change isomorphism of left adjoints, restricting
`F•(D)` of the composite with `N(g)` back along `g` recovers `F•(C)`. The order
embedding `[1] ⟶ [2]` that skips the middle vertex is such a functor.
-/

open CategoryTheory
open HigherToposTheory HigherToposTheory.RelativeNerve

universe u

namespace RelativeNerveLeftAdjointBaseChangeExamples

noncomputable section

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- For fully faithful `g`, restricting `F•(D)` of `N(g) ∘ X` along `g` recovers `F•(C)`
of `X`. -/
def restrictPushforwardIso (g : C ⥤ D) [g.Full] [g.Faithful] (X : Over (nerve C)) :
    leftAdjointFunctor.obj X ≅ g ⋙ leftAdjointFunctor.obj ((Over.map (nerveMap g)).obj X) :=
  asIso (g.lanUnit.app (leftAdjointFunctor.obj X)) ≪≫
    Functor.isoWhiskerLeft g ((leftAdjointBaseChangeIso g).app X).symm

/-- The order embedding `[1] ⟶ [2]` that skips the middle vertex. -/
private abbrev skipMiddle : Fin 2 ⥤ Fin 3 :=
  (Fin.succAboveOrderEmb (1 : Fin 3)).monotone.functor

example : skipMiddle.Full := inferInstance

example : skipMiddle.Faithful := inferInstance

-- The identity of `N([1])`, regarded as an object over `N([1])`, has the same free
-- diagram as the restriction of the free diagram of `N([1]) ⟶ N([2])`.
example : leftAdjointFunctor.obj (Over.mk (𝟙 (nerve (Fin 2)))) ≅
    skipMiddle ⋙ leftAdjointFunctor.obj
      ((Over.map (nerveMap skipMiddle)).obj (Over.mk (𝟙 (nerve (Fin 2))))) :=
  restrictPushforwardIso skipMiddle _

end

end RelativeNerveLeftAdjointBaseChangeExamples
