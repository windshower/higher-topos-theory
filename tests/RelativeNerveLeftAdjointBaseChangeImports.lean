module

import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointBaseChange

/-! A `module` caller of the base-change module gets the left Kan extensions it uses
from the setting alone: no `HasLeftKanExtension` instance has to be supplied. -/

open CategoryTheory
open HigherToposTheory.RelativeNerve

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (g : C ⥤ D)

example (F : C ⥤ SSet.{u}) : g.HasLeftKanExtension F := inferInstance

example (F : C ⥤ SSet.{u}) : g.HasPointwiseLeftKanExtension F := inferInstance

example : List Lean.Name := [
  ``leftAdjointThenExtendAdjunction,
  ``pushforwardThenLeftAdjointAdjunction,
  ``leftAdjointBaseChangeIsoOfAdjunction,
  ``conjugateIsoEquiv_leftAdjointBaseChangeIsoOfAdjunction,
  ``unit_leftAdjointBaseChangeIsoOfAdjunction_hom,
  ``leftAdjointBaseChangeIso,
  ``conjugateIsoEquiv_leftAdjointBaseChangeIso]
