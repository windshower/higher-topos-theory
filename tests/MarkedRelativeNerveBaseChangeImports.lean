module

import HigherToposTheory.Chapter3.MarkedRelativeNerveBaseChange

/-! A `module` caller of the marked base-change module gets the pullbacks and left Kan
extensions of marked simplicial sets that it uses from the setting alone. -/

open CategoryTheory Limits
open HigherToposTheory HigherToposTheory.RelativeNerve

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (g : C ⥤ D)

example (F : C ⥤ MarkedSSet.{u}) : g.HasLeftKanExtension F := inferInstance

example : HasPullbacks MarkedSSet.{u} := inferInstance

example : List Lean.Name := [
  ``markedRelativeNerveFunctor_comp_forgetOver,
  ``HigherToposTheory.markedRelativeNerveReindex,
  ``HigherToposTheory.markedRelativeNerveReindex_hom,
  ``HigherToposTheory.markedRelativeNerveReindex_naturality,
  ``HigherToposTheory.isPullback_markedRelativeNerveReindex,
  ``markedRelativeNerveBaseChangeIso,
  ``markedRelativeNerveBaseChangeIso_hom_fst,
  ``markedRelativeNerveBaseChangeIso_hom_snd,
  ``markedLeftAdjointThenExtendAdjunction,
  ``markedPushforwardThenLeftAdjointAdjunction,
  ``markedLeftAdjointBaseChangeIsoOfAdjunction,
  ``conjugateIsoEquiv_markedLeftAdjointBaseChangeIsoOfAdjunction,
  ``unit_markedLeftAdjointBaseChangeIsoOfAdjunction_hom,
  ``markedLeftAdjointBaseChangeIso,
  ``conjugateIsoEquiv_markedLeftAdjointBaseChangeIso]
