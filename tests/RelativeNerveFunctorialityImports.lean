module

import HigherToposTheory.Chapter3.RelativeNerveFunctoriality

open CategoryTheory Limits
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``terminalValuesSimplex,
  ``relativeNerveTerminalSection,
  ``relativeNerveIsoOfIsTerminal,
  ``isIso_relativeNerveProjection_const_stdSimplex_zero,
  ``relativeNerveConstPointIso,
  ``relativeNerveConstPointIso_hom,
  ``toConstPoint,
  ``toConstPoint_unique,
  ``relativeNerveMap_comp_constPointIso_hom,
  ``relativeNerveFiberInclusion_naturality,
  ``relativeNerveConstPointFiberIso,
  ``relativeNerveConstPointFiberIso_inv_fst]

-- The module import exposes the section for terminal values and the
-- projection as the forward map.
example {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) (hF : ∀ c, IsTerminal (F.obj c)) :
    relativeNerveTerminalSection F hF ≫ relativeNerveProjection F = 𝟙 (nerve C) := rfl

example {C : Type u} [SmallCategory C] :
    IsIso (relativeNerveProjection ((Functor.const C).obj (Δ[0] : SSet.{u}))) := inferInstance
