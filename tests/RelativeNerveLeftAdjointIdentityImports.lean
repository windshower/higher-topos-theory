module

import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointIdentity

open CategoryTheory
open HigherToposTheory HigherToposTheory.RelativeNerve

universe u

example : List Lean.Name := [
  ``overNerveDiagram,
  ``leftAdjointValueToOverNerve_naturality,
  ``leftAdjointToOverNerveDiagram,
  ``isIso_leftAdjointValueToOverNerve,
  ``isIso_leftAdjointValueToOverNerve_id,
  ``leftAdjointIdentityIso,
  ``leftAdjointIdentityIso_hom,
  ``isIso_leftAdjointToOverNerveDiagram_id,
  ``leftAdjointIdentityIso_hom_app_app_obj,
  ``leftAdjointIdentityIso_inv_app_app]

-- The module import exposes the value of the slice diagram and the components
-- of the comparison.
example {C : Type u} [SmallCategory C] (c : C) :
    (overNerveDiagram C).obj c = nerve (Over c) := rfl

example {C : Type u} [SmallCategory C] (c : C) :
    (leftAdjointIdentityIso (C := C)).hom.app c =
      leftAdjointValueToOverNerve (Over.mk (𝟙 (nerve C))) c := rfl

example {C : Type u} [SmallCategory C] :
    IsIso (leftAdjointToOverNerveDiagram (Over.mk (𝟙 (nerve C)))) := inferInstance
