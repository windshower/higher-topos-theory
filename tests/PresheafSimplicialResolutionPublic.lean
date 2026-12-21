module

import HigherToposTheory

open HigherToposTheory.PresheafSimplicialResolution

example : List Lean.Name :=
  [``Resolution, ``Resolution.isColimit, ``Resolution.degreeCoproduct, ``IsSmallYonedaCoproduct,
    ``degreeFiber_obj_left, ``isCofinal_degreeFiber, ``exists_printedPresheaf_simplicialResolution]
