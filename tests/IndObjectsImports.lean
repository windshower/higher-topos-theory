module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``printedPresheafRightFibration,
    ``rightFibrations_printedPresheafRightFibration,
    ``printedPresheafRightFibration_ambientIso,
    ``printedPresheafRightFibration_degreewiseSmall,
    ``IsIndObject,
    ``indObjects,
    ``mem_indObjects_obj_zero,
    ``LeftFibrationCovariantZigzag.isKappaFiltered_op_iff,
    ``isIndObject_colimitApex,
    ``mem_indObjects_colimitApex]
