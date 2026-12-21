module

import HigherToposTheory

open HigherToposTheory.EnrichedModel.WalkingRightModule

example : List Lean.Name :=
  [``enrichedProjectiveCofibration_walkingAttachmentUnit,
   ``enrichedProjectiveCofibration_walkingAttachmentAdjunctionUnit,
   ``enrichedRepresentableUnitHomEquiv_apply, ``enrichedRepresentableUnit_component]
