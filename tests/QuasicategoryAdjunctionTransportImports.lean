module

import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction

/-! The endpoint transport of adjunctions moved to a light module. Importers of the left Kan
extension adjunction module still see it. -/

open HigherToposTheory

example : List Lean.Name :=
  [``IsQuasicategoryLeftAdjoint.of_endpointIso, ``isQuasicategoryLeftAdjoint_of_op]
