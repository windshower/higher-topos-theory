module

import HigherToposTheory.Chapter5.IdempotentCompletion

/-! Narrow public imports for HTT Proposition 5.1.4.2. -/

open HigherToposTheory

example : List Lean.Name :=
  [ ``idempotent_extends_iff_hasColimit,
    ``isIdempotentComplete_presheaves,
    ``printedYonedaRetractObjects,
    ``idempotentCompletion,
    ``printedYonedaToIdempotentCompletion,
    ``printedYonedaToIdempotentCompletion_ι,
    ``printedYonedaToIdempotentCompletion_isFullyFaithful,
    ``printedYonedaToIdempotentCompletion_retractDense,
    ``printedYonedaToIdempotentCompletion_exists_weakRetraction,
    ``isIdempotentComplete_idempotentCompletion,
    ``printedYonedaToIdempotentCompletion_isIdempotentCompletion,
    ``exists_idempotentCompletion]
