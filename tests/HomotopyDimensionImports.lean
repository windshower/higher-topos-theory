module

import HigherToposTheory.Chapter7.HomotopyDimension

open HigherToposTheory

example : List Lean.Name := [
  ``HasHomotopyDimensionLE,
  ``HasFiniteHomotopyDimension,
  ``isNConnective_bot,
  ``hasHomotopyDimensionLE_bot_iff,
  ``hasHomotopyDimensionLE_bot_of_isCategoricalEquivalence,
  ``hasHomotopyDimensionLE_bot_iff_isCategoricalEquivalence]
