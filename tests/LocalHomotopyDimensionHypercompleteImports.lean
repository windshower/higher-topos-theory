module

import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete

open HigherToposTheory

example : List Lean.Name := [
  ``HasInfinityConnectiveLifts,
  ``ConnectivityAmbient.isNConnective_top_diagonal,
  ``ConnectivityAmbient.isNConnective_top_constantSpheres,
  ``HasInfinityConnectiveLifts.rlp_leftMappingSpace,
  ``HasInfinityConnectiveLifts.of_isColimitDiagram,
  ``GeneratesUnderSmallColimits.isIso_homMk_of_isNConnective_top,
  ``HasHomotopyDimensionLE.hasInfinityConnectiveLifts,
  ``GeneratesUnderSmallColimits.isIso_homMk_of_hasFiniteHomotopyDimension,
  ``IsLocallyOfHomotopyDimensionLE.isIso_homMk_of_isNConnective_top,
  ``IsLocallyOfHomotopyDimensionLE.hypercompletion_eq_top]
