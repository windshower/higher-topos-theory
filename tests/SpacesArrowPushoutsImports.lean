module

import HigherToposTheory.Chapter6.SpacesArrowPushouts

open HigherToposTheory

example : List Lean.Name :=
  [``SpaceArrowSquare, ``IsPushoutSquare, ``OriginalArrowSquare.Cartesian,
    ``OriginalArrowSquare.horizontal, ``OriginalArrowSquare.vertical, ``originalArrowPushout,
    ``exists_originalArrowPushoutModel, ``PointedFamilyComparison.apex_arrow,
    ``PointedFamilyComparison.cartesian_iff_model,
    ``originalArrowCartesian_iff_isKanHomotopyCartesian]
