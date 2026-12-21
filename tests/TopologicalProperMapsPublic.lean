module

import HigherToposTheory

open CategoryTheory Limits
open HigherToposTheory.TopologicalProperMaps

universe u

example : List Lean.Name :=
  [``IsUniversallyClosed, ``isUniversallyClosed_iff_isProperMap,
    ``isUniversallyClosed_iff_isClosedMap_and_compact_fibers]

example {X Y Z : TopCat.{u}} (p : X ⟶ Y) (g : Z ⟶ Y) (h : IsUniversallyClosed p) :
    IsClosedMap (pullback.fst g p) :=
  h (pullback.snd g p) g (pullback.fst g p) (IsPullback.of_hasPullback g p)
