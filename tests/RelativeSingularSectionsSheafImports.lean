module

import HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf

open HigherToposTheory

example : List Lean.Name :=
  [``relativeSingularPresheaf_isProjectivelyFibrant,
   ``RelativeRealization.mappingSpaceIso, ``coveringNerveSliceMappingIso,
   ``relativeSingular_coveringNerveRestriction_apply, ``relativeSingular_coveringNerveRestriction_eq,
   ``sliceMappingPrecomp_projection_hasSimplicialHomotopyInverse,
   ``relativeSingular_coveringNerveRestriction_hasSimplicialHomotopyInverse,
   ``isSimplicialPresheafSheaf_relativeSingular]
