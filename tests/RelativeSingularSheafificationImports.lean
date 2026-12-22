module

import HigherToposTheory.Chapter7.RelativeSingularSheafification

/-!
Import and public-exposure check for `HigherToposTheory.Chapter7.RelativeSingularSheafification`.
-/

namespace HigherToposTheory.Tests

def relativeSingularSheafificationExports : List Lean.Name :=
  [ ``HigherToposTheory.RelativeSingularSheafification.simplicialGeometricWeakEquivalences_of_local_cylinder_lifting,
    ``HigherToposTheory.RelativeSingularSheafification.IsHomotopySheaf,
    ``HigherToposTheory.RelativeSingularSheafification.isSimplicialPresheafSheaf_iff_of_weakEquivalence,
    ``HigherToposTheory.RelativeSingularSheafification.isHomotopySheaf_iff_singReal,
    ``HigherToposTheory.RelativeSingularSheafification.isHomotopySheaf_iff_of_kanValues,
    ``HigherToposTheory.RelativeSingularSheafification.isHomotopySheaf_iff_of_weakEquivalence,
    ``HigherToposTheory.RelativeSingularSheafification.isHomotopySheaf_iff_of_localizationIso,
    ``HigherToposTheory.RelativeSingularSheafification.isWeaklyContractible_bot_of_isHomotopySheaf,
    ``HigherToposTheory.RelativeSingularSheafification.openFσBasis,
    ``HigherToposTheory.RelativeSingularSheafification.isTopologicalBasis_openFσBasis,
    ``HigherToposTheory.RelativeSingularSheafification.inter_mem_openFσBasis,
    ``HigherToposTheory.RelativeSingularSheafification.bot_mem_openFσBasis,
    ``HigherToposTheory.RelativeSingularSheafification.paracompactSpace_openFσBasis,
    ``HigherToposTheory.RelativeSingularSheafification.isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf,
    ``HigherToposTheory.RelativeSingularSheafification.isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_openFσBasis,
    ``HigherToposTheory.RelativeSingularSheafification.isFibrant_spacesOverBase,
    ``HigherToposTheory.RelativeSingularSheafification.isWeakEquivalence_relativeRealization_derivedCounit,
    ``HigherToposTheory.RelativeSingularSheafification.isIso_derivedCounit_relativeRealization,
    ``HigherToposTheory.RelativeSingularSheafification.fullyFaithful_rightDerived_relativeRealization,
    ``HigherToposTheory.RelativeSingularSheafification.mem_essImage_rightDerived_iff_isHomotopySheaf,
    ``HigherToposTheory.RelativeSingularSheafification.relativeRealization_unit_sheafification,
    ``HigherToposTheory.RelativeSingularSheafification.relativeRealization_unit_sheafification_openFσBasis ]

end HigherToposTheory.Tests
