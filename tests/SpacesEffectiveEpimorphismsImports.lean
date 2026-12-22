module

import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

open CategoryTheory SSet
open scoped Simplicial

section PublicApiCheck

example : List Lean.Name :=
  [ ``HigherToposTheory.spacesHom
  , ``HigherToposTheory.spacesHom_spacesEdge
  , ``HigherToposTheory.spacesEdge_spacesHom
  , ``HigherToposTheory.mapπ₀_spacesHom_comp
  , ``HigherToposTheory.spacesπ₀
  , ``HigherToposTheory.spacesπ₀_obj
  , ``HigherToposTheory.spacesπ₀_map_homMk
  , ``HigherToposTheory.spacesπ₀_map_spacesEdge
  , ``HigherToposTheory.exists_isCechNerveOf_spaces
  , ``HigherToposTheory.componentSubcomplex
  , ``HigherToposTheory.componentSubcomplex_fibration
  , ``HigherToposTheory.componentSubcomplex_kanComplex
  , ``HigherToposTheory.isTruncatedKanMap_neg_one_componentSubcomplex_ι
  , ``HigherToposTheory.isTruncatedKanMap_neg_two_of_neg_one_of_surjective_mapπ₀
  , ``HigherToposTheory.isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀
  , ``HigherToposTheory.isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ ]

end PublicApiCheck
