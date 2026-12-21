module

import HigherToposTheory

/-! Public Book imports for HTT Lemma 5.5.4.12. -/

open HigherToposTheory.LocalEquivalences

example : List Lean.Name :=
  [ ``undercategoryEdge
  , ``undercategoryEdge_source
  , ``undercategoryOfEdges
  , ``mem_undercategoryOfEdges_vertex
  , ``IsStronglySaturated.undercategory_colimit
  , ``IsStronglySaturated.undercategoryOfEdges_colimit
  , ``IsStronglySaturated.undercategoryOfEdges_colimit_range ]
