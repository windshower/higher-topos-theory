module

import HigherToposTheory.Chapter7.SieveDescentLimits

/-!
Import and exposure check for `HigherToposTheory.Chapter7.SieveDescentLimits` and the two
modules on strict Kan diagrams below it.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.RelativeNerve Opposite

universe u

example : List Lean.Name := [
  ``strictKanCone,
  ``simplicialLeftConeDiagram_strictKanCone,
  ``simplicialLeftConePoint_strictKanCone,
  ``isLimitDiagram_strictKanCone_iff,
  ``isLimitDiagram_strictKanCone_comp_iff,
  ``nerveLeftCone,
  ``simplicialLeftConeDiagram_nerveLeftCone,
  ``simplicialLeftConePoint_nerveLeftCone,
  ``nerveLeftCone_nerveMap,
  ``simplicialLeftConeDiagram_sieveCone,
  ``sieveCone_vertex,
  ``sieveIndexCone_comp,
  ``simplicialLeftConePoint_sieveIndexCone,
  ``simplicialLeftConeDiagram_sieveIndexCone,
  ``sieveCone_edge,
  ``exists_sieveCone_edge,
  ``isLocalAtCoveringSieve_iff_isLimitDiagram,
  ``isSimplicialPresheafSheaf_iff_isLimitDiagram]

-- The arrows of the cone of restrictions are the inequalities `V ≤ U`.
example {B : Type u} [Preorder B] {U : B} {S : Set B} (hU : ∀ V ∈ S, V ≤ U) (V : (S : Type u)ᵒᵖ) :
    (restrictionCone hU).π.app V = (homOfLE (hU V.unop.1 V.unop.2)).op :=
  rfl
