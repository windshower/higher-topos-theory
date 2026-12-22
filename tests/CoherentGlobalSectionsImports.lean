module

import HigherToposTheory.Chapter7.CoherentGlobalSections

/-!
The module on global sections of a coherent space alone gives its public names, and `Γ` unfolds to
the evaluation of sheaves at the whole space. The smallness of the compact open subsets of a small
space is found by instance search.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``HigherToposTheory.IsKappaFiltered.isCompactOpenSheaf_colimitConeApex,
    ``HigherToposTheory.IsKappaFiltered.exists_colimitDiagram_sheavesOfSpace,
    ``HigherToposTheory.IsKappaFiltered.isColimitDiagram_sheavesOfSpace_iff,
    ``HigherToposTheory.isSmallKappaContinuous_sheafEvaluation,
    ``HigherToposTheory.sheafGlobalSections_app_vertex,
    ``HigherToposTheory.isSmallKappaContinuous_sheafGlobalSections,
    ``HigherToposTheory.isSmallKappaContinuous_sheafGlobalSections_ulift]

example {X : Type u} [TopologicalSpace X] (C : SSet.{u}) :
    sheafGlobalSections X C = sheafEvaluation C ⊤ := rfl

example (X : Type u) [TopologicalSpace X] : Small.{u} (CompactOpen (ULift.{u + 1} X)) :=
  inferInstance
