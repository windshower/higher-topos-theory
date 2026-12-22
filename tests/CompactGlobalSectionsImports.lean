module

import HigherToposTheory.Chapter7.CompactGlobalSections

/-!
The module on global sections of a compact Hausdorff space alone gives its public names. Local
compactness of a compact Hausdorff space, and the smallness of a lifted space, are found by instance
search.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.CompactOrOpen SSet TopologicalSpace

universe u v

example : List Lean.Name :=
  [``isSmallKappaContinuous_sheafEvaluation_of_isCompact, ``restriction_evalAtVertex,
    ``iU_app_vertex, ``iK_app_vertex, ``isSmallKappaContinuous_sheafGlobalSections_of_t2Space_ulift]

-- The statement about `Γ` for the general target, on a small compact Hausdorff space.
example (X : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X] {C : SSet.{max u v}}
    [C.Quasicategory] (hC : FunctorFilteredColimits.HasLeftExactFilteredColimits.{max u v, v} C)
    (hLim : AdmitsSmallLimits.{max u v, v} C) :
    IsSmallKappaContinuous.{max u v, 0, v} (sheafGlobalSections (ULift.{u} X) C)
      Cardinal.aleph0 :=
  isSmallKappaContinuous_sheafEvaluation_of_isCompact hC hLim isCompact_univ
