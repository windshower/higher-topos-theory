module

import HigherToposTheory.Chapter7.KSheafFilteredColimits

/-!
The module on filtered colimits of `K`-sheaves alone gives its public names, and evaluation of
`K`-sheaves unfolds to evaluation of presheaves. The hypothesis on filtered colimits and the
conclusion can be stated without further imports.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.KSheafLocality MonoidalClosed Opposite SSet
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u v

example : List Lean.Name :=
  [``LeftExactColimit.isKSheaf_colimitConeApex, ``LeftExactColimit.exists_colimitDiagram_kSheaves,
    ``LeftExactColimit.isColimitDiagram_kSheaves_iff,
    ``LeftExactColimit.isFinal_app_of_pointwise_colimitDiagram, ``kSheafEvaluation_app_vertex,
    ``compactVertex_surjective]

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : SSet.{u}}

example (K : CompactSubsets X) :
    kSheafEvaluation C K = (kSheaves X C).ι ≫ evalAtVertex (compactVertex K) C := rfl

-- The value of a colimit of `K`-sheaves at `K` is a colimit of the values at `K`.
example [C.Quasicategory] (hC : HasLeftExactFilteredColimits.{u, v} C) (K : CompactSubsets X)
    {I : SSet.{u}} [FunctorToTypes.Small.{v} I] (hI : IsFiltered I)
    (q : simplicialRightCone I ⟶ (kSheaves X C : SSet.{u})) (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ kSheafEvaluation C K) :=
  (isSmallKappaContinuous_kSheafEvaluation hC K).preserves_colimit hI q hq
