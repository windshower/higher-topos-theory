module

import HigherToposTheory

/-! The base change of effective epimorphisms (HTT Remark 6.2.3.8), their preservation by left
exact left adjoints (HTT Remark 6.2.3.6) and the cube lemma resolve through the Book root. A public
caller combines the square form with Proposition 6.2.3.7(1): a base change of an equivalence is an
effective epimorphism. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherToposTheory
open scoped Simplicial

universe u

example {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    {x t x' s : C _⦋0⦌} {f : SSet.Edge x t} {f' : SSet.Edge x' s}
    (hσf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ σ =
      SSet.yonedaEquiv.symm f.edge)
    (hσf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ σ =
      SSet.yonedaEquiv.symm f'.edge)
    (hf : IsIso (SSet.HomotopyCategory.homMk f)) : IsEffectiveEpimorphism f' :=
  (isEffectiveEpimorphism_of_isIso f hf).baseChange_of_isPullbackSquare hU hColim hσ hσf hσf'

example : List Lean.Name :=
  [``IsCartesianTransformation.precomp, ``isPullbackSquare_source_of_isCartesianTransformation,
    ``isPullbackSquare_source_of_isCartesianEdge_sides,
    ``isLimitDiagram_source_of_isCartesianTransformation,
    ``isCechNerve_source_of_isCartesianTransformation,
    ``IsEffectiveEpimorphism.baseChange_of_isCartesianEdge,
    ``IsEffectiveEpimorphism.baseChange_of_isPullbackSquare,
    ``IsQuasicategoryLeftAdjoint.isEffectiveEpimorphism_map_of_isLeftExactAt,
    ``IsQuasicategoryLeftAdjoint.isEffectiveEpimorphism_map]
