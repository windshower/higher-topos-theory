module

import HigherToposTheory

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open HigherToposTheory.DisjointCoproductPullback
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``HasDisjointCoproducts, ``coproduct_square_isPullback_iff, ``coproduct_square_isPullback_iff_of_universal_colimits,
    ``summand_source, ``summand_target, ``upperLeftCorner]

example {X : SSet.{u}} (h : HasDisjointCoproducts X)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (h₀ : IsInitial X (upperLeftCorner s))
    (hs : IsPushoutSquare s) : IsLimitDiagram (cospanConeProductIso.hom ≫ s) :=
  (isPullbackSquare_iff_isLimitDiagram_cospan s).1 (h s h₀ hs)

example :
    rightSide.{u} =
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) :=
  rfl

example :
    bottomSide.{u} =
      CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
  rfl
