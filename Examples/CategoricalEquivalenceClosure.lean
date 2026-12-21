import HigherToposTheory.Chapter2.InitialFinalObjects

/-!
Witnesses for the closure properties of the categorical equivalences of HTT Definition 1.1.5.14
and for HTT Lemma 2.2.5.2.

* Inner horn inclusions are categorical equivalences, and so are their composites with the
  units of quasicategory replacement.
* The inclusion `Λ[2, 1] ⟶ Δ[2]` induces a categorical equivalence of quasicategory
  replacements.
* Negative example: the inclusion of the vertex `0` into `Δ[1]` is not a categorical
  equivalence. Every arrow of the homotopy category of a standard simplex goes up in the
  vertex order, so `1` is not isomorphic to `0` there and lies outside the essential image.
  By two-out-of-three, `Δ[1] ⟶ Δ[0]` is not a categorical equivalence either.

The example of HTT Remark 2.2.5.3, that the Joyal model structure is not right proper, is
proved in `HigherToposTheory.Chapter2.JoyalNotRightProper` and exercised in
`Examples/JoyalNotRightProper.lean`.
-/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace CategoricalEquivalenceClosureTests

/-! ### Lemma 2.2.5.2 and two-out-of-three -/

theorem horn_three_one : SimplicialMap.IsCategoricalEquivalence
    (Λ[3, 1].ι : (Λ[3, 1] : SSet.{u}) ⟶ Δ[3]) :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide))

example : SimplicialMap.IsCategoricalEquivalence
    ((Λ[3, 1].ι : (Λ[3, 1] : SSet.{u}) ⟶ Δ[3]) ≫ SSet.quasicategoryReplacementUnit.app Δ[3]) :=
  horn_three_one.comp (SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit _)

-- Cancelling the horn inclusion recovers the replacement unit of `Δ[3]`.
example : SimplicialMap.IsCategoricalEquivalence
    (SSet.quasicategoryReplacementUnit.app (Δ[3] : SSet.{u})) :=
  horn_three_one.of_precomp (horn_three_one.comp
    (SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit _))

-- Cancelling the replacement unit recovers the horn inclusion.
example : SimplicialMap.IsCategoricalEquivalence
    (Λ[3, 1].ι : (Λ[3, 1] : SSet.{u}) ⟶ Δ[3]) :=
  (SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit _).of_postcomp
    (horn_three_one.comp
      (SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit _))

example (n : ℕ) (e : (Δ[n] : SSet.{u}) ≅ Δ[n]) : SimplicialMap.IsCategoricalEquivalence e.hom :=
  SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom

/-! ### Quasicategory replacement -/

example : SimplicialMap.IsCategoricalEquivalence
    (SSet.quasicategoryReplacement.map (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2])) :=
  (SimplicialMap.isCategoricalEquivalence_iff_quasicategoryReplacement_map _).1
    SimplicialMap.isCategoricalEquivalence_horn_two_one

/-! ### A map that is not a categorical equivalence -/

-- The inclusion of the vertex `0` into `Δ[1]` is not a categorical equivalence.
example : ¬ SimplicialMap.IsCategoricalEquivalence (SSet.stdSimplex.{u}.δ (1 : Fin 2)) :=
  SimplicialMap.not_isCategoricalEquivalence_stdSimplex_δ_one

-- Nor is `Δ[1] ⟶ Δ[0]`, by two-out-of-three.
example : ¬ SimplicialMap.IsCategoricalEquivalence
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint

end CategoricalEquivalenceClosureTests
