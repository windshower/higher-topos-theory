module

public import HigherToposTheory.Chapter5.SaturatedArrowRetracts
public import HigherToposTheory.Chapter5.StronglySaturatedEquivalences

/-!
# Strongly saturated classes and left orthogonal classes are saturated

[HTT Examples 5.5.5.5 and 5.5.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=504).

A strongly saturated class satisfies the pushout, colimit and composition conditions by
definition. It contains the equivalences by Remark 5.5.4.6, whose proof uses an initial object
of `C` and no other colimits.

For a left orthogonal class the four conditions are the clauses of Proposition 5.2.8.6.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u w

namespace LocalEquivalences

/-- **HTT Example 5.5.5.5.** In an ∞-category with an initial object, in particular in any
presentable one, every strongly saturated class is saturated, for the same indexing universe. -/
theorem IsStronglySaturated.isSaturated {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u, w} S)
    (hC : HasInitialObject C) : IsSaturated.{u, w} S where
  colimit := hS.colimit
  equivalence := hS.mem_of_isEquivalenceEdge hC
  comp s := (hS.twoOfThree s).1
  pushout := hS.pushout

end LocalEquivalences

/-- **HTT Example 5.5.5.6.** In an ∞-category with small colimits, the arrows left orthogonal
to an arbitrary class of arrows form a saturated class. -/
theorem isSaturated_leftOrthogonal {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsSaturated.{u, w} (leftOrthogonal S) where
  colimit {K q} hK hq hBase := by
    let : FunctorToTypes.Small.{w} K := hK
    have hv : (simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        simplicialRightConeVertex K := by
      rw [simplicialRightConeVertex, ← Category.id_comp (simplicialRightConePoint.app K),
        SSet.yonedaEquiv_comp]
      exact congrArg ((simplicialRightConePoint.app K).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
    exact hv ▸ mem_leftOrthogonal_of_isColimitDiagram (K := K) (fun r ↦ hC r) hq hBase
  equivalence := mem_leftOrthogonal_of_isEquivalenceEdge
  comp := mem_leftOrthogonal_comp
  pushout := mem_leftOrthogonal_of_isPushout

/-- **HTT Example 5.5.5.6, factorization systems.** The left class of a factorization system on
an ∞-category with small colimits is saturated. -/
theorem IsFactorizationSystem.isSaturated_left {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (h : IsFactorizationSystem SL SR)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) : IsSaturated.{u, w} SL :=
  h.left_eq_leftOrthogonal ▸ isSaturated_leftOrthogonal hC SR

end HigherToposTheory
