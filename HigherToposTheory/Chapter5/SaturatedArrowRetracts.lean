module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.FactorizationSystems

import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import HigherToposTheory.Chapter4.StrongRetractionColimit

/-!
# Retracts of saturated arrows

[HTT Remark 5.5.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=504)
follows by exhibiting a retract in the arrow quasicategory as a colimit
of a diagram on the single original larger arrow. The indexing shape is
the walking idempotent, with smallness independent of the ambient universe.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u w

/-- **HTT Definition 5.5.5.1.** A saturated class contains the equivalences
and is closed under composition, pushout and small colimits in the actual
arrow quasicategory. The universe of indexing shapes is independent. -/
structure IsSaturated {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop where
  colimit {K : SSet.{u}} {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C} :
    FunctorToTypes.Small.{w} K → IsColimitDiagram q →
    (∀ x : K _⦋0⦌, edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) →
    edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S
  equivalence {f : (Δ[1] : SSet.{u}) ⟶ C} : IsEquivalenceEdge f → f ∈ S
  comp (s : (Δ[2] : SSet.{u}) ⟶ C) :
    stdSimplex.δ 2 ≫ s ∈ S → stdSimplex.δ 0 ≫ s ∈ S → stdSimplex.δ 1 ≫ s ∈ S
  pushout {s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} :
    IsColimitDiagram (arrowCoherentPushoutSquare s) →
    edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ S →
    edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∈ S

private theorem smallIdem : FunctorToTypes.Small.{w} Idem.{u} := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{w} (ComposableArrows WalkingIdempotent.{u} n)
    apply small_of_injective.{w} (f := fun (x : ComposableArrows WalkingIdempotent.{u} n)
        (i j : Fin (n + 1)) (h : i ≤ j) ↦
      ((x.map (homOfLE h) : ULift.{u} WalkingIdempotentEnd)).down)
    intro x y h
    refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro i j f
    have hf : homOfLE (leOfHom f) = f := Subsingleton.elim _ _
    apply heq_of_eq
    exact ULift.ext (by simpa only [hf] using congrFun (congrFun (congrFun h i) j) (leOfHom f))

/-- **HTT Remark 5.5.5.3.** A saturated class is closed under retracts in
the homotopy category of the arrow quasicategory. -/
theorem IsSaturated.of_retract {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (hRetract : IsEdgeRetract f g) (hg : g ∈ S) :
    f ∈ S := by
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  let : A.Quasicategory := quasicategory_ihom _ C
  obtain ⟨R⟩ := hRetract
  obtain ⟨r, hy, hx, _, _⟩ := exists_weakRetractionDiagram_of_retract R
  obtain ⟨s, hs⟩ := exists_strongRetractionDiagram_extending r
  let q : simplicialRightCone Idem.{u} ⟶ A := strongRetractionCone ≫ s
  have hqX : ∀ z : Idem.{u} _⦋0⦌,
      (simplicialRightConeDiagram.app Idem ≫ q).app (op ⦋0⦌) z = arrowVertex g := by
    intro z
    have hz : z = nerveVertex (SingleObj.star (ULift.{u} WalkingIdempotentEnd)) :=
      ComposableArrows.ext₀ (Subsingleton.elim _ _)
    subst z
    change (simplicialJoinInl Idem Δ[0] ≫ strongRetractionCone ≫ s).app (op ⦋0⦌) _ = _
    rw [strongRetractionCone_inl_assoc]
    change (Ret.{u}.ι ≫ s).app (op ⦋0⦌) ⟨nerveVertex WalkingRetract.X, nerveVertex_X_mem_ret⟩ = _
    rw [hs]
    exact hx
  have hqY : q.app (op ⦋0⦌) (simplicialRightConeVertex Idem) = arrowVertex f := by
    unfold simplicialRightConeVertex
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (simplicialJoinInr Idem Δ[0] ≫ strongRetractionCone ≫ s) = _
    rw [strongRetractionCone_inr_assoc, SSet.yonedaEquiv_comp]
    change (Ret.{u}.ι ≫ s).app (op ⦋0⦌) ⟨nerveVertex WalkingRetract.Y, nerveVertex_Y_mem_ret⟩ = _
    rw [hs]
    exact hy
  have h := hS.colimit (q := q) smallIdem (isColimitDiagram_strongRetractionCone s) (by
    intro z
    rw [hqX z, edgeOfArrowVertex_arrowVertex]
    exact hg)
  rwa [hqY, edgeOfArrowVertex_arrowVertex] at h

end HigherToposTheory
