module

public import HigherToposTheory.Chapter6.UniversalColimits
public import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# Universal colimits at a small universe bound

[HTT Lemma 6.1.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=563)
(April 2017, printed p. 545) quantifies over small diagram shapes. The shapes
are represented in the ambient simplicial-set universe `u`, with each degree
small in `w`, as in `classifiedLeftFibrationColimitConditions_tfae`.
For example, `spaces.{w}` lives in `SSet.{w + 1}` and the intended bound is `w`.
Freyd's argument uses a coproduct indexed by all edges of the ambient
quasicategory. For `spaces.{w}` this index is outside the bound, since its
vertices are a retract of its edges and are already too large by
`not_small_spaces`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u w

namespace HigherToposTheory

/-- Pullback functors preserve colimits indexed by simplicial sets whose
degrees are `w`-small. -/
@[expose] def HasSmallUniversalColimits (X : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K], HasUniversalColimitsOfShape K X

/-- HTT Lemma 6.1.3.3. Under pullbacks and colimits of `w`-small shape, the
five global criteria are equivalent. Here pullback existence is expressed by
`isCartesianFibration_arrowTarget_iff_cospanLimits` (HTT 6.1.1.1) and a
colimit is an initial vertex of the undercategory (HTT 1.2.13.4). The four
transformation criteria test colimit reflection on the fat-cone slice, the
join-interval overcategory, the restriction to `K ⋆ {0}`, and the right cone,
respectively. -/
theorem hasSmallUniversalColimits_tfae {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c) :
    List.TFAE
      [ HasSmallUniversalColimits.{u, w} X
      , ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K]
          (α : fatJoin (simplicialRightCone K) (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X),
          IsCartesianTransformation α →
          IsColimitDiagram (fatConeEndpointSlice α 1) →
          IsColimitDiagram (fatConeEndpointSlice α 0)
      , ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K]
          (α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X),
          IsCartesianTransformation α →
          IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 1)) →
          IsColimitDiagram (joinIntervalOvercategoryDiagram (α ≫ arrowEndpoint X 0))
      , ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K]
          (α : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X),
          IsCartesianTransformation α →
          IsColimitDiagram
            (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 1) →
          IsColimitDiagram
            (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ α ≫ arrowEndpoint X 0)
      , ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K]
          (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj X),
          IsCartesianTransformation α →
          IsColimitDiagram (α ≫ arrowEndpoint X 1) →
          IsColimitDiagram (α ≫ arrowEndpoint X 0)
      ] := by
  have pointwise (K : SSet.{u}) [FunctorToTypes.Small.{w} K] :=
    universalColimitsOfShape_tfae hp (hColim K)
  tfae_have 1 ↔ 2 := forall_congr' fun K ↦ forall_congr' fun _ ↦ (pointwise K).out 1 2
  tfae_have 2 ↔ 3 := forall_congr' fun K ↦ forall_congr' fun _ ↦ (pointwise K).out 2 3
  tfae_have 3 ↔ 4 := forall_congr' fun K ↦ forall_congr' fun _ ↦ (pointwise K).out 3 4
  tfae_have 4 ↔ 5 := forall_congr' fun K ↦ forall_congr' fun _ ↦ (pointwise K).out 4 5
  tfae_finish

end HigherToposTheory
