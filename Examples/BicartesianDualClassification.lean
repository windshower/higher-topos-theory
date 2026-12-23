module

import HigherToposTheory.Chapter3.BicartesianDualClassification
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.PosetNerveFibers

/-!
# Examples for HTT Warning 3.3.2.4 (`BicartesianDualClassification`)

This file exercises the public API of
`HigherToposTheory.Chapter3.BicartesianDualClassification` with three concrete examples:

1. **Positive asymmetric witness (`asymmetricProjection.{0} : Δ[2] ⟶ Δ[1]`)**:
   - `σ₁ : Δ[2] ⟶ Δ[1]` is a biCartesian fibration whose strict fibers are `Δ[0]` (over `0`)
     and `Δ[1]` (over `1`).
   - Along the nondegenerate edge `𝟙 Δ[1]`, its coCartesian pushforward `e_!` and Cartesian
     pullback `e^*` form an adjunction `e_! ⊣ e^*`, yet neither `e_!` nor `e^*` is a categorical
     equivalence.
   - It is literally classified both by a contravariant functor
     `χCart : (Δ[1])↑ ⟶ catInfinity.{0}.op` (`ClassifiesAsCartesian`) and by a covariant functor
     `χCocart : (Δ[1])↑ ⟶ catInfinity.{0}` (`ClassifiesAsCocartesian`), and neither classifying
     edge functor is a categorical equivalence — witnessing HTT Warning 3.3.2.4 that the two
     classifications carry non-equivalent adjoint transitions (`e_! ⊣ e^*`) rather than mutually
     inverse equivalences.
2. **Positive symmetric boundary contrast (`trivialProjection (Δ[1] : SSet.{0})`)**:
   - For the non-Kan, non-discrete quasicategory `C = Δ[1]`, the trivial biCartesian fibration
     `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` admits both literal classifying functors, its transitions `e_!` and
     `e^*` are mutually inverse isomorphisms with `e_! ⊣ e^*`, and both classifying edge functors
     are categorical equivalences.
3. **Negative contrast (`stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]`)**:
   - The vertex inclusion `0 ↪ Δ[1]` is a Cartesian fibration (hence admits a literal
     `ClassifiesAsCartesian` classifying functor), but fails to be a coCartesian fibration, fails
     to be a biCartesian fibration, and admits no `ClassifiesAsCocartesian` classifying functor.
-/

open CategoryTheory CartesianMonoidalCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.BicartesianDualClassification
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-! ### Part 1: Positive asymmetric witness (`asymmetricProjection : Δ[2] ⟶ Δ[1]`) -/

/-- The asymmetric biCartesian fibration `σ₁ : Δ[2] ⟶ Δ[1]` witnesses HTT Warning 3.3.2.4:
it is classified both as a Cartesian fibration (`χCart`) and as a coCartesian fibration
(`χCocart`), its transitions along `𝟙 Δ[1]` form an adjunction `e_! ⊣ e^*`, neither transition
is a categorical equivalence, neither classifying edge functor is a categorical equivalence, and no
morphism between the fibers in either direction is a categorical equivalence. -/
theorem bicartesianDualClassification_asymmetricWitness :
    IsBicartesianFibration asymmetricProjection.{0} ∧
    Nonempty (correspondenceFiber asymmetricProjection.{0} 0 ≅ (Δ[0] : SSet.{0})) ∧
    Nonempty (correspondenceFiber asymmetricProjection.{0} 1 ≅ (Δ[1] : SSet.{0})) ∧
    (∃ (e_shriek : pullback asymmetricProjection.{0} (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
          pullback asymmetricProjection.{0} (edgeEndpointPoint (𝟙 Δ[1]) 1))
       (e_star : pullback asymmetricProjection.{0} (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
          pullback asymmetricProjection.{0} (edgeEndpointPoint (𝟙 Δ[1]) 0)),
      (IntervalCorrespondence.ofEdge asymmetricProjection.{0} (𝟙 Δ[1])).IsAssociatedLeft e_shriek ∧
      (IntervalCorrespondence.ofEdge asymmetricProjection.{0} (𝟙 Δ[1])).IsAssociatedRight e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star ∧
      ¬ SSet.categoricalEquivalences e_shriek ∧
      ¬ SSet.categoricalEquivalences e_star) ∧
    (∃ χCart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0}.op,
      ClassifiesAsCartesian asymmetricProjection.{0} χCart ∧
      ¬ SSet.categoricalEquivalences (cartesianEdgeFunctor χCart (𝟙 Δ[1]))) ∧
    (∃ χCocart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0},
      ClassifiesAsCocartesian asymmetricProjection.{0} χCocart ∧
      ¬ SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart (𝟙 Δ[1]))) ∧
    (∀ f : correspondenceFiber asymmetricProjection.{0} 0 ⟶
        correspondenceFiber asymmetricProjection.{0} 1,
      ¬ SSet.categoricalEquivalences f) ∧
    (∀ g : correspondenceFiber asymmetricProjection.{0} 1 ⟶
        correspondenceFiber asymmetricProjection.{0} 0,
      ¬ SSet.categoricalEquivalences g) := by
  obtain ⟨hBi, hAdj, hCart, hCocart⟩ := asymmetricProjection_dualClassification_nonEquivalence.{0}
  obtain ⟨hNo01, hNo10⟩ := not_exists_categoricalEquivalence_asymmetricFibers.{0}
  exact ⟨hBi, ⟨asymmetricFiberZeroIso.{0}⟩, ⟨asymmetricFiberOneIso.{0}⟩,
    hAdj, hCart, hCocart, hNo01, hNo10⟩

/-! ### Part 2: Positive symmetric boundary contrast (`Δ[1] ⊗ Δ[1] ⟶ Δ[1]`) -/

/-- On the non-Kan, non-discrete quasicategory fiber `Δ[1]`, the trivial biCartesian fibration
`trivialProjection Δ[1] : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sits on the symmetric equivalence boundary:
`e_!` and `e^*` are mutually inverse isomorphisms with `e_! ⊣ e^*`, both literal classifying
functors exist, and both classifying edge functors are categorical equivalences. -/
theorem bicartesianDualClassification_trivialBoundary :
    IsBicartesianFibration (trivialProjection (Δ[1] : SSet.{0})) ∧
    Nonempty (correspondenceFiber (trivialProjection (Δ[1] : SSet.{0})) 0 ≅ (Δ[1] : SSet.{0})) ∧
    Nonempty (correspondenceFiber (trivialProjection (Δ[1] : SSet.{0})) 1 ≅ (Δ[1] : SSet.{0})) ∧
    (∃ (e_shriek : pullback (trivialProjection (Δ[1] : SSet.{0})) (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
          pullback (trivialProjection (Δ[1] : SSet.{0})) (edgeEndpointPoint (𝟙 Δ[1]) 1))
       (e_star : pullback (trivialProjection (Δ[1] : SSet.{0})) (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
          pullback (trivialProjection (Δ[1] : SSet.{0})) (edgeEndpointPoint (𝟙 Δ[1]) 0)),
      (IntervalCorrespondence.ofEdge (trivialProjection (Δ[1] : SSet.{0})) (𝟙 Δ[1])).IsAssociatedLeft
        e_shriek ∧
      (IntervalCorrespondence.ofEdge (trivialProjection (Δ[1] : SSet.{0})) (𝟙 Δ[1])).IsAssociatedRight
        e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star ∧
      e_shriek ≫ e_star = 𝟙 _ ∧
      e_star ≫ e_shriek = 𝟙 _ ∧
      SSet.categoricalEquivalences e_shriek ∧
      SSet.categoricalEquivalences e_star) ∧
    (∃ χCart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0}.op,
      ClassifiesAsCartesian (trivialProjection (Δ[1] : SSet.{0})) χCart ∧
      SSet.categoricalEquivalences (cartesianEdgeFunctor χCart (𝟙 Δ[1]))) ∧
    (∃ χCocart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0},
      ClassifiesAsCocartesian (trivialProjection (Δ[1] : SSet.{0})) χCocart ∧
      SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart (𝟙 Δ[1]))) := by
  obtain ⟨hBi, hAdj, hCart, hCocart⟩ :=
    trivialProjection_dualClassification_equivalence (Δ[1] : SSet.{0})
  exact ⟨hBi, ⟨trivialFiberIso (Δ[1] : SSet.{0}) 0⟩, ⟨trivialFiberIso (Δ[1] : SSet.{0}) 1⟩,
    hAdj, hCart, hCocart⟩

/-! ### Part 3: Negative contrast (`δ₁ : Δ[0] ⟶ Δ[1]`, Cartesian but not coCartesian) -/

private def uliftDeltaOneOrderHom : ULift.{0} (Fin 1) →o ULift.{0} (Fin 2) where
  toFun x := ULift.up ((SimplexCategory.δ (1 : Fin 2)).toOrderHom x.down)
  monotone' _ _ h := (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone h

private theorem stdSimplex_δ_one_eq_nerveMap :
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      (stdSimplex.isoNerve 0).hom ≫
        nerveMap uliftDeltaOneOrderHom.monotone.functor ≫
        (stdSimplex.isoNerve 1).inv := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  rfl

/-- The inclusion `δ₁ : Δ[0] ⟶ Δ[1]` of the initial vertex `0` is a Cartesian fibration
(with fiber `Δ[0]` over `0` and empty fiber over `1`), so it admits a literal
`ClassifiesAsCartesian` classifying functor, yet it fails to be a coCartesian fibration,
fails to be a biCartesian fibration, and admits no `ClassifiesAsCocartesian` classifying functor. -/
theorem bicartesianDualClassification_cartesianNotCocartesian :
    IsCartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ∧
    (∃ χCart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0}.op,
      ClassifiesAsCartesian (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) χCart) ∧
    ¬ IsCocartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ∧
    ¬ IsBicartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ∧
    (∀ χCocart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0},
      ¬ ClassifiesAsCocartesian (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) χCocart) := by
  let p : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hCart : IsCartesianFibration p := by
    have hFib : uliftDeltaOneOrderHom.monotone.functor.IsFibered := by
      apply isFibered_orderHom_of_exists_greatest
      intro ⟨b⟩ ⟨k⟩ hk
      have hk' : k ≤ (SimplexCategory.δ (1 : Fin 2)).toOrderHom b := hk
      refine ⟨⟨b⟩, le_rfl, ?_, fun _ hx _ ↦ hx⟩
      apply congrArg ULift.up
      fin_cases b
      fin_cases k
      · rfl
      · simp [SimplexCategory.δ, Fin.succAbove] at hk'
    change IsCartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
    rw [stdSimplex_δ_one_eq_nerveMap]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp ((isCartesianFibration_nerveMap_iff_isFibered _).2 hFib)
        (isCartesianFibration_of_isIso _))
  have hNotCocart : ¬ IsCocartesianFibration p := by
    intro hCocart
    have hBi : IsBicartesianFibration p := ⟨hCart, hCocart⟩
    obtain ⟨e_shriek, _, _, _, _⟩ := hBi.exists_adjoint_edge_transitions (𝟙 (Δ[1] : SSet.{0}))
    have hPt0 : (𝟙 (Δ[0] : SSet.{0})) ≫ p =
        (𝟙 (Δ[0] : SSet.{0})) ≫ edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 0 := by
      rw [Category.id_comp, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      fin_cases j
      rfl
    let v₀ : (Δ[0] : SSet.{0}) ⟶ pullback p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 0) :=
      pullback.lift (𝟙 _) (𝟙 _) hPt0
    let v₁ : (Δ[0] : SSet.{0}) ⟶ pullback p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1) :=
      v₀ ≫ e_shriek
    have hFst : v₁ ≫ pullback.fst p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hSnd : v₁ ≫ pullback.snd p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hEq : p = edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1 := by
      calc p = 𝟙 _ ≫ p := (Category.id_comp _).symm
        _ = (v₁ ≫ pullback.fst p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1)) ≫ p := by
              rw [hFst]
        _ = (v₁ ≫ pullback.snd p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1)) ≫
              edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1 := by
              rw [Category.assoc, pullback.condition, ← Category.assoc]
        _ = edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1 := by
              rw [hSnd, Category.id_comp]
    have hApp : (0 : Fin 2) = 1 :=
      congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
        stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hEq
    exact absurd hApp (by decide)
  refine ⟨hCart, exists_classifiesAsCartesian_of_interval hCart, hNotCocart,
    fun hBi ↦ hNotCocart hBi.2, fun χ hχ ↦ hNotCocart hχ.isCocartesianFibration⟩

end

end HigherToposTheory.Examples
