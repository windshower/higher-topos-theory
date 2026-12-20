module

import HigherToposTheory.Chapter5.MappingSimplexAssociatedFunctors
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

open HigherToposTheory CategoryTheory Limits Opposite SSet
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev g : (Δ[0] : SSet.{0}) ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev X := (CartesianIntervalCorrespondence.totalOver g).left
private abbrev p : X ⟶ I := (CartesianIntervalCorrespondence.totalOver g).hom

private abbrev transition (D : (Fin 2)ᵒᵖ ⥤ SSet.{0}) : D.obj (op 1) ⟶ D.obj (op 0) :=
  D.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)).op

private theorem transition_not_equivalence {D : (Fin 2)ᵒᵖ ⥤ SSet.{0}}
    {q : cartesianMappingSimplex D ⟶ X} (h : IsCartesianMappingSimplexQuasiEquivalence D p q) :
    ¬ categoricalEquivalences (transition D) := by
  let e₀ : I ≅ correspondenceFiber p 0 := CartesianIntervalCorrespondence.sourceFiberIso g
  let e₁ : (Δ[0] : SSet.{0}) ≅ correspondenceFiber p 1 := CartesianIntervalCorrespondence.targetFiberIso g
  let a : D.obj (op 0) ⟶ I := h.intervalCorrespondence.source ≫ e₀.inv
  let b : D.obj (op 1) ⟶ (Δ[0] : SSet.{0}) := h.intervalCorrespondence.target ≫ e₁.inv
  have ha : categoricalEquivalences a :=
    categoricalEquivalences.comp_mem _ _ h.intervalCorrespondence.sourceEquivalence
      (categoricalEquivalences.of_isIso e₀.inv)
  have hb : categoricalEquivalences b :=
    categoricalEquivalences.comp_mem _ _ h.intervalCorrespondence.targetEquivalence
      (categoricalEquivalences.of_isIso e₁.inv)
  intro ht
  have eq : (transition D ≫ a) ≫ stdSimplex.isTerminalObj₀.from I = b :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have he := categoricalEquivalences.of_precomp (transition D ≫ a) (stdSimplex.isTerminalObj₀.from I)
    (categoricalEquivalences.comp_mem _ _ ht ha) (eq.symm ▸ hb)
  exact SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 he)

-- The actual fibers of this correspondence are the walking arrow and a point.
-- The transition along the nondegenerate edge is right-associated and fails
-- to be a categorical equivalence.
example :
    ∃ (D : (Fin 2)ᵒᵖ ⥤ SSet.{0}) (q : cartesianMappingSimplex D ⟶ X)
      (h : IsCartesianMappingSimplexQuasiEquivalence D p q),
      (h.edgeCorrespondence (𝟙 ⦋1⦌)).IsAssociatedRight (transition D) ∧
        ¬ categoricalEquivalences (transition D) := by
  obtain ⟨D, q, h⟩ := exists_cartesianMappingSimplexQuasiEquivalence
    (CartesianIntervalCorrespondence.isCartesianFibration_totalOver g)
  exact ⟨D, q, h, h.edgeCorrespondence_isAssociatedRight (𝟙 _), transition_not_equivalence h⟩
