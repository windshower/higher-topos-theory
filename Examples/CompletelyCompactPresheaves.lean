module

import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.TopologicalNerveCounit
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
The literal presheaf represented by zero in the walking arrow is
nonconstant. Its value at zero contains the identity, and its value at
one has no vertices. Complete compactness produces a retraction through
an actual vertex of the original density slice.
-/

open CategoryTheory EnrichedCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CompletelyCompactPresheavesExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev zero : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev one : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev X := printedYonedaVertex zero

private theorem reverseHom_empty :
    IsEmpty ((printedYonedaObject one ⟶[SSet.{0}] printedYonedaObject zero) _⦋0⦌) := by
  constructor
  intro m
  let : ((𝟭 SSet).obj I).Quasicategory := quasicategory_stdSimplex 1
  let : ((topologicalCoherentRealization ⋙ topologicalNerveFunctor).obj I).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{0} (realizationSingularCategory I)) _ _
      (singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj I))
  let F := topologicalCoherentRealizationAdjunction.unit.app I
  let b := (coherentNerveEdgeEquiv (printedYonedaObject one) (printedYonedaObject zero)).symm m
  have h₀ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ b.val) = F.app (op ⦋0⦌) one :=
    (coherentNerveVertexEquiv _).injective (b.property.1.trans (printedYonedaObject_unit one).symm)
  have h₁ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ b.val) = F.app (op ⦋0⦌) zero :=
    (coherentNerveVertexEquiv _).injective (b.property.2.trans (printedYonedaObject_unit zero).symm)
  let e := Edge.mk (SSet.yonedaEquiv b.val)
    ((stdSimplex.yonedaEquiv_δ_comp b.val 1).symm.trans h₀)
    ((stdSimplex.yonedaEquiv_δ_comp b.val 0).symm.trans h₁)
  let : (mapHomotopyCategory F).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence I).categoricalEquivalences
  let f : HomotopyCategory.mk one ⟶ HomotopyCategory.mk zero :=
    (mapHomotopyCategory F).preimage (HomotopyCategory.homMk e)
  obtain ⟨(g : I.Edge one zero), _⟩ := exists_edge_of_homotopyCategory_hom f
  have hsrc : g.edge 0 = 1 := congrArg (fun v : I _⦋0⦌ ↦ v 0) g.src_eq
  have htgt : g.edge 1 = 0 := congrArg (fun v : I _⦋0⦌ ↦ v 0) g.tgt_eq
  have hle := stdSimplex.monotone_apply g.edge (show (0 : Fin 2) ≤ 1 by decide)
  change g.edge 0 ≤ g.edge 1 at hle
  rw [hsrc, htgt] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

private theorem values_ne :
    (printedYonedaPresheaf zero).app (op ⦋0⦌) (printedYonedaEvaluationVertex zero) ≠
      (printedYonedaPresheaf zero).app (op ⦋0⦌) (printedYonedaEvaluationVertex one) := by
  intro h
  have he := congrArg (fun v ↦ (spaces.vertexEquiv v).obj) h
  rw [printedYonedaPresheaf_vertex, printedYonedaPresheaf_vertex] at he
  let idVertex := SSet.unitHomEquiv _ (eId SSet.{0} (printedYonedaObject zero))
  exact reverseHom_empty.false (he ▸ idVertex)

/-- This uses the original nonconstant presheaf and retains the specified
density leg in the actual retract triangle. -/
example :
    ((printedYonedaPresheaf zero).app (op ⦋0⦌) (printedYonedaEvaluationVertex zero) ≠
      (printedYonedaPresheaf zero).app (op ⦋0⦌) (printedYonedaEvaluationVertex one)) ∧
    ∃ (k : (printedYonedaDensityIndex I X) _⦋0⦌)
      (i : (printedPresheaves I).Edge X (printedYonedaVertex (printedYonedaDensityVertex k))),
        Nonempty (Edge.CompStruct i (printedYonedaDensityLeg k) (Edge.id X)) :=
  ⟨values_ne, IsCompletelyCompact.exists_printedYonedaDensity_retractTriangle
    (isCompletelyCompact_printedYonedaVertex zero)⟩

end

end CompletelyCompactPresheavesExamples
