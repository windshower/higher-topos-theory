module

import HigherToposTheory.Chapter3.MarkingEnlargement
import HigherToposTheory.Chapter3.MaximalMarkingHomotopyLocalization
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace HigherToposTheory.Examples.MaximalMarkingHomotopyLocalization

private abbrev I : SSet.{0} := Δ[1]
private abbrev point : SSet.{0} := Δ[0]

private abbrev markWalkingEdge : overPoint (flat.obj I) ⟶ overPoint (sharp.obj I) :=
  (sharpOverAdjunction point).unit.app (overPoint (flat.obj I))

private theorem markWalkingEdge_eq_markingInclusion :
    markWalkingEdge =
      markingInclusionOverPoint I (flat.obj I).const_mem (fun _ _ ↦ Set.mem_univ _) := by
  apply Over.OverMorphism.ext
  apply MarkedSSet.hom_ext
  rfl

private theorem idEdge_eq_const (x : I _⦋0⦌) :
    (Edge.id x).edge = SSet.yonedaEquiv (SSet.const (X := I) x) := by
  rw [Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

/-- The original maximal-marking unit on the walking edge is a cofibration
over the point and belongs strictly to the enlarged weak-equivalence class. -/
example : markWalkingEdge.left.hom = 𝟙 I ∧
    cofibrationsOver point markWalkingEdge ∧
    maximalMarkingEquivalences point markWalkingEdge ∧
    ¬ IsCartesianEquivalence markWalkingEdge := by
  have hc : cofibrationsOver point markWalkingEdge :=
    (cofibrations_iff _).2 (show Mono (𝟙 I) from inferInstance)
  refine ⟨rfl, hc, maximalMarkingEquivalences_sharpOverAdjunction_unit _, fun hi ↦ ?_⟩
  rw [markWalkingEdge_eq_markingInclusion] at hc hi
  have : I.Quasicategory := quasicategory_stdSimplex 1
  have h := (markingInclusionOverPoint_trivialCofibration_iff I
    (flat.obj I).const_mem (fun _ _ ↦ Set.mem_univ _)).1 ⟨hc, hi⟩
  have hdeg (e : I ⟶ I) (he : e ∈ (flat.obj I).marked) :
      IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (e ≫ 𝟙 I)))) := by
    obtain ⟨x, rfl⟩ := he
    rw [Category.comp_id]
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      ⟨(Edge.InvStruct.invStructId x).ofEq (idEdge_eq_const x)⟩
  have hForward := h I (𝟙 I) hdeg (𝟙 I) (Set.mem_univ _)
  rw [Category.comp_id] at hForward
  let := hForward
  have hBack := le_of_hom_homotopyCategory_stdSimplex
    (inv (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (𝟙 I)))))
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hBack

end HigherToposTheory.Examples.MaximalMarkingHomotopyLocalization
