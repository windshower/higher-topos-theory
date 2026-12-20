module

import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open HigherToposTheory.IntervalCorrespondence
open scoped Simplicial

noncomputable section

private abbrev C : SSet.{0} := Δ[1]
private abbrev D : SSet.{0} := Δ[2]
private abbrev E : SSet.{0} := Δ[3]
private abbrev B : SSet.{0} := Δ[2]
private abbrev p : E ⊗ B ⟶ B := snd _ _
private abbrev f : C ⟶ D := stdSimplex.δ (0 : Fin 3)
private abbrev g : D ⟶ E := stdSimplex.δ (1 : Fin 4)

private abbrev diagram {Z : SSet.{0}} (h : Z ⟶ E) (i : Fin 3) : Z ⟶ E ⊗ B :=
  lift h (SSet.const (stdSimplex.obj₀Equiv.symm i))

private abbrev shortCylinder {Z : SSet.{0}} (h : Z ⟶ E) (i : Fin 3) : Z ⊗ Δ[1] ⟶ E ⊗ B :=
  lift (fst Z Δ[1] ≫ h) (snd Z Δ[1] ≫ stdSimplex.δ i)

private theorem diagram_face {Z : SSet.{0}} (h : Z ⟶ E) (i : Fin 3) (j : Fin 2) :
    intervalFace Z j ≫ shortCylinder h i = diagram h (i.succAbove j) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [shortCylinder, diagram, intervalFace, Category.assoc, lift_fst, lift_fst_assoc,
      Category.id_comp]
  · simp only [shortCylinder, diagram, intervalFace, Category.assoc, lift_snd, lift_snd_assoc,
      SSet.const_comp]
    congr 1

private theorem productPullback :
    IsPullback (fst E B) p (stdSimplex.isTerminalObj₀.from E) (stdSimplex.isTerminalObj₀.from B) :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct E B) stdSimplex.isTerminalObj₀

private theorem product_cocartesian : IsCocartesianFibration p := by
  apply (isCocartesianFibration_iff_shared _).2
  exact LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback productPullback
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal
      (stdSimplex.isTerminalObj₀.from E) stdSimplex.isTerminalObj₀)

private theorem shortCocartesian {Z : SSet.{0}} (h : Z ⟶ E) (i : Fin 3) (x : Z _⦋0⦌) :
    IsCocartesianEdge p (intervalEdge x ≫ shortCylinder h i) := by
  let q := stdSimplex.isTerminalObj₀.from E
  let : InnerFibration q := (innerFibration_iff _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal q stdSimplex.isTerminalObj₀).1
  apply (isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback productPullback
  simp only [shortCylinder, intervalEdge, Category.assoc, lift_fst, lift_fst_assoc, SSet.const_comp]
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const q _

-- The two nonidentity inclusions into the nonterminal fiber compose over the
-- two nondegenerate short base edges, with the original composite diagram
-- at the long edge's target.
example : ∃ H : C ⊗ Δ[1] ⟶ E ⊗ B,
    H ≫ p = snd C Δ[1] ≫ stdSimplex.δ (1 : Fin 3) ∧
    intervalFace C 0 ≫ H = diagram (f ≫ g) 0 ∧
    intervalFace C 1 ≫ H = (f ≫ g) ≫ diagram (𝟙 E) 2 ∧
    ∀ x, IsCocartesianEdge p (intervalEdge x ≫ H) := by
  let : InnerFibration p := (innerFibration_iff _).2 ((isCocartesianFibration_iff_shared _).1 product_cocartesian).1
  have hf1 : intervalFace C 1 ≫ shortCylinder (f ≫ g) 2 = f ≫ diagram g 1 := by
    rw [diagram_face]
    change diagram (f ≫ g) 1 = _
    rw [diagram, diagram, comp_lift, SSet.comp_const]
  have hg1 : intervalFace D 1 ≫ shortCylinder g 0 = g ≫ diagram (𝟙 E) 2 := by
    rw [diagram_face]
    change diagram g 2 = _
    rw [diagram, diagram, comp_lift, Category.comp_id, SSet.comp_const]
  simpa only [Category.comp_id] using
    exists_cocartesianCylinder_of_composable p (𝟙 B) (diagram (f ≫ g) 0) (diagram g 1) (diagram (𝟙 E) 2)
      f g (shortCylinder (f ≫ g) 2) (shortCylinder g 0)
      (by rw [shortCylinder, p, lift_snd, Category.comp_id])
      (by rw [shortCylinder, p, lift_snd, Category.comp_id])
      (diagram_face _ 2 0) hf1 (diagram_face _ 0 0) hg1
      (shortCocartesian _ _) (shortCocartesian _ _)
