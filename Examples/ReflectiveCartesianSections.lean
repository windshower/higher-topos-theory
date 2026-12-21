module

import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.ReflectiveCartesianSections

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.CartesianSectionMappingSpaces
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpace)
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev unit : I ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from I
private abbrev projection : I ⊗ I ⟶ I := snd _ _
private abbrev zero : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev one : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem productPullback : IsPullback (fst I I) projection unit unit :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct I I) stdSimplex.isTerminalObj₀

private theorem projectionCartesian : IsCartesianFibration projection :=
  isCartesianFibration_of_isPullback productPullback (MarkedSSet.isCartesianFibration_toPoint I)

private def source : (sectionSpace projection (𝟙 I)) _⦋0⦌ :=
  (strictSectionVertexEquiv projection (𝟙 I)).symm ⟨lift (𝟙 I) (𝟙 I), lift_snd _ _⟩

private def test : (sectionSpace projection (𝟙 I)) _⦋0⦌ :=
  (strictSectionVertexEquiv projection (𝟙 I)).symm ⟨lift (SSet.const one) (𝟙 I), lift_snd _ _⟩

private theorem source_not_cartesian : ¬ cartesianSectionProperty projection (HomotopyCategory.mk source) := by
  rw [cartesianSectionProperty_mk, source, Equiv.apply_symm_apply,
    (MarkedSSet.isCartesianFibration_toPoint I).isCartesianEdge_iff_of_isPullback productPullback,
    lift_fst]
  let e := Edge.mk' (SSet.yonedaEquiv (𝟙 I))
  have he : SSet.yonedaEquiv.symm e.edge = 𝟙 I := Equiv.symm_apply_apply _ _
  rw [← he, isCartesianEdge_iff_isIso_homMk_of_isTerminal unit stdSimplex.isTerminalObj₀]
  intro h
  obtain ⟨g⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 h
  have h₀ : g.inv.edge 0 = 1 := congrArg (fun z : I _⦋0⦌ ↦ z 0) g.inv.src_eq
  have h₁ : g.inv.edge 1 = 0 := congrArg (fun z : I _⦋0⦌ ↦ z 0) g.inv.tgt_eq
  have hle : g.inv.edge 0 ≤ g.inv.edge 1 :=
    stdSimplex.monotone_apply g.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [h₀, h₁] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

private theorem test_cartesian : cartesianSectionProperty projection (HomotopyCategory.mk test) := by
  rw [cartesianSectionProperty_mk, test, Equiv.apply_symm_apply]
  apply isCartesianEdge_of_isPullback productPullback
  rw [lift_fst]
  exact (MarkedSSet.isCartesianFibration_toPoint I).isCartesianEdge_const _

/-- The diagonal section of the product fibration is genuinely non-Cartesian. Its localization
has identity terminal component and induces the actual precomposition isomorphism into the
Cartesian test section with constant first coordinate. -/
example :
    ¬ cartesianSectionProperty projection (HomotopyCategory.mk source) ∧
    ∃ η : I ⟶ sectionSpace projection (𝟙 I),
      η.app (op ⦋0⦌) zero = source ∧
      cartesianSectionProperty projection (HomotopyCategory.mk (η.app (op ⦋0⦌) one)) ∧
      η ≫ terminalEvaluation projection =
        SSet.const ((terminalEvaluation projection).app (op ⦋0⦌) source) ∧
      IsLocalizationMorphism (cartesianSectionProperty projection) η ∧
      IsIso (homotopyHomPrecompose (SimplicialMap.homotopyEnrichmentEdge η)
        (SimplicialMap.homotopyEnrichmentVertex (sectionSpace projection (𝟙 I)) test)) := by
  let : InnerFibration projection := projectionCartesian.innerFibration
  let : (sectionSpace projection (𝟙 I)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration projection (𝟙 I)
  obtain ⟨η, h₀, hTerminal, hLoc⟩ :=
    exists_cartesianSectionLocalization projection projectionCartesian source
  exact ⟨source_not_cartesian, η, h₀, ((isLocalizationMorphism_iff _ _).1 hLoc).1, hTerminal, hLoc,
    isIso_precompose_cartesianSection projection projectionCartesian η _ hTerminal test
      test_cartesian⟩
