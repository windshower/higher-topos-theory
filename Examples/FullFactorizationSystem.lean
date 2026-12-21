module

import HigherToposTheory.Chapter5.FullFactorizationSystem
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-!
The projection onto the first coordinate of the square poset gives a factorization
system. Its diagonal factors through the corner at the end of the first coordinate,
and each factor projects to the walking edge in one coordinate. The fixture uses the
first coordinate projection of the square poset from `Examples/FactorizationLocalization.lean`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.FullFactorizationSystem

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev C := I ⊗ I
private abbrev p : C ⟶ I := fst I I
private abbrev L : Set (I ⟶ C) := Set.ofPred (HigherToposTheory.IsCocartesianEdge p)
private abbrev R : Set (I ⟶ C) := Set.ofPred fun e ↦ IsEquivalenceEdge (e ≫ p)

private instance : I.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private instance : C.Quasicategory := quasicategory_tensorSquare I

private theorem productPullback :
    IsPullback (snd I I) p (terminal.from I) (terminal.from I) :=
  (IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct I I) terminalIsTerminal).flip

private theorem projectionCocartesian : HigherToposTheory.IsCocartesianFibration p :=
  (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback productPullback
      (cocartesianFibrations_of_isTerminal _ terminalIsTerminal))

private def f : I ⟶ C := lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
private def g : I ⟶ C := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 I)
private def h : I ⟶ C := lift (𝟙 I) (𝟙 I)
private def σ : (Δ[2] : SSet.{0}) ⟶ C :=
  lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))

private theorem faces :
    stdSimplex.δ (1 : Fin 3) ≫ σ = h ∧
      stdSimplex.δ (2 : Fin 3) ≫ σ = f ∧ stdSimplex.δ (0 : Fin 3) ≫ σ = g := by
  refine ⟨?_, ?_, ?_⟩ <;> apply CartesianMonoidalCategory.hom_ext <;>
    simp only [h, f, g, σ, Category.assoc, lift_fst, lift_snd] <;>
    apply SSet.yonedaEquiv.injective <;> apply SSet.stdSimplex.ext <;>
    intro i <;> fin_cases i <;> rfl

private theorem leftFactor : f ∈ L := by
  apply (isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback productPullback
  rw [f, lift_snd]
  let q : I ⟶ (⊤_ SSet.{0}) := terminal.from I
  let : InnerFibration q := (quasicategory_iff_innerFibration I).1 inferInstance
  let : Quasicategory (⊤_ SSet.{0}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const q (stdSimplex.obj₀Equiv.symm 0)

private theorem rightFactor : g ∈ R := by
  change IsEquivalenceEdge (g ≫ p)
  rw [g, lift_fst]
  exact isEquivalenceEdge_const _

private theorem interval_not_equivalence : ¬ IsEquivalenceEdge (𝟙 I) := by
  intro hi
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hi
  exact stdSimplex_one_false_of_edge inv.inv rfl rfl

/-- Both chosen factors are nonconstant, and the original long edge is outside the
right class. Restricting the actual partially degenerate square recovers that long edge. -/
example :
    f ≫ p = 𝟙 I ∧ g ≫ snd I I = 𝟙 I ∧ h ∉ R ∧
    ∃ v : (factorizationTriangles L R : SSet.{0}) _⦋0⦌,
      v.val = functionSpaceVertexEquiv _ _ σ ∧
      (factorizationSquareLeftEdge L R).app (op ⦋0⦌)
        ((factorizationTriangleToSquare L R).app (op ⦋0⦌) v) =
          functionSpaceVertexEquiv I C h := by
  refine ⟨lift_fst _ _, lift_snd _ _, ?_, ?_⟩
  · change ¬ IsEquivalenceEdge (h ≫ p)
    rw [h, lift_fst]
    exact interval_not_equivalence
  · let v : (factorizationTriangles L R : SSet.{0}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv _ _ σ, (mem_fullSubcategory_obj_zero _ _).2
        ((factorizationTriangleObjects_mk L R σ).2
          ⟨faces.2.1.symm ▸ leftFactor, faces.2.2.symm ▸ rightFactor⟩)⟩
    refine ⟨v, rfl, ?_⟩
    change (factorizationTriangleToSquare L R ≫ factorizationSquareLeftEdge L R).app _ v = _
    rw [factorizationTriangleToSquare_comp_leftEdge]
    change ((pre (stdSimplex.δ (1 : Fin 3))).app C).app _ (functionSpaceVertexEquiv _ _ σ) = _
    rw [functionSpaceVertexEquiv_pre, faces.1]

/-- After using the criterion in both directions, the original nontrivial factors
are orthogonal in the Book's iterated-slice sense. -/
example : IsOrthogonal f g := by
  let F : IsFactorizationSystem L R := projectionCocartesian.factorizationSystem
  have hL : EdgeClassStableUnderEquivalence L := by
    rintro _ _ ⟨e⟩ hx
    exact F.left_retract ⟨Retract.ofIso e.symm⟩ hx
  have hR : EdgeClassStableUnderEquivalence R := by
    rintro _ _ ⟨e⟩ hx
    exact F.right_retract ⟨Retract.ofIso e.symm⟩ hx
  have criterion := isFactorizationSystem_iff_trivialKanFibrations_factorizationLongEdge hL hR
    (fun _ he ↦ F.left_of_isEquivalenceEdge he) (fun _ he ↦ F.right_of_isEquivalenceEdge he)
  exact (criterion.2 (criterion.1 F)).orthogonal leftFactor rightFactor

end

end HigherToposTheory.Examples.FullFactorizationSystem
