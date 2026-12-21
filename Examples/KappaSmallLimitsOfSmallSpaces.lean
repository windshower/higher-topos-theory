module

import all HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.CardinalPowerBounds
import HigherToposTheory.Chapter5.TruncatedMorphisms

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.KappaSmallLimitsOfSmallSpaces

noncomputable section

private abbrev κ : Cardinal.{1} := ℵ₀
private abbrev τ : Cardinal.{1} := ℵ₁
private abbrev K : SSet.{1} := Δ[1]

private local instance : Fact κ.IsRegular := Cardinal.fact_isRegular_aleph0
private local instance : Fact τ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private theorem hBound : HasSharpCardinalBound κ τ :=
  cardinalPower_lt_of_lt_aleph0 Cardinal.isRegular_aleph_one

private abbrev Two := discreteKan Bool
private abbrev One := discreteKan PUnit

private def collapse : Two ⟶ One := discreteKanFunctor.map (↾fun _ : Bool ↦ PUnit.unit)

private def diagram : K ⟶ spaces.{0} := SSet.yonedaEquiv.symm (spacesEdge collapse.hom).edge

private theorem finiteSpace {A : Type} [Finite A] :
    IsEssentiallyCardinalSmallSpace τ (spaces.ofKan (discreteKan A)) := by
  apply isEssentiallyCardinalSmallSpace_of_kan
  apply CardinalBoundedSections.isKappaSmall_of_degrees Cardinal.aleph0_lt_aleph_one
  intro n
  change HasCardinalLT A τ
  exact hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le

private theorem diagram_at_zero :
    diagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = spaces.ofKan Two := by
  have hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [← hv, ← SSet.yonedaEquiv_comp, diagram, SSet.Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]

private theorem diagram_at_one :
    diagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = spaces.ofKan One := by
  have hv : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 1 := by
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [← hv, ← SSet.yonedaEquiv_comp, diagram, SSet.Edge.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]

private theorem diagram_small (s : K _⦋0⦌) :
    IsEssentiallyCardinalSmallSpace τ (diagram.app (op ⦋0⦌) s) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases i
  · exact diagram_at_zero.symm ▸ (finiteSpace (A := Bool))
  · exact diagram_at_one.symm ▸ (finiteSpace (A := PUnit))

/-- The supplied finite indexing diagram sends the two distinct sheets of
its source space to the same target point. Its original limiting cone has
a countable Kan model. -/
example : ∃ q : simplicialLeftCone K ⟶ spaces.{0},
    simplicialLeftConeDiagram.app K ≫ q = diagram ∧ IsLimitDiagram q ∧
    diagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = spaces.ofKan Two ∧
    diagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = spaces.ofKan One ∧
    ¬ Function.Injective (collapse.hom.app (op ⦋0⦌)) ∧
    IsEssentiallyCardinalSmallSpace τ (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)) := by
  let : FunctorToTypes.Small.{0} K := fun d ↦
    small_of_injective (f := (stdSimplex.objEquiv (n := ⦋1⦌) (m := d)).toFun)
      (stdSimplex.objEquiv (n := ⦋1⦌) (m := d)).injective
  obtain ⟨q, hq, _, hLimit⟩ := exists_limitDiagram_spaces diagram
  refine ⟨q, hq, hLimit, diagram_at_zero, diagram_at_one, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)
  · exact isEssentiallyCardinalSmallSpace_limit Cardinal.aleph0_lt_aleph_one hBound
      ((isKappaSmall_aleph0_iff K).2 inferInstance) diagram diagram_small q hq hLimit

end

end HigherToposTheory.Examples.KappaSmallLimitsOfSmallSpaces
