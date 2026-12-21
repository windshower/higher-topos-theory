module

import HigherToposTheory.Chapter5.AssociatedFunctorClassification

/-!
# Examples for HTT Remarks 5.2.1.2 and 5.2.1.6

Two distinct homotopic functors `Δ¹ ⟶ Δ¹ × J`, with `J` the coherent isomorphism, have
equivalent model correspondences, joined by a span. On the other hand, the witness of
Remark 5.2.1.2 gives two Cartesian correspondences with the same projection and the same
source comparison which lie in different classes.
-/

open HigherToposTheory CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open SSet IntervalCorrespondence
open scoped Simplicial

noncomputable section

private abbrev K := (Δ[1] : SSet.{0})

private abbrev J := (coherentIso : SSet.{0})

private instance : J.KanComplex := coherentIso_kanComplex

private instance : (K ⊗ J).Quasicategory :=
  SSet.quasicategory_of_innerFibration (snd K J)

private abbrev first : K ⟶ K ⊗ J := lift (𝟙 K) (SSet.const coherentIso.x₀)
private abbrev second : K ⟶ K ⊗ J := lift (𝟙 K) (SSet.const coherentIso.x₁)

private abbrev model (g : K ⟶ K ⊗ J) : Cartesian (K ⊗ J) K :=
  ⟨CartesianIntervalCorrespondence.correspondence g,
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence g⟩

-- Distinct homotopic functors have equivalent model correspondences, joined by one span.
example : first ≠ second ∧ Cartesian.Equivalent (model first) (model second) ∧
    ∃ M : Cartesian (K ⊗ J) K,
      M.1.HasEquivalenceTo (model first).1 ∧ M.1.HasEquivalenceTo (model second).1 := by
  have hne : first ≠ second := by
    intro h
    apply coherentIso_x₀_ne_x₁
    have e := congrArg (· ≫ snd K J) h
    rw [lift_snd, lift_snd] at e
    exact congrArg (fun f : K ⟶ J ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) e
  have hhom : AreHomotopic first second :=
    (areHomotopic_iff_areLeftHomotopic _ _).2
      ⟨coherentIsoCylinder K, 𝟙 _, Category.comp_id _, Category.comp_id _⟩
  have heq : Cartesian.Equivalent (model first) (model second) :=
    (Cartesian.equivalent_iff_areHomotopic
      (CartesianIntervalCorrespondence.isAssociatedRight first)
      (CartesianIntervalCorrespondence.isAssociatedRight second)).2 hhom
  exact ⟨hne, heq, Cartesian.equivalent_iff_exists_span.1 heq⟩

-- Changing only the target comparison can change the class of a Cartesian correspondence.
example : ∃ (C D : SSet.{0}) (M : IntervalCorrespondence C D)
    (h₁' : D ⟶ correspondenceFiber M.projection 1) (hh₁' : categoricalEquivalences h₁')
    (hM : IsCartesianFibration M.projection),
    C.Quasicategory ∧ D.Quasicategory ∧
      ¬ Cartesian.Equivalent ⟨M, hM⟩ ⟨M.withTarget h₁' hh₁', hM⟩ := by
  obtain ⟨C, D, M, _, _, h₁', hh₁', hC, hD, hM, -, -, -, hne⟩ :=
    exists_isAssociatedRight_depends_on_endpoints.{0}
  refine ⟨C, D, M, h₁', hh₁', hM, hC, hD, fun h ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := Cartesian.equivalent_iff_exists_isAssociatedRight.1 h
  exact hne g g hg (Or.inr hg') (AreHomotopic.refl g)
