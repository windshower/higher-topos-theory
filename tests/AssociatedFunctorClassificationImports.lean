module

import HigherToposTheory.Chapter5.AssociatedFunctorClassification

open CategoryTheory HigherToposTheory IntervalCorrespondence

universe u

-- Changing one endpoint comparison keeps the projection definitionally.
example {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    (h₀ : C ⟶ correspondenceFiber M.projection 0) (hh₀ : SSet.categoricalEquivalences h₀)
    (h₁ : D ⟶ correspondenceFiber M.projection 1) (hh₁ : SSet.categoricalEquivalences h₁) :
    (M.withSource h₀ hh₀).projection = M.projection ∧
      (M.withTarget h₁ hh₁).projection = M.projection :=
  ⟨rfl, rfl⟩

-- The relation on Cartesian correspondences unfolds to the generated equivalence relation.
example {C D : SSet.{u}} (M₀ M₁ : Cartesian C D) :
    (Cartesian.setoid C D).r M₀ M₁ =
      Relation.EqvGen (fun A B : Cartesian C D ↦ A.1.HasEquivalenceTo B.1) M₀ M₁ :=
  rfl

example : List Lean.Name := [
  ``IntervalCorrespondence.withSource,
  ``IntervalCorrespondence.withTarget,
  ``IntervalCorrespondence.isAssociatedRight_withSource_comp_iff,
  ``IntervalCorrespondence.isAssociatedRight_withTarget_comp,
  ``IntervalCorrespondence.isAssociatedRight_withTarget_comp_iff,
  ``IntervalCorrespondence.exists_isAssociatedRight_depends_on_endpoints,
  ``IntervalCorrespondence.HasEquivalenceTo,
  ``IntervalCorrespondence.HasEquivalenceTo.isAssociatedRight_iff,
  ``IntervalCorrespondence.Cartesian,
  ``IntervalCorrespondence.Cartesian.Equivalent,
  ``IntervalCorrespondence.Cartesian.setoid,
  ``IntervalCorrespondence.Cartesian.Equivalent.isAssociatedRight_eq,
  ``IntervalCorrespondence.Cartesian.equivalent_of_span,
  ``IntervalCorrespondence.Cartesian.equivalent_iff_exists_isAssociatedRight,
  ``IntervalCorrespondence.Cartesian.equivalent_iff_exists_span,
  ``IntervalCorrespondence.Cartesian.equivalent_iff_areHomotopic,
  ``IntervalCorrespondence.Cartesian.functorClass,
  ``IntervalCorrespondence.Cartesian.functorClass_mk_eq_iff,
  ``IntervalCorrespondence.Cartesian.functorClass_bijective,
  ``IntervalCorrespondence.Cartesian.classEquiv,
  ``IntervalCorrespondence.Cartesian.classEquiv_symm_functionSpaceIsoClass,
  ``IntervalCorrespondence.exists_functorClassEquiv]
