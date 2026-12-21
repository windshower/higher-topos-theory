module

public import HigherToposTheory.Chapter3.RelativeNerveQuillen
public import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
import all HigherToposTheory.Chapter2.CoherentDiagramKanReplacement

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

private abbrev strictReplacement (P : Over (nerve C)) : C ⥤ SSet.{u} :=
  leftAdjointFunctor.obj P ⋙ kanReplacementFunctor

private theorem strictReplacement_kan (P : Over (nerve C)) (c : C) :
    ((strictReplacement P).obj c).KanComplex := by
  let X := cgGeometricRealization.obj ((leftAdjointFunctor.obj P).obj c)
  let e := cgSingularIso.app X
  let : HomotopicalAlgebra.ModelCategory SSet.{u} := kanQuillenModelCategory
  have h : HomotopicalAlgebra.Fibration e.hom :=
    (HomotopicalAlgebra.fibration_iff _).2 ((HomotopicalAlgebra.fibrations SSet.{u}).of_isIso _)
  exact @HomotopicalAlgebra.isFibrant_of_fibration _ _ _ _ _ _ _ e.hom h
    (singularSet_kanComplex (cgForgetToTop.obj X))

/-- In the original ordinary nerve, the relative adjoint and pointwise Kan
replacement give a strict diagram and a covariant comparison over the same
base. -/
theorem exists_covariantComparison_to_strictRelativeNerve (P : Over (nerve C)) :
    ∃ (F : C ⥤ SSet.{u}) (_ : ∀ c, (F.obj c).KanComplex)
      (a : P ⟶ relativeNerveFunctor.obj F), covariantHEquivalences (nerve C) a := by
  let F := strictReplacement P
  let b : leftAdjointFunctor.obj P ⟶ F :=
    { app := fun c ↦ cgGeometricRealizationAdjunction.unit.app ((leftAdjointFunctor.obj P).obj c)
      naturality := fun _ _ f ↦ cgGeometricRealizationAdjunction.unit.naturality
        ((leftAdjointFunctor.obj P).map f) }
  let a := (adjunction.homEquiv P F) b
  have hF := strictReplacement_kan P
  refine ⟨F, hF, a, (covariantHEquivalences_iff_geometric_mate hF a).2 ?_⟩
  rw [Equiv.symm_apply_apply]
  exact fun c ↦ cgGeometricRealization_unit_weakEquivalence ((leftAdjointFunctor.obj P).obj c)

end

end HigherToposTheory.RelativeNerve
