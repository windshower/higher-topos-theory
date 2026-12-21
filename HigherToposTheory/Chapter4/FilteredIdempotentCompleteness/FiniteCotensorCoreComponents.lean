module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteComponentsReindex
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter1.SimplicialGeometricComponents

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The actual core of the cotensor by the specified test shape. -/
abbrev catInfinityTestCore (A X : SSet.{u}) : SSet.{u} :=
  equivalenceCore ((ihom A).obj X)

private def testCoreVertex {A X : SSet.{u}} (f : A ⟶ X) : (catInfinityTestCore A X) _⦋0⦌ :=
  equivalenceCoreVertex (functionSpaceVertexEquiv A X f)

private theorem testCoreComponent_eq_iff {A X : SSet.{u}} [X.Quasicategory] (f g : A ⟶ X) :
    π₀.mk (testCoreVertex f) = π₀.mk (testCoreVertex g) ↔
      functionSpaceIsoClass f = functionSpaceIsoClass g := by
  let : ((ihom A).obj X).Quasicategory := functorSimplicialSet_quasicategory A X
  exact (nonempty_iso_homotopyCategory_iff_π₀_equivalenceCore
    (functionSpaceVertexEquiv A X f) (functionSpaceVertexEquiv A X g)).symm.trans
    ⟨fun h ↦ Quotient.sound h, fun h ↦ Quotient.exact h⟩

end

end HigherToposTheory
