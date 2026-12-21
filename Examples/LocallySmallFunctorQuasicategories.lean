module

import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
The actual presheaf category on the walking arrow contains the constant
presheaves on two discrete points and on one point. The collapse gives a
moving natural transformation, and its family with the constant identity
factors through the full subcategory of spaces on the vertex images.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open scoped Simplicial

namespace HigherToposTheory.Examples.LocallySmallFunctorQuasicategories

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev D := (SSet.uliftFunctor.{1, 0}).obj A.op
private abbrev I : SSet.{1} := Δ[1]
private abbrev Two := discreteKan Bool
private abbrev One := discreteKan PUnit

private def collapse : Two ⟶ One := discreteKanFunctor.map (↾fun _ : Bool ↦ PUnit.unit)

private def edge : I ⟶ spaces.{0} := SSet.yonedaEquiv.symm (spacesEdge collapse.hom).edge

private def family (b : Bool) : I ⟶ printedPresheaves A :=
  Bool.rec (curry (snd D I ≫ edge)) (curry (SSet.const (spaces.ofKan One))) b

private def vertex (i : Fin 2) : (printedPresheaves A) _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ i ≫ family false)

private theorem hD : FunctorToTypes.Small.{0} D := fun _ ↦ Small.mk' Equiv.ulift

example :
    ∃ B : spaces.{0}.Subcomplex,
      IsEssentiallySmallQuasicategory.{0} B.toSSet ∧
      IsEssentiallySmallQuasicategory.{0} ((ihom D).obj B.toSSet) ∧
      IsIso (toFullVertexImage ((ihom D).map B.ι)) ∧
      ∃ f : Bool → (I ⟶ (ihom D).obj B.toSSet),
        (∀ b, f b ≫ (ihom D).map B.ι = family b) ∧
        uncurry (f false) ≫ B.ι = snd D I ≫ edge ∧
        ¬ Function.Injective (collapse.hom.app (op ⦋0⦌)) ∧
        IsEssentiallySmallSpace.{0} (rightMappingSpace (vertex 1) (vertex 0)) := by
  have hi : Small.{0} (I _⦋0⦌) := Small.mk' stdSimplex.obj₀Equiv
  have ⟨hB, hF⟩ :=
    essentiallySmall_functorFamilyVertexImage hD hi locallySmall_spaces family
  refine ⟨functorFamilyVertexImage family, hB, hF,
    isIso_toFullVertexImage_ihom_fullSubcategory D _, functorFamilyFactor family,
    functorFamilyFactor_comp family, ?_, ?_, locallySmall_printedPresheaves A _ _⟩
  · rw [← uncurry_natural_right, functorFamilyFactor_comp]
    change uncurry (curry (snd D I ≫ edge)) = _
    exact uncurry_curry _
  · intro h
    exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

end

end HigherToposTheory.Examples.LocallySmallFunctorQuasicategories
