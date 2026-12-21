module

import HigherToposTheory

/-! The ordinary root exposes the source-universe bound on the actual
inclusion and projection between two distinct Yoneda vertices. -/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

noncomputable section

private def lowerHomUniverse : @CategoryTheory.Functor WalkingRetract WalkingRetract.instCategory.{u+1}
    WalkingRetract WalkingRetract.instCategory.{u} where
  obj x := x
  map {a b} f := match a, b with
    | .X, .X => ULift.up f.down
    | .X, .Y => PUnit.unit
    | .Y, .X => PUnit.unit
    | .Y, .Y => PUnit.unit
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by cases a <;> cases b <;> cases c <;> rfl

private abbrev C := IdemPlus.{u}

private def raisedRetract : IdemPlus.{u+1} ⟶ (SSet.uliftFunctor.{u+1,u}).obj C.{u} where
  app _ := TypeCat.ofHom fun s => ULift.up (s ⋙ lowerHomUniverse.{u})
  naturality := by intros; rfl
private abbrev j := printedYonedaToIdempotentCompletion C.{u}
private abbrev D := (idempotentCompletion C.{u} : SSet.{u+1})

private abbrev x : D.{u} _⦋0⦌ := j.{u}.app (op ⦋0⦌) (ULift.up (nerveVertex WalkingRetract.X))
private abbrev y : D.{u} _⦋0⦌ := j.{u}.app (op ⦋0⦌) (ULift.up (nerveVertex WalkingRetract.Y))

example : ∃ R : StrongRetractionDiagram D.{u},
    R.app (op ⦋0⦌) (nerveVertex WalkingRetract.X) = x.{u} ∧
    R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y) = y.{u} ∧
    Nonempty (Retract (HomotopyCategory.mk y.{u}) (HomotopyCategory.mk x.{u})) ∧
    IsEssentiallySmallSpace.{u} (rightMappingSpace x.{u} y.{u}) ∧
    IsEssentiallySmallSpace.{u} (rightMappingSpace y.{u} x.{u}) ∧
    IsEssentiallySmallQuasicategory.{u} D.{u} := by
  let R : StrongRetractionDiagram D.{u} := raisedRetract.{u} ≫ j.{u}
  have hx : R.app (op ⦋0⦌) (nerveVertex WalkingRetract.X) = x.{u} := by rfl
  have hy : R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y) = y.{u} := by rfl
  have h := (printedYonedaToIdempotentCompletion_isIdempotentCompletion C.{u})
    |>.locallySmall_and_essentiallySmall C.{u}
  exact ⟨R, hx, hy, ⟨hy ▸ hx ▸ R.retract⟩, h.1 _ _, h.1 _ _, h.2⟩
