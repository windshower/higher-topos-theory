module

import HigherToposTheory

/-! The root exports the small-indexed completion criterion and the moving
restriction in its intended larger undercategory. -/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)

-- The resize comparison sends the two endomorphisms to their original labels.
example (f : WalkingIdempotentEnd) :
    let a : Idem.{0} _⦋1⦌ :=
      ComposableArrows.mk₁ (X₀ := (SingleObj.star _ : WalkingIdempotent.{0}))
        (X₁ := SingleObj.star _) ⟨f⟩
    ((liftedIdemIso.{1, 0}.hom.app (op ⦋1⦌) (ULift.up a)).map' 0 1 :
      ULift.{1} WalkingIdempotentEnd).down = f := by
  intro a
  exact (liftedIdemIso_hom_app_one.{1, 0} a).trans rfl

-- The moving Idem family can be split while keeping both chosen endpoint splits.
example {K C : SSet.{1}} {κ : Cardinal.{2}}
    (hC : HasKappaFilteredColimitsIn.{1, 0, 2} C κ) (p : K ⟶ C)
    (R : (∂Δ[1] : SSet.{1}) ⟶ strongRetractionCategory (simplicialUndercategory p))
    (I : (Δ[1] : SSet.{1}) ⟶ idempotentCategory (simplicialUndercategory p))
    (sq : CommSq R (boundary 1).ι (strongRetractionToIdempotent (simplicialUndercategory p)) I) :
    ∃ L : (Δ[1] : SSet.{1}) ⟶ strongRetractionCategory (simplicialUndercategory p),
      (boundary 1).ι ≫ L = R ∧
        L ≫ strongRetractionToIdempotent (simplicialUndercategory p) = I := by
  let D := simplicialUndercategory p
  let f := strongRetractionToIdempotent D
  have hD := hC.simplicialUndercategory p
  let : D.Quasicategory := hD.1
  have hf : trivialKanFibrations f :=
    (trivialKanFibrations_strongRetractionRestrictions D hD.isIdempotentComplete).2
  let : HasLiftingProperty (boundary.{1} 1).ι f := (trivialKanFibrations_iff f).1 hf 1
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
