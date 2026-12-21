module

import HigherToposTheory.Chapter5.SaturatedArrowRetracts
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter4.RetractInnerAnodyne

/-! The two vertical slices over the walking retract give an actual retraction
between distinct moving arrows, both projecting to the identity interval. -/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory
open MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

noncomputable section

private abbrev I := (Δ[1] : SSet.{1})
private abbrev C := I ⊗ IdemPlus.{1}

private instance : C.Quasicategory := by
  constructor
  intro n i f hi₀ hiₙ
  obtain ⟨a, ha⟩ := SSet.Quasicategory.hornFilling hi₀ hiₙ (f ≫ fst I IdemPlus)
  obtain ⟨b, hb⟩ := SSet.Quasicategory.hornFilling hi₀ hiₙ (f ≫ snd I IdemPlus)
  refine ⟨lift a b, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa using ha
  · simpa using hb

private def slice (v : WalkingRetract) : I ⟶ C :=
  lift (𝟙 I) (SSet.const (nerveVertex v))

private def movingRetraction : WeakRetractionDiagram ((ihom I).obj C) :=
  Ret.ι ≫ MonoidalClosed.curry (𝟙 C)

private theorem movingRetraction_vertex (v : WalkingRetract)
    (h : nerveVertex v ∈ Ret.{1}.obj (op ⦋0⦌)) :
    movingRetraction.app (op ⦋0⦌) ⟨nerveVertex v, h⟩ = arrowVertex (slice v) := by
  unfold movingRetraction arrowVertex
  change (MonoidalClosed.curry (𝟙 C)).app (op ⦋0⦌) (nerveVertex v) = _
  rw [← SSet.yonedaEquiv_const (nerveVertex v), ← SSet.yonedaEquiv_comp]
  congr 1

example : slice WalkingRetract.X ≠ slice WalkingRetract.Y := by
  intro h
  have he := congrArg (fun a : I ⟶ C ↦
    (a ≫ snd I IdemPlus).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
  rw [slice, slice, lift_snd, lift_snd] at he
  exact WalkingRetract.noConfusion (congrArg nerveEquiv he)

example (S : Set (I ⟶ C)) (hS : IsSaturated.{1, 0} S)
    (hX : slice WalkingRetract.X ∈ S) : slice WalkingRetract.Y ∈ S := by
  have hYLabel : movingRetraction.objY = arrowVertex (slice WalkingRetract.Y) :=
    movingRetraction_vertex WalkingRetract.Y nerveVertex_Y_mem_ret
  have hXLabel : movingRetraction.objX = arrowVertex (slice WalkingRetract.X) :=
    movingRetraction_vertex WalkingRetract.X nerveVertex_X_mem_ret
  have R := movingRetraction.retractInHomotopyCategory
  rw [hYLabel, hXLabel] at R
  exact hS.of_retract ⟨R⟩ hX

end
