module

import HigherToposTheory.Chapter1.SourceWeakSaturationIntersections
import Mathlib.CategoryTheory.Presentable.Type

/-!
The empty-to-point map lifts on the left against the projection from `Bool`
to the point. It fails to lift against itself and is therefore excluded
from the intersection of the two original lifting classes.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory

namespace HigherToposTheory.Examples.SourceWeakSaturationIntersections

private def includeEmpty : PEmpty.{1} ⟶ PUnit.{1} := ↾PEmpty.elim
private def projectBool : Bool ⟶ PUnit.{1} := ↾fun _ ↦ PUnit.unit

private abbrev toPoint : MorphismProperty (Type 0) :=
  ofHoms (fun (_ : Unit) ↦ includeEmpty)

private abbrev fromBool : MorphismProperty (Type 0) :=
  ofHoms (fun (_ : Unit) ↦ projectBool)

private def classes : Set (MorphismProperty (Type 0)) := {toPoint.llp, fromBool.llp}

private theorem liftsAgainstBool : fromBool.llp includeEmpty := by
  intro A B p hp
  cases hp
  constructor
  intro top bottom sq
  exact ⟨⟨{
    l := ↾fun _ ↦ false
    fac_left := by ext x; exact x.elim
    fac_right := by ext }⟩⟩

private theorem not_liftsAgainstEmpty : ¬ toPoint.llp includeEmpty := by
  intro h
  have hh : HasLiftingProperty includeEmpty includeEmpty := h _ ⟨()⟩
  let sq : CommSq (𝟙 _) includeEmpty includeEmpty (𝟙 _) := ⟨by simp⟩
  let : sq.HasLift := hh.sq_hasLift sq
  exact (sq.lift PUnit.unit).elim

example : IsSourceWeaklySaturated.{0} (sInf classes) ∧
    fromBool.llp includeEmpty ∧ ¬ (sInf classes) includeEmpty := by
  refine ⟨IsSourceWeaklySaturated.sInf (fun W hW ↦ ?_), liftsAgainstBool, ?_⟩
  · simp only [classes, Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · exact isSourceWeaklySaturated_llp toPoint
    · exact isSourceWeaklySaturated_llp fromBool
  · intro h
    exact not_liftsAgainstEmpty ((sInf_iff classes includeEmpty).1 h _ (by simp [classes]))

/-- The original generator belongs to the source intersection that defines
its weak saturation and the actual double lifting orthogonal. -/
example : (sInf {W : MorphismProperty (Type 0) | toPoint ≤ W ∧ IsSourceWeaklySaturated.{0} W})
      includeEmpty ∧ (toPoint.rlp.llp) includeEmpty := by
  have h : weakSaturation.{0} toPoint includeEmpty := le_weakSaturation _ _ ⟨()⟩
  exact ⟨weakSaturation_eq_sInf_sourceWeaklySaturated toPoint ▸ h,
    weakSaturation_le_llp_rlp toPoint _ h⟩

end HigherToposTheory.Examples.SourceWeakSaturationIntersections
