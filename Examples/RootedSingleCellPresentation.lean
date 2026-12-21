module

import HigherToposTheory.Chapter1.RootedSingleCellPresentation
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import Mathlib.CategoryTheory.Presentable.Type

/-!
The empty-to-point generator attaches one new point under `Bool`.
The retract preserves both old points and sends the distinguished new point back to itself.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory

namespace HigherToposTheory.Examples.RootedSingleCellPresentation

private def emptyToPoint : PEmpty.{1} ⟶ PUnit.{1} := ↾PEmpty.elim

private abbrev generator : MorphismProperty (Type 0) :=
  ofHoms (fun (_ : Unit) ↦ emptyToPoint)

private def addPoint : Bool ⟶ Option Bool := ↾some

private theorem addPoint_mem : weakSaturation.{0} generator addPoint := by
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable generator]
  intro X Y p hp
  constructor
  intro top bottom sq
  let atPoint : PUnit.{1} ⟶ Y := ↾fun _ ↦ bottom none
  let aux : CommSq (↾PEmpty.elim) emptyToPoint p atPoint := ⟨by ext a; exact a.elim⟩
  let h : HasLiftingProperty emptyToPoint p := hp _ ⟨()⟩
  let : aux.HasLift := h.sq_hasLift aux
  refine ⟨⟨{
    l := ↾fun o ↦ o.elim (aux.lift PUnit.unit) top
    fac_left := by ext a; rfl
    fac_right := by
      ext o
      cases o with
      | none => exact ConcreteCategory.congr_hom aux.fac_right PUnit.unit
      | some a => exact ConcreteCategory.congr_hom sq.w a }⟩⟩

private noncomputable def presentation : RootedSingleCellPresentation generator (Under.mk addPoint) :=
  Classical.choice (exists_rootedSingleCellPresentation generator addPoint_mem)

example : ∃ (newPoint : presentation.terminal.pt.right),
    (∀ b : Bool, presentation.retract.i.right (some b) = presentation.terminal.pt.hom b) ∧
    presentation.retract.r.right newPoint = none ∧
    ∀ b : Bool, presentation.terminal.pt.hom b ≠ newPoint := by
  let R := presentation.retract
  let q := R.i.right (none : Option Bool)
  have hsection (b : Bool) : R.i.right (some b) = presentation.terminal.pt.hom b :=
    ConcreteCategory.congr_hom (Under.w R.i) b
  have hnew : R.r.right q = none :=
    congrArg (fun t : Under.mk addPoint ⟶ Under.mk addPoint ↦ t.right (none : Option Bool))
      R.retract
  refine ⟨q, hsection, hnew, fun b hb ↦ ?_⟩
  have hold : R.r.right (presentation.terminal.pt.hom b) = some b :=
    ConcreteCategory.congr_hom (Under.w R.r) b
  rw [hb, hnew] at hold
  cases hold

private abbrev emptyGenerators : MorphismProperty (Type 0) :=
  ofHoms (fun (_ : Empty) ↦ emptyToPoint)

private noncomputable def emptyFamilyPresentation :
    RootedSingleCellPresentation emptyGenerators (Under.mk (𝟙 Bool)) :=
  Classical.choice (exists_rootedSingleCellPresentation emptyGenerators
    ((weakSaturation.{0} emptyGenerators).id_mem Bool))

/-- The identity under a nonempty source needs no stages for the empty generating family. -/
example : IsEmpty emptyFamilyPresentation.Index := by
  constructor
  intro i
  have h : emptyGenerators ≤ ⊥ := (ofHoms_le_iff _ _).2 Empty.elim
  exact h _ (emptyFamilyPresentation.tree.cell_mem i)

end HigherToposTheory.Examples.RootedSingleCellPresentation
