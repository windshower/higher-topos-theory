module

import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.KSheafLocality
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import all HigherToposTheory.Chapter7.SheafLimits

/-!
# Left exact colimits of spaces, for a filtered and for an empty index

* The nerve of `ℕ` is a small filtered index, so sequential colimits of spaces and of sets
  (`0`-truncated spaces) are left exact.
* Colimits of the empty shape are not left exact in spaces: the empty colimit of final objects is
  the empty space. So the hypothesis that the index is filtered cannot be dropped in
  [HTT Example 7.3.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

namespace HigherToposTheory.Examples.LeftExactFilteredColimits

/-- The nerve of `ℕ`, in the universe of the quasicategory of spaces. -/
abbrev sequence : SSet.{1} := nerve (ULift.{1} ℕ)

theorem isFiltered_sequence : IsFiltered sequence :=
  (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦
    have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
    S.toFinite.bddAbove

instance small_sequence : FunctorToTypes.Small.{0} sequence := fun d ↦ by
  change Small.{0} (ComposableArrows (ULift.{1} ℕ) d.unop.len)
  apply small_of_injective (f := fun x (i : Fin (d.unop.len + 1)) ↦ x.obj i)
  intro a b h
  exact ComposableArrows.ext (congrFun h) (by subsingleton)

example : Nonempty (LeftExactColimit sequence spaces.{0}) :=
  hasLeftExactFilteredColimits_spaces sequence isFiltered_sequence

example : Nonempty (LeftExactColimit sequence (truncatedObjects 0 spaces.{0} : SSet.{1})) :=
  hasLeftExactFilteredColimits_truncatedSpaces 0 sequence isFiltered_sequence

/-- Colimits of the empty shape are not left exact in spaces. -/
theorem isEmpty_leftExactColimit_of_isEmpty (I : SSet.{1}) (hI : IsEmpty (I _⦋0⦌)) :
    IsEmpty (LeftExactColimit I spaces.{0}) := by
  refine ⟨fun L ↦ ?_⟩
  let X : KanCat.{0} := presheaves.emptySpace
  have : IsEmpty (X.obj _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)
  let q : simplicialRightCone I ⟶ spaces.{0} := SSet.const (spaces.ofKan X)
  have hX : Limits.IsInitial X.obj := Limits.IsInitial.ofUniqueHom
    (fun Y ↦ { app := fun d ↦ TypeCat.ofHom fun x ↦ PEmpty.elim x
               naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ PEmpty.elim x })
    fun Y f ↦ SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ PEmpty.elim x
  have hq : IsColimitDiagram q := (KSheafLocality.isColimitDiagram_of_isEmpty hI q).2
    ((const_app_vertex (spaces.ofKan X) (simplicialRightConeVertex I)).symm ▸
      spaces_initial_of_empty X hX)
  -- The base has no vertices, so all of them are contractible, and the colimit is contractible too.
  have h := L.isTruncatedObject_colimitConeApex admitsFiniteColimits_op_spaces (k := -2) hq
    fun x ↦ (hI.false x).elim
  rw [colimitConeApex_eq_app_coneApex, const_app_vertex] at h
  have h' : IsWeaklyContractible X.obj := by
    simpa [IsHomotopyTruncated] using (isTruncatedObject_spaces_iff (-2) X.obj).1 h
  exact h'.nonempty.elim this.false

end HigherToposTheory.Examples.LeftExactFilteredColimits
