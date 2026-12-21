module

public import HigherToposTheory.Chapter6.TerminalShiftSimplicialObject
import HigherToposTheory.Chapter6.FaceWedgeHornCells
import HigherToposTheory.Chapter6.GroupoidObjectLeftHorns
import all HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter6.TerminalShiftSimplicialObject

/-!
# Detecting groupoid objects by the terminal shift

[HTT Remark 6.1.3.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=573),
April 2017, printed p. 555.

If the comparison from the terminal shift of `U` to `U` is Cartesian, its squares over the
vertex inclusions `{j} ⊆ [n]` are the face squares of `[n + 1]` for the parts `[n]` and
`{j, n + 1}`. By induction on dimension they give the horns `Λⁿ_i` with `i < n`, because the
new vertex always comes last. The horns `Λⁿ_n` follow from
`isGroupoidObject_iff_leftHorn_trivialKan`. No limits in the ambient ∞-category are needed.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialObjectIn

open TerminalShift SimplicialObjectRestriction
open CechShiftedSquares (initialFace)

/-- If the squares of the terminal shift over the vertex inclusions are pullbacks, then the
simplicial object is a groupoid object. -/
private theorem isGroupoidObject_of_faceSquares {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C)
    (h : ∀ (n : ℕ) (j : Fin (n + 1)), IsLimitDiagram (faceSquareDiagram U
      (initialFace n) (vertexFace j) j.castSucc (vertexFace_inter j))) :
    IsGroupoidObject U := by
  refine (isGroupoidObject_iff_leftHorn_trivialKan U).2 fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi
    let r := Fin.last (n + 2)
    have hS : initialFace (n + 1) = ({r}ᶜ : Finset (Fin (n + 3))) := by
      ext k
      simp [initialFace, r]
    have hW := (categoricalEquivalence_restrict_faceWedge_iff_isLimitDiagram U _ _ _
      (vertexFace_inter (i.castLT hi))).2 (h (n + 1) (i.castLT hi))
    rw [hS] at hW
    let j := Subcomplex.homOfLE (faceWedge_compl_edge_le_horn.{u} i r hi.ne')
    have hj : localTrivialRestrictions U j :=
      faceWedge_compl_edge_to_horn_mem_of_lt i r hi (localTrivialRestrictions U)
        (fun m hm hmn k hk ↦ by
          obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
          exact ih p (by omega) k hk) _
    have hj' := (categoricalEquivalence_restrict_iff_trivialKanFibrations U j).2 hj
    change SimplicialMap.IsCategoricalEquivalence (restrict U (j ≫ (horn (n + 2) i).ι)) at hW
    rw [restrict_comp] at hW
    exact (categoricalEquivalence_restrict_iff_trivialKanFibrations U _).1 (hj'.of_postcomp hW)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 6.1.3.18.** If the comparison from the terminal shift of a simplicial object
of an ∞-category to that object is a Cartesian transformation, the object is a groupoid
object. -/
theorem isGroupoidObject_of_isCartesianTransformation_terminalShift {C : SSet.{u}}
    [C.Quasicategory] {U : SimplicialObjectIn C}
    (hU : IsCartesianTransformation U.terminalShiftTransformation) : IsGroupoidObject U := by
  refine isGroupoidObject_of_faceSquares U fun n j ↦
    (terminalShift_vertex_cartesian_iff U n j).1 ?_
  have h := (isCartesianTransformation_iff_cartesianEdges _).1 hU
    (edge (vertex n j) ≫ TerminalShift.indexIso.hom)
  rwa [terminalShiftTransformation, Category.assoc, Iso.hom_inv_id_assoc] at h

/-- Groupoid objects of an ∞-category are the simplicial objects whose comparison from the
terminal shift is Cartesian (HTT Lemma 6.1.3.17(2) and Remark 6.1.3.18). -/
theorem isGroupoidObject_iff_isCartesianTransformation_terminalShift {C : SSet.{u}}
    [C.Quasicategory] (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔ IsCartesianTransformation U.terminalShiftTransformation :=
  ⟨isCartesianTransformation_terminalShift,
    isGroupoidObject_of_isCartesianTransformation_terminalShift⟩

end HigherToposTheory.SimplicialObjectIn
