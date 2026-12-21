module

import HigherToposTheory

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

noncomputable section

example : List Lean.Name :=
  [``printedPointYonedaIsoOnePoint, ``isCompletelyCompact_iff_of_simplicialIso,
    ``isCompletelyCompact_spaces_iff]

private abbrev E := discreteKan PEmpty.{1}
private abbrev p := spaces.ofKan onePointSpace.{0}
private abbrev e := spaces.ofKan E

private theorem noPointToEmpty : IsEmpty (HomotopyCategory.mk p ⟶ HomotopyCategory.mk e) := by
  constructor
  intro f
  obtain ⟨g, _⟩ := exists_edge_of_homotopyCategory_hom f
  let r := (HigherToposTheory.rightMappingSpaceIso p e).inv ≫
    (spacesInternalHomToRightMapping_homotopyInverse onePointSpace E).choose
  let t := ((r.app (op ⦋0⦌))
    ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv p e).symm g)).down
  let m : onePointSpace.obj ⟶ E.obj :=
    CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.yonedaEquiv.symm t)
  exact PEmpty.elim (m.app (op ⦋0⦌) PUnit.unit)

/-- The actual arrow from the empty space to the point has a noncompact
source and a completely compact target. -/
example : Nonempty (SSet.Edge e p) ∧ ¬ IsCompletelyCompact.{0,1} e ∧ IsCompletelyCompact.{0,1} p := by
  let := E.property
  let := onePointSpace.{0}.property
  refine ⟨⟨spacesEdge ((SSet.isInitialOfNotNonempty
      (show ¬ E.obj.Nonempty from fun ⟨x⟩ ↦ PEmpty.elim x)).to onePointSpace.obj)⟩, ?_, ?_⟩
  · intro h
    obtain ⟨i⟩ := (isCompletelyCompact_spaces_iff e).1 h
    exact noPointToEmpty.false i.inv
  · exact (isCompletelyCompact_spaces_iff p).2 ⟨Iso.refl _⟩
