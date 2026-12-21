module

import HigherToposTheory.Chapter5.StrictKanRectification

/-!
Import and exposure check for `HigherToposTheory.Chapter5.StrictKanRectification` and
`HigherToposTheory.Chapter5.SpacesDiagramClassification`.
-/

open CategoryTheory HigherToposTheory Opposite SSet

universe u

example : List Lean.Name := [
  ``areHomotopic_smallLeftFibrationDiagram,
  ``exists_small_leftFibration_iso_pointedPullback,
  ``strictKanRectification,
  ``strictKanRectification_kanComplex,
  ``areHomotopic_strictKanDiagramNerve_strictKanRectification,
  ``exists_strictKanDiagramNerve_areHomotopic]

-- The strict diagram is compatible with restriction along a functor of indexing categories.
example {C D : Type u} [SmallCategory C] [SmallCategory D] (R : D ⥤ C)
    (F : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ spaces.{u}) :
    ∃ (G : C ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex),
      AreHomotopic (SSet.uliftFunctor.{u + 1, u}.map (nerveMap R) ≫ F)
        (strictKanDiagramNerve (R ⋙ G) (fun d ↦ hG (R.obj d))) := by
  obtain ⟨G, hG, h⟩ := exists_strictKanDiagramNerve_areHomotopic F
  exact ⟨G, hG, strictKanDiagramNerve_restrict R G hG ▸ h.comp_left _⟩
