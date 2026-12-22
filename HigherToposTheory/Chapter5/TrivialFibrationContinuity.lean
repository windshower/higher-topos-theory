module

public import HigherToposTheory.Chapter5.AdjointCompactObjects

import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
# Continuity of functors and trivial Kan fibrations

Let `r : E ⟶ D` be a trivial Kan fibration of quasicategories. A functor `G : D ⟶ C` preserves small
`κ`-filtered colimits exactly when `r ≫ G` does. The proof lifts diagrams and their colimit cocones
along `r`, so no inverse of `r` has to be chosen. In the same way, a functor `G : C ⟶ E` preserves
small `κ`-filtered colimits exactly when `G ≫ r` does.

This is used to compare the global sections of sheaves and of `K`-sheaves, as in
[HTT Corollary 7.3.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=794).
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

variable {E D C : SSet.{u}} [E.Quasicategory] [D.Quasicategory] {r : E ⟶ D} {κ : Cardinal.{v}}

/-- Let `r` be a trivial Kan fibration. Then `G` preserves small `κ`-filtered colimits, and its
source and target are as in `IsSmallKappaContinuous`, exactly when the same holds for `r ≫ G`. -/
theorem isSmallKappaContinuous_comp_iff_of_trivialKanFibrations (hr : trivialKanFibrations r)
    (G : D ⟶ C) :
    IsSmallKappaContinuous.{u, v, w} (r ≫ G) κ ↔ IsSmallKappaContinuous.{u, v, w} G κ := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  have hcolim {K : SSet.{u}} (q : simplicialRightCone K ⟶ E) :
      IsColimitDiagram (q ≫ r) ↔ IsColimitDiagram q :=
    isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms hr) q
  have hassoc {K : SSet.{u}} (q : simplicialRightCone K ⟶ E) :
      IsColimitDiagram ((q ≫ r) ≫ G) ↔ IsColimitDiagram (q ≫ r ≫ G) :=
    Iff.of_eq (congrArg (fun f : simplicialRightCone K ⟶ C ↦ IsColimitDiagram f)
      (Category.assoc q r G))
  -- Diagrams in `D` lift to `E`, and so do cocones on a diagram that is already lifted.
  have hlift {K : SSet.{u}} (p : K ⟶ D) : ∃ p' : K ⟶ E, p' ≫ r = p := by
    have : HasLiftingProperty (Limits.initial.to K) r := hr _ (.infer_property _)
    have sq : CommSq (Limits.initial.to E) (Limits.initial.to K) r p :=
      ⟨Limits.initialIsInitial.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  have hcone {K : SSet.{u}} (p : K ⟶ E) (q : simplicialRightCone K ⟶ D)
      (h : simplicialRightConeDiagram.app K ≫ q = p ≫ r) :
      ∃ q' : simplicialRightCone K ⟶ E, simplicialRightConeDiagram.app K ≫ q' = p ∧ q' ≫ r = q := by
    have : HasLiftingProperty (simplicialRightConeDiagram.app K) r :=
      hr _ (LeanFormalizations.Quasicategories.mono_rightConeInclusion K)
    have sq : CommSq p (simplicialRightConeDiagram.app K) r q := ⟨h.symm⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨fun h ↦ ⟨⟨inferInstance, h.domain.isRegular, fun hK p ↦ ?_⟩, h.codomain,
    fun hK q hq ↦ ?_⟩, fun h ↦ ⟨⟨inferInstance, h.domain.isRegular, fun hK p ↦ ?_⟩, h.codomain,
    fun hK q hq ↦ ?_⟩⟩
  · obtain ⟨p', rfl⟩ := hlift p
    obtain ⟨q, rfl, hq⟩ := h.domain.exists_colimit hK p'
    exact ⟨q ≫ r, (Category.assoc _ _ _).symm, (hcolim q).2 hq⟩
  · obtain ⟨q', rfl⟩ := hlift q
    exact (hassoc q').2 (h.preserves_colimit hK q' ((hcolim q').1 hq))
  · obtain ⟨q, hq, hc⟩ := h.domain.exists_colimit hK (p ≫ r)
    obtain ⟨q', hq', rfl⟩ := hcone p q hq
    exact ⟨q', hq', (hcolim q').1 hc⟩
  · exact (hassoc q).1 (h.preserves_colimit hK (q ≫ r) ((hcolim q).2 hq))

/-- Let `r` be a trivial Kan fibration. Then a functor `G` to its source preserves small
`κ`-filtered colimits, and its source and target are as in `IsSmallKappaContinuous`, exactly when
the same holds for `G ≫ r`. -/
theorem isSmallKappaContinuous_comp_trivialKanFibrations_iff (hr : trivialKanFibrations r)
    (G : C ⟶ E) :
    IsSmallKappaContinuous.{u, v, w} (G ≫ r) κ ↔ IsSmallKappaContinuous.{u, v, w} G κ := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  have hcolim {K : SSet.{u}} (q : simplicialRightCone K ⟶ C) :
      IsColimitDiagram (q ≫ G ≫ r) ↔ IsColimitDiagram (q ≫ G) :=
    (Iff.of_eq (congrArg (fun f : simplicialRightCone K ⟶ D ↦ IsColimitDiagram f)
      (Category.assoc q G r).symm)).trans (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalence_of_rlp_monomorphisms hr) _)
  exact ⟨fun h ↦ ⟨h.domain, inferInstance, fun hK q hq ↦
      (hcolim q).1 (h.preserves_colimit hK q hq)⟩,
    fun h ↦ ⟨h.domain, inferInstance, fun hK q hq ↦ (hcolim q).2 (h.preserves_colimit hK q hq)⟩⟩

end HigherToposTheory
