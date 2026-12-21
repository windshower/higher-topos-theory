module

import HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter2.SliceEquivalences
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import LeanFormalizations.Quasicategories.CategoricalInverses

open CategoryTheory HomotopicalAlgebra SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace OriginalReindexingContract

local notation "Sl" => KanSliceBaseChange.nerve

/-- The remaining functor comparison for a supplied reindexing. The intended
witnesses are the original slice comparisons at the fibrational representative,
with any change of endpoint encoded by equivalences of the actual slices. -/
structure Comparison (e : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (g : simplicialOvercategory (edgeEndpointPoint e 1) ⟶
      simplicialOvercategory (edgeEndpointPoint e 0)) where
  X : SSet.{u}
  Y : SSet.{u}
  f : X ⟶ Y
  fibration : Fibration f
  source : Sl X ⟶ simplicialOvercategory (edgeEndpointPoint e 0)
  target : Sl Y ⟶ simplicialOvercategory (edgeEndpointPoint e 1)
  sourceEquivalence : SSet.categoricalEquivalences source
  targetEquivalence : SSet.categoricalEquivalences target
  compatibility : AreHomotopic (KanSliceBaseChange.nervePullback f ≫ source) (target ≫ g)

theorem Comparison.preserves {K : SSet.{u + 1}} {e : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    {g : simplicialOvercategory (edgeEndpointPoint e 1) ⟶
      simplicialOvercategory (edgeEndpointPoint e 0)} (c : Comparison e g)
    {q : simplicialRightCone K ⟶ simplicialOvercategory (edgeEndpointPoint e 1)}
    (hq : IsColimitDiagram q) : IsColimitDiagram (q ≫ g) := by
  let : Fibration c.f := c.fibration
  let : (simplicialOvercategory (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨r, _, hr⟩ := (SSet.categoricalEquivalences_iff_exists_inverse c.target).1
    c.targetEquivalence
  have hr : AreHomotopic (r ≫ c.target) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  have hqr : IsColimitDiagram (q ≫ r) := by
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences c.targetEquivalence (q ≫ r)).1
    apply (isColimitDiagram_iff_of_areHomotopic (p := (q ≫ r) ≫ c.target) (q := q) _).2 hq
    simpa only [Category.assoc, Category.comp_id] using hr.comp_left q
  have hp := KanSliceBaseChange.isColimitDiagram_comp_nervePullback c.f hqr
  have hpc := (isColimitDiagram_comp_iff_of_categoricalEquivalences c.sourceEquivalence _).2 hp
  have hcomp : AreHomotopic
      (((q ≫ r) ≫ KanSliceBaseChange.nervePullback c.f) ≫ c.source) (q ≫ g) := by
    have h₁ := c.compatibility.comp_left (q ≫ r)
    have h₂ := (hr.comp_right g).comp_left q
    have h₃ : AreHomotopic ((q ≫ r) ≫ c.target ≫ g) (q ≫ g) := by
      simpa only [Category.assoc, Category.comp_id, Category.id_comp] using h₂
    simpa only [Category.assoc] using h₁.trans h₃
  exact (isColimitDiagram_iff_of_areHomotopic hcomp).1 hpc

/-- Closing the comparison contract at every original edge suffices for
clause (1), using the Book's original reindexing and smallness bound. -/
theorem smallUniversality
    (h : ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
      (g : simplicialOvercategory (edgeEndpointPoint e 1) ⟶
        simplicialOvercategory (edgeEndpointPoint e 0)),
      (slicePullbackCorrespondence e).IsAssociatedRight g → Nonempty (Comparison e g)) :
    HasSmallUniversalColimits.{u + 1, u} spaces.{u} := by
  intro K _
  refine hasUniversalColimitsOfShape_iff_slicePullback.2
    ⟨spaces_arrowTarget_isCartesianFibration, ?_⟩
  intro e g hg q hq
  obtain ⟨c⟩ := h e g hg
  exact c.preserves hq

end OriginalReindexingContract

namespace OriginalReindexingContract

open MorphismProperty

end OriginalReindexingContract
