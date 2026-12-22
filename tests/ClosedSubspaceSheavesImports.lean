module

import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement

/-!
A `module` import of `HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement` gives the direct
image functors, the sheaves trivial on an open subset and the equivalence with the closed
complement. The definition of `W ∪ U` is exposed.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace Topology

universe u

example : List Lean.Name :=
  [``sheafValue_sheafDirectImage, ``IsSheaf.isFinal_bot, ``IsSheaf.opensUnion_comp_iff,
    ``IsSheaf.isIso_restriction_sup, ``closedDirectImage_ι, ``closedRestriction_ι,
    ``sheafValue_closedRestriction, ``closedDirectImage_closedRestriction,
    ``functionSpaceIsoClass_closedRestriction_closedDirectImage,
    ``categoricalEquivalences_closedDirectImage, ``categoricalEquivalences_closedRestriction,
    ``exists_iso_sheafDirectImage_iff, ``isTrivialOn_iff_isFinal_of_isFinal,
    ``nonempty_edge_openSubterminal, ``closedComplement_openSubterminal,
    ``categoricalEquivalences_sheafDirectImage_compl]

example {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] (f : C(Z, X)) (U : Opens X)
    (hf : IsInducing f) (hU : Set.range f = (U : Set X)ᶜ) (W : Opens Z) :
    (opensUnion f U hf hU W : Set X) = f '' W ∪ U := rfl

-- The statement for maps applies to a space in `Type u` through its lift to `Type (u + 1)`.
example {X : Type u} [TopologicalSpace X] (U : Opens X) :
    let U' : Opens (ULift.{u + 1} X) := U.comap ⟨ULift.down, continuous_uliftDown⟩
    ∃ h, categoricalEquivalences (Subcomplex.lift (B := closedComplement (openSubterminal U'))
      (sheafDirectImage (⟨fun z ↦ ⟨z.down.val⟩, continuous_uliftUp.comp
        (continuous_subtype_val.comp continuous_uliftDown)⟩ :
          C(ULift.{u + 1} ↥(U : Set X)ᶜ, ULift.{u + 1} X)) spaces.{u}) h) := by
  refine ⟨_, categoricalEquivalences_lift_sheafDirectImage _ _ ?_ ?_⟩
  · exact Homeomorph.ulift.symm.isInducing.comp
      (IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing)
  · ext x
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.down.property, fun hx ↦ ⟨⟨⟨x.down, hx⟩⟩, rfl⟩⟩
