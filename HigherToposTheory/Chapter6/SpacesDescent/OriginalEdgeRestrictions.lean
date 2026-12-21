module

import all HigherToposTheory.Chapter6.SpacesDescent.OriginalEdgeTarget

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The coherent triangle diagram reconstructed in the slice over the
supplied edge has its source and target restrictions simultaneously. -/
theorem exists_overEdge_lift_both_restrictions {T X : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (q : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions (edgeEndpointPoint e 1))
    (hq : overcategoryConeDiagram (edgeEndpointPoint e 1) (SSet.yonedaEquiv q) =
      (simplicialJoinStdIso 0 0).hom ≫ e)
    (d : T ⟶ leftJoinExtensions q) :
    ∃ k : T ⟶ simplicialOvercategory e,
      k ≫ overEdgeToTarget e = d ≫ leftJoinExtensionsProjection q ≫
        (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).inv ∧
      ∃ h : q ≫ leftJoinExtensionsProjection (edgeEndpointPoint e 1) = edgeEndpointPoint e 0,
        k ≫ overEdgeToSource e =
          d ≫ leftJoinExtensionsPostcomp q (leftJoinExtensionsProjection (edgeEndpointPoint e 1)) ≫
            eqToHom (congrArg leftJoinExtensions h) ≫
            (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).inv := by
  obtain ⟨c, k, hc, _, ht, h, hs⟩ := exists_iteratedSliceOverEdge_target e
  have hv : SSet.yonedaEquiv q = c := by
    apply Under.UnderMorphism.ext
    rw [← overcategoryConeDiagram_eq_right, ← overcategoryConeDiagram_eq_right, hq, hc]
  have hq' : q = SSet.const c := by
    apply SSet.yonedaEquiv.injective
    rwa [SSet.yonedaEquiv_const]
  subst q
  refine ⟨d ≫ k, ?_, h, ?_⟩
  · apply (cancel_mono (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom).1
    simp only [Category.assoc, ht, Iso.inv_hom_id, Category.comp_id]
  · apply (cancel_mono (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom).1
    simp only [Category.assoc, hs, Iso.inv_hom_id, Category.comp_id]

end
end HigherToposTheory
