module

import all HigherToposTheory.Chapter6.SpacesDescent.OriginalEdgeRestrictions
import all HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleSourceRestriction

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

theorem targetPoint_eq_of_overEdgeVertex {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (p : (Δ[0] : SSet.{u}) ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌)
    (hc : overcategoryConeDiagram p c = (simplicialJoinStdIso 0 0).hom ≫ e) :
    p = edgeEndpointPoint e 1 := by
  have hδ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      stdSimplex.δ (0 : Fin 2) := by
    congr 1
    ext i
    fin_cases i
    rfl
  rw [← simplicialJoinInr_overcategoryConeDiagram p c, hc, ← Category.assoc, edgeEndpointPoint_one]
  exact congrArg (· ≫ e)
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 0 0).trans hδ)

private theorem exists_overEdge_lift_fromPoint {T X : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (p : (Δ[0] : SSet.{u}) ⟶ X)
    (h₁ : p = edgeEndpointPoint e 1)
    (q : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)
    (hq : overcategoryConeDiagram p (SSet.yonedaEquiv q) = (simplicialJoinStdIso 0 0).hom ≫ e)
    (d : T ⟶ leftJoinExtensions q) :
    ∃ k : T ⟶ simplicialOvercategory e,
      k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        d ≫ leftJoinExtensionsProjection q ≫ eqToHom (congrArg leftJoinExtensions h₁) ∧
      ∃ h₀ : q ≫ leftJoinExtensionsProjection p = edgeEndpointPoint e 0,
        k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
          d ≫ leftJoinExtensionsPostcomp q (leftJoinExtensionsProjection p) ≫
            eqToHom (congrArg leftJoinExtensions h₀) := by
  subst p
  obtain ⟨k, ht, h₀, hs⟩ := exists_overEdge_lift_both_restrictions e q hq d
  refine ⟨k, ?_, h₀, ?_⟩
  · simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eqToHom_refl] using
      congrArg (· ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom) ht
  · simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (· ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom) hs

/-- The same strict triangle gives a coherent diagram over the given edge
with the actual two comparisons as restrictions. -/
theorem strictTriangle_overEdge {D : Type u} [Category.{u} D] [SimplicialCategory D] {x y : D}
    (F : EnrichedOver.Fibers SSet.{u} x) (G : EnrichedOver.Fibers SSet.{u} y) (f : x ⟶ y)
    (e : (Δ[1] : SSet.{u}) ⟶ SimplicialNerve D)
    (h₁ : EnrichedOver.nervePoint.{u,u} y = edgeEndpointPoint e 1) :
    letI := F.enrichment
    letI := G.enrichment
    let p := EnrichedOver.nervePoint.{u,u} y
    let q := EnrichedOver.nervePoint.{u,u} (Over.mk f) ≫ G.nerveComparison
    (overcategoryConeDiagram p (SSet.yonedaEquiv q) = (simplicialJoinStdIso 0 0).hom ≫ e) →
    ∃ k : SimplicialNerve (Over x) ⟶ simplicialOvercategory e,
      k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        SimplicialNerve.map (strictPostcompose F G f) ≫ G.nerveComparison ≫
          eqToHom (congrArg leftJoinExtensions h₁) ∧
      ∃ h₀ : EnrichedOver.nervePoint.{u,u} x = edgeEndpointPoint e 0,
        k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
          F.nerveComparison ≫ eqToHom (congrArg leftJoinExtensions h₀) := by
  let := F.enrichment
  let := G.enrichment
  let q := EnrichedOver.nervePoint.{u,u} (Over.mk f) ≫ G.nerveComparison
  let d := strictIteratedNerveComparison F G f
  let h := G.nerveComparison_point_projection (Over.mk f)
  dsimp only
  intro hq
  obtain ⟨k, ht, hx, hs⟩ := exists_overEdge_lift_fromPoint e (EnrichedOver.nervePoint y) h₁ q hq d
  refine ⟨k, ht.trans ?_, h.symm.trans hx, hs.trans ?_⟩
  · rw [← Category.assoc d, strictIteratedNerveComparison_projection, Category.assoc]
  · have hs' := congrArg (· ≫ eqToHom (congrArg leftJoinExtensions (h.symm.trans hx)))
      (strictIteratedNerveComparison_source F G f)
    simp only [Category.assoc, eqToHom_trans] at hs'
    exact hs'

end
end HigherToposTheory
