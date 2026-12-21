module

import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter6.SpacesDescent.IteratedSliceSource
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.UniversalColimits
import all LeanFormalizations.Quasicategories.IteratedOvercategory

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option hygiene false
set_option quotPrecheck false

local notation "P" => (Δ[0] : SSet.{u})

/-- The triangle chart for the actual slice over an edge. Its target restriction
is the projection from the iterated slice over the vertex representing the edge. -/
theorem exists_iteratedSliceOverEdge_target {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    let p := edgeEndpointPoint e 1
    ∃ (c : (leftJoinExtensions p) _⦋0⦌)
      (k : leftJoinExtensions (SSet.const c : P ⟶ leftJoinExtensions p) ⟶
        simplicialOvercategory e),
      overcategoryConeDiagram p c = (simplicialJoinStdIso 0 0).hom ≫ e ∧
      IsIso k ∧ k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared p).hom =
        leftJoinExtensionsProjection (SSet.const c : P ⟶ leftJoinExtensions p) ∧
      ∃ hx : (SSet.const c : P ⟶ leftJoinExtensions p) ≫ leftJoinExtensionsProjection p =
          edgeEndpointPoint e 0,
        k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
          leftJoinExtensionsPostcomp (SSet.const c : P ⟶ leftJoinExtensions p)
            (leftJoinExtensionsProjection p) ≫ eqToHom (congrArg leftJoinExtensions hx) := by
  let p := edgeEndpointPoint e 1
  let j := simplicialJoinStdIso.{u} 0 0
  have hδ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      stdSimplex.δ (0 : Fin 2) := by
    congr 1
    ext i
    fin_cases i
    rfl
  have hr : simplicialJoinInr P P ≫ j.hom ≫ e = p := by
    rw [← Category.assoc, simplicialJoinStdIso_inr, hδ, ← edgeEndpointPoint_one e]
  let c : (leftJoinExtensions p) _⦋0⦌ := Under.homMk (j.hom ≫ e)
    (show simplicialJoinInr P P ≫ (j.hom ≫ e) = p from hr)
  have hc : overcategoryConeDiagram p c = j.hom ≫ e :=
    overcategoryConeDiagram_eq_right p c
  let E := iteratedOvercategoryIso p c
  have hc' : j.inv ≫ overcategoryConeDiagram p c = e := by
    rw [hc, Iso.inv_hom_id_assoc]
  let t : leftJoinExtensions (overcategoryConeDiagram p c) ⟶ leftJoinExtensions e :=
    leftJoinExtensionsRestrict j.inv (overcategoryConeDiagram p c) ≫
      eqToHom (congrArg leftJoinExtensions hc')
  let k := E.hom ≫ t ≫ (simplicialOvercategoryIsoShared e).inv
  let : IsIso (leftJoinExtensionsRestrict j.inv (overcategoryConeDiagram p c)) :=
    isIso_leftJoinExtensionsRestrict j.inv _
  let : IsIso t := inferInstanceAs (IsIso (_ ≫ eqToHom (congrArg leftJoinExtensions hc')))
  refine ⟨c, k, hc, inferInstanceAs (IsIso (E.hom ≫ t ≫ (simplicialOvercategoryIsoShared e).inv)), ?_, ?_⟩
  all_goals
    have hrestriction (δ : P ⟶ Δ[1]) (q : P ⟶ X) (hq : δ ≫ e = q) :
        simplicialOvercategoryRestrict (p := e) (r := q) δ hq ≫
          (simplicialOvercategoryIsoShared q).hom =
        (simplicialOvercategoryIsoShared e).hom ≫
          leftJoinExtensionsRestrict δ e ≫ eqToHom (congrArg leftJoinExtensions hq) := by
      subst q
      simpa only [eqToHom_refl, Category.comp_id] using simplicialOvercategoryRestrict_isoShared δ e
    have ht (δ : P ⟶ Δ[1]) (r : P ⟶ simplicialJoin P P) (hface : δ ≫ j.inv = r)
        (q : P ⟶ X) (hq : δ ≫ e = q) (hrq : r ≫ overcategoryConeDiagram p c = q) :
        t ≫ leftJoinExtensionsRestrict δ e ≫ eqToHom (congrArg leftJoinExtensions hq) =
        leftJoinExtensionsRestrict r (overcategoryConeDiagram p c) ≫
          eqToHom (congrArg leftJoinExtensions hrq) := by
      dsimp only [t]
      rw [Category.assoc, ← Category.assoc (eqToHom (congrArg leftJoinExtensions hc')),
        leftJoinExtensionsRestrict_eqToHom, Category.assoc, eqToHom_trans]
      have hcomp := leftJoinExtensionsRestrict_comp δ j.inv (overcategoryConeDiagram p c)
      have transport {a b : P ⟶ simplicialJoin P P} (h : a = b) :
          leftJoinExtensionsRestrict a (overcategoryConeDiagram p c) ≫
            eqToHom (congrArg leftJoinExtensions (congrArg (· ≫ overcategoryConeDiagram p c) h)) =
          leftJoinExtensionsRestrict b (overcategoryConeDiagram p c) := by
        subst b
        simp
      rw [← transport hface, hcomp]
      simp only [Category.assoc, eqToHom_trans]
      exact hc'
  · have hface : stdSimplex.δ (0 : Fin 2) ≫ j.inv = simplicialJoinInr P P := by
      rw [← hδ, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change (E.hom ≫ t ≫ (simplicialOvercategoryIsoShared e).inv) ≫ _ ≫
      (simplicialOvercategoryIsoShared p).hom = _
    rw [Category.assoc, overEdgeToTarget, hrestriction]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [ht _ _ hface _ (edgeEndpointPoint_one e).symm (simplicialJoinInr_overcategoryConeDiagram p c)]
    exact iteratedOvercategoryIso_hom_comp_restrict p c
  · have hi : simplicialJoinInl P P ≫ j.hom = stdSimplex.δ (1 : Fin 2) := by
      rw [simplicialJoinStdIso_inl]
      congr 1
      ext i
      fin_cases i
      rfl
    have hface : stdSimplex.δ (1 : Fin 2) ≫ j.inv = simplicialJoinInl P P := by
      rw [← hi, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hsrc : simplicialJoinInl P P ≫ overcategoryConeDiagram p c = edgeEndpointPoint e 0 := by
      rw [hc, ← Category.assoc, hi, ← edgeEndpointPoint_zero e]
    have hx : (SSet.const c : P ⟶ leftJoinExtensions p) ≫ leftJoinExtensionsProjection p =
        edgeEndpointPoint e 0 := (iteratedSliceSource_point p c).symm.trans hsrc
    refine ⟨hx, ?_⟩
    change (E.hom ≫ t ≫ (simplicialOvercategoryIsoShared e).inv) ≫ _ ≫
      (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom = _
    rw [Category.assoc, overEdgeToSource, hrestriction]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [ht _ _ hface _ (edgeEndpointPoint_zero e).symm hsrc, ← iteratedSliceSource_projection p c]
    simp only [Category.assoc, eqToHom_trans]
    rfl

/-- A diagram in the iteration of the target slice has exactly the original
target restriction when the cone vertex represents the specified edge. -/
theorem exists_overEdge_lift_of_iteratedSlice {T X : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (q : P ⟶ leftJoinExtensions (edgeEndpointPoint e 1))
    (hq : overcategoryConeDiagram (edgeEndpointPoint e 1) (SSet.yonedaEquiv q) =
      (simplicialJoinStdIso 0 0).hom ≫ e)
    (d : T ⟶ leftJoinExtensions q) :
    ∃ k : T ⟶ simplicialOvercategory e,
      k ≫ overEdgeToTarget e = d ≫ leftJoinExtensionsProjection q ≫
        (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).inv := by
  obtain ⟨c, k, hc, _, hk, _⟩ := exists_iteratedSliceOverEdge_target e
  have hv : SSet.yonedaEquiv q = c := by
    apply Under.UnderMorphism.ext
    rw [← overcategoryConeDiagram_eq_right, ← overcategoryConeDiagram_eq_right, hq, hc]
  have hq' : q = SSet.const c := by
    apply SSet.yonedaEquiv.injective
    rwa [SSet.yonedaEquiv_const]
  subst q
  refine ⟨d ≫ k, ?_⟩
  apply (cancel_mono (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom).1
  simp only [Category.assoc, hk, Iso.inv_hom_id, Category.comp_id]

end
end HigherToposTheory
