module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteComponentsGoal
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
public import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- A comparison out of a limit cone admits a retraction with a two-simplex
over the actual diagram and with the identity at the chosen cone as long edge. -/
theorem exists_section_of_limitCone_edge {J C : SSet.{u}} [C.Quasicategory]
    (p : J ⟶ C) {x y : (simplicialOvercategory p) _⦋0⦌}
    (hy : IsInfinityLimit p y)
    (e : (simplicialOvercategory p).Edge y x) :
    ∃ r : (simplicialOvercategory p).Edge x y,
      Nonempty (SSet.Edge.CompStruct e r (SSet.Edge.id y)) := by
  let U := simplicialOvercategory p
  let : U.Quasicategory := quasicategory_simplicialOvercategory p
  obtain ⟨h⟩ := ((isInfinityLimit_iff_isHFinal p y).1 hy).isTerminal_homotopyCategory
  let F := (homotopyCategoryIsoEdgeHomotopyCategory U).hom.toFunctor
  obtain ⟨r, hr⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
    (F.map (h.from (SSet.HomotopyCategory.mk x)))
  refine ⟨SSet.Edge.ofTruncated r, ⟨SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac ?_)⟩⟩
  change SSet.Truncated.HomotopyCategory₂.homMk e.toTruncated ≫
    SSet.Truncated.HomotopyCategory₂.homMk r = 𝟙 _
  have he : F.map (SSet.HomotopyCategory.homMk e) =
      SSet.Truncated.HomotopyCategory₂.homMk e.toTruncated :=
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map e
  calc
    _ = F.map (SSet.HomotopyCategory.homMk e) ≫ F.map (h.from (SSet.HomotopyCategory.mk x)) :=
      congrArg₂ CategoryStruct.comp he.symm hr
    _ = F.map (SSet.HomotopyCategory.homMk e ≫ h.from (SSet.HomotopyCategory.mk x)) :=
      (F.map_comp _ _).symm
    _ = F.map (𝟙 (SSet.HomotopyCategory.mk y)) := congrArg F.map (h.hom_ext _ _)
    _ = _ := F.map_id _

noncomputable section


abbrev leftConeVertex {J : SSet.{u+1}} (p : J ⟶ ambientOppositeCatInfinity.{u})
    (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
    (hc : simplicialLeftConeDiagram.app J ≫ c = p) :=
  (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩

set_option backward.isDefEq.respectTransparency false in
private theorem leftConeVertex_projection {J : SSet.{u+1}} (p : J ⟶ ambientOppositeCatInfinity.{u})
    (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
    (hc : simplicialLeftConeDiagram.app J ≫ c = p) :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) (leftConeVertex p c hc) =
      catInfinityCoconeApex c := by
  rw [leftConeVertex, simplicialOvercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
    simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  rfl

/-- The apex edge of an actual morphism between two cones on the same diagram. -/
def catInfinityConeComparisonApexEdge {J : SSet.{u+1}} (p : J ⟶ ambientOppositeCatInfinity.{u})
    (c d : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
    (hc : simplicialLeftConeDiagram.app J ≫ c = p)
    (hd : simplicialLeftConeDiagram.app J ≫ d = p)
    (e : (simplicialOvercategory p).Edge (leftConeVertex p c hc) (leftConeVertex p d hd)) :
    (ambientOppositeCatInfinity.{u}).Edge (catInfinityCoconeApex c) (catInfinityCoconeApex d) :=
  let f := e.map (simplicialOvercategoryProjection p)
  Edge.mk f.edge (f.src_eq.trans (leftConeVertex_projection p c hc))
    (f.tgt_eq.trans (leftConeVertex_projection p d hd))

private theorem joinPointFace {i : Fin 2} :
    AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
  fin_cases i <;> decide

private theorem joinPointInclusion :
    AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by decide

set_option backward.isDefEq.respectTransparency false in
/-- A coherent morphism of cones gives a triangle with both actual legs
at every original vertex. The vertex transports only identify the same
base of the two cones. -/
def catInfinityConeComparisonLegTriangle {J : SSet.{u+1}} (p : J ⟶ ambientOppositeCatInfinity.{u})
    (c d : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
    (hc : simplicialLeftConeDiagram.app J ≫ c = p)
    (hd : simplicialLeftConeDiagram.app J ≫ d = p)
    (e : (simplicialOvercategory p).Edge (leftConeVertex p c hc) (leftConeVertex p d hd))
    (j : J _⦋0⦌) :
    Edge.CompStruct (catInfinityConeComparisonApexEdge p c d hc hd e)
      (Edge.mk (catInfinityCoconeEdge d j).edge (catInfinityCoconeEdge d j).src_eq
        ((catInfinityCoconeEdge d j).tgt_eq.trans (congrArg (fun f : J ⟶ ambientOppositeCatInfinity.{u} ↦ f.app _ j) hd)))
      (Edge.mk (catInfinityCoconeEdge c j).edge (catInfinityCoconeEdge c j).src_eq
        ((catInfinityCoconeEdge c j).tgt_eq.trans (congrArg (fun f : J ⟶ ambientOppositeCatInfinity.{u} ↦ f.app _ j) hc))) := by
  let U := simplicialOvercategory p
  let x := yonedaEquiv.symm e.edge
  let T := (simplicialOvercategoryHomEquiv p (Δ[1] : SSet.{u+1}) x).val
  let a := (yonedaEquiv.symm j : (Δ[0] : SSet.{u+1}) ⟶ J)
  let b := (simplicialJoinStdIso.{u+1} 1 0).inv
  let q := b ≫ simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u+1}) ×ₘ a) ≫ T
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ q = x ≫ simplicialOvercategoryProjection p := by
    have hb : stdSimplex.δ (2 : Fin 3) ≫ b = simplicialJoinInl Δ[1] Δ[0] := by
      apply (Iso.comp_inv_eq _).2
      rw [simplicialJoinStdIso_inl, joinPointInclusion]
      rfl
    rw [show q = b ≫ simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u+1}) ×ₘ a) ≫ T from rfl,
      ← Category.assoc, ← Category.assoc, hb, simplicialJoinInl_naturality,
      Category.id_comp]
    exact (simplicialOvercategoryProjection_homEquiv p x).symm
  have hf (i : Fin 2) (k : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
      (hk : simplicialLeftConeDiagram.app J ≫ k = p)
      (he : U.δ i e.edge = leftConeVertex p k hk) :
      stdSimplex.δ i.castSucc ≫ q =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ a) ≫ k := by
    have hj : stdSimplex.δ i.castSucc ≫ b = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) := by
      apply (Iso.comp_inv_eq _).2
      rw [Category.assoc]
      symm
      apply (Iso.inv_comp_eq _).2
      have h := simplicialJoinStdIso_naturality.{u+1} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
      rw [joinPointFace, CategoryTheory.Functor.map_id (SSet.stdSimplex : SimplexCategory ⥤ SSet.{u+1})] at h
      exact h
    have hx : stdSimplex.δ i ≫ x =
        (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨k, hk⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, ← simplicialOvercategoryVertexEquiv_symm_apply]
      simpa only [x, Equiv.apply_symm_apply] using he
    have hT : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 J) ≫ T = k := by
      rw [← simplicialOvercategoryHomEquiv_naturality, hx, Equiv.apply_symm_apply]
    dsimp only [q]
    rw [← Category.assoc, ← Category.assoc, hj]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, prod_comp, Category.comp_id, Category.id_comp]
    rw [← show (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ a) ≫ (stdSimplex.δ i ×ₘ 𝟙 J) =
      stdSimplex.δ i ×ₘ a by rw [prod_comp, Category.id_comp, Category.comp_id],
      Functor.map_comp, Category.assoc, hT]
  refine Edge.CompStruct.mk (yonedaEquiv q) ?_ ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change yonedaEquiv (stdSimplex.δ ((0 : Fin 2).castSucc) ≫ q) = _
    rw [hf 0 d hd e.tgt_eq]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change yonedaEquiv (stdSimplex.δ ((1 : Fin 2).castSucc) ≫ q) = _
    rw [hf 1 c hc e.src_eq]
    rfl

end

end HigherToposTheory
