module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.CoconeRetract

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- An interval joining the two exact cones on the same base gives an edge
in their actual simplicial overcategory. -/
def edgeOfCatInfinityConeInterval {J : SSet.{u+1}}
    (p : J ⟶ ambientOppositeCatInfinity.{u})
    (c d : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
    (hc : simplicialLeftConeDiagram.app J ≫ c = p)
    (hd : simplicialLeftConeDiagram.app J ≫ d = p)
    (T : simplicialJoin (Δ[1] : SSet.{u+1}) J ⟶ ambientOppositeCatInfinity.{u})
    (hs : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 J) ≫ T = c)
    (ht : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 J) ≫ T = d) :
    (simplicialOvercategory p).Edge (leftConeVertex p c hc) (leftConeVertex p d hd) := by
  let L := simplicialOvercategory p
  have hp : simplicialJoinInr (Δ[1] : SSet.{u+1}) J ≫ T = p := by
    change simplicialJoinInr (Δ[0] : SSet.{u+1}) J ≫ c = p at hc
    rw [← hc, ← hs, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  let e := (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨T, hp⟩
  refine Edge.mk (yonedaEquiv e) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, leftConeVertex, simplicialOvercategoryVertexEquiv_symm_apply]
    congr 1
    apply (simplicialOvercategoryHomEquiv p Δ[0]).injective
    apply Subtype.ext
    dsimp only [e]
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hs
  · rw [← stdSimplex.yonedaEquiv_δ_comp, leftConeVertex, simplicialOvercategoryVertexEquiv_symm_apply]
    congr 1
    apply (simplicialOvercategoryHomEquiv p Δ[0]).injective
    apply Subtype.ext
    dsimp only [e]
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ht

end

end HigherToposTheory
