module

import all HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleNerveSource

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}

private theorem leftJoinTransport_app {K X : V} {p q : K ⟶ X} (h : p = q)
    (n : SimplexCategoryᵒᵖ) (a : (leftJoinExtensions p).obj n) :
    ((eqToHom (congrArg leftJoinExtensions h)).app n a).right = a.right := by
  subst q
  rfl

variable {D : Type u} [Category.{u} D] [SimplicialCategory D] {x y : D}
  (F : EnrichedOver.Fibers V x) (G : EnrichedOver.Fibers V y) (f : x ⟶ y)

local notation "H" => EnrichedOver.Fibers.ofHasPullbacks V (Over.mk f)

/-- The whole coherent source restriction of the actual iterated strict
triangle is the original strict slice nerve comparison. -/
theorem strictIteratedNerveComparison_source :
    letI := F.enrichment
    letI := G.enrichment
    let q := EnrichedOver.nervePoint.{u,u} (Over.mk f) ≫ G.nerveComparison
    let π := leftJoinExtensionsProjection (EnrichedOver.nervePoint.{u,u} y)
    let h := G.nerveComparison_point_projection (Over.mk f)
    strictIteratedNerveComparison F G f ≫ leftJoinExtensionsPostcomp q π ≫
      eqToHom (congrArg leftJoinExtensions h) = F.nerveComparison := by
  let := F.enrichment
  let := G.enrichment
  let := (H).enrichment
  let q := EnrichedOver.nervePoint.{u,u} (Over.mk f) ≫ G.nerveComparison
  let π := leftJoinExtensionsProjection (EnrichedOver.nervePoint.{u,u} y)
  let h := G.nerveComparison_point_projection (Over.mk f)
  let t := SimplicialNerve.map (strictTriangle F G f)
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  apply Under.UnderMorphism.ext
  let w := (leftJoinExtensionsPostcomp q π).app n ((strictIteratedNerveComparison F G f).app n a)
  change ((eqToHom (congrArg leftJoinExtensions h)).app n w).right = _
  rw [leftJoinTransport_app h n w]
  change (((H).nerveComparison.app n (t.app n a)).right ≫ G.nerveComparison) ≫ π = _
  rw [Category.assoc, G.nerveComparison_projection, (H).nerveComparison_app_right]
  erw [F.nerveComparison_app_right n a]
  rw [← SSet.yonedaEquiv_symm_comp a t]
  have hr : (SSet.yonedaEquiv.symm a ≫ t) ×ₘ 𝟙 (Δ[0] : V) =
      (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[0] : V)) ≫ (t ×ₘ 𝟙 (Δ[0] : V)) := by
    change (SSet.yonedaEquiv.symm a ≫ t, 𝟙 (Δ[0] : V)) = (_, 𝟙 _ ≫ 𝟙 _)
    rw [Category.id_comp]
  rw [hr, Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun k => simplicialJoinBifunctor.map
    (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[0] : V)) ≫ k) (strictTriangle_sourceNerveCone F G f)

end
end HigherToposTheory
