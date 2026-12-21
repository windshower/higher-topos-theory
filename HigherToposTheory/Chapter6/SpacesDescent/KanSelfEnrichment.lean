module

import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import all Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import all Mathlib.CategoryTheory.Functor.FunctorHom
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

open CategoryTheory MonoidalCategory MonoidalClosed SSet

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped MonoidalClosed

private abbrev nativeEnrichment : EnrichedCategory SSet.{u} SSet.{u} :=
  SimplicialObject.instSimplicialCategorySSet.toEnrichedCategory

/-- The cartesian closed enrichment and the simplicial-object enrichment
have the same composition on the actual internal Hom. -/
theorem kanSelfEnrichment_comp (x y z : SSet.{u}) :
    @eComp SSet.{u} _ _ SSet.{u} nativeEnrichment x y z = MonoidalClosed.comp x y z := by
  apply uncurry_injective
  rw [MonoidalClosed.comp_eq, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨t, a, b⟩
  change (FunctorToTypes.functorHomEquiv x _ z
    (@eComp SSet.{u} _ _ SSet.{u} nativeEnrichment x y z)).app d (t, (a,b)) =
      (MonoidalClosed.compTranspose x y z).app d (t, (a,b))
  rw [FunctorToTypes.functorHomEquiv_apply_app, MonoidalClosed.compTranspose_eq]
  rfl

end
end HigherToposTheory
