import HigherToposTheory.Chapter1.HomotopyCategoryAdjunction

open CategoryTheory HigherToposTheory

universe u

namespace HomotopyCategoryAdjunctionExamples
noncomputable section

-- Transposing the identification of the components of a thickened linear order with
-- the order itself gives a simplicial functor into the discrete order. It sends each
-- object of the thickening to its label.
example (J : Type u) [LinearOrder J] (x : SimplicialThickening J) :
    ((simplicialComponentAdjunction.homEquiv (EnrichedCat.of SSet.{u} (SimplicialThickening J))
      (Cat.of J)) (thickeningComponentsIso J).hom).obj x = x.as := by
  rw [simplicialComponentAdjunction_homEquiv]
  exact thickeningComponentsIso_hom_obj x

-- The inclusion is fully faithful, so the component category of a constant enrichment
-- recovers the original category through the counit.
example (D : Cat.{u, u}) : IsIso (simplicialComponentAdjunction.counit.app D) :=
  inferInstance

end
end HomotopyCategoryAdjunctionExamples
