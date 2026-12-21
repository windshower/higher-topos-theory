module

import HigherToposTheory

#check HigherToposTheory.hasSmallKappaFilteredColimits_pi
#check HigherToposTheory.isKappaCompactObject_pi_of_projections
#check HigherToposTheory.hasSmallKappaFilteredColimits_and_isKappaCompactObject_pi

open CategoryTheory Limits Opposite SSet
open scoped Cardinal Simplicial

namespace HigherToposTheory

-- Check the original projected cones with the indexing, ambient, and cardinal
-- universes strictly increasing.
example {I : Type 1} {C : I → SSet.{1}} {κ : Cardinal.{2}}
    (hκ : κ.IsRegular) (hI : HasCardinalLT I κ)
    (hC : ∀ i, HasSmallKappaFilteredColimits.{1, 2, 0} (C i) κ)
    (x : (∏ᶜ C) _⦋0⦌)
    (hx : ∀ i, IsKappaCompactObject.{1, 2, 0} κ ((Pi.π C i).app (op ⦋0⦌) x))
    {K : SSet.{1}} [FunctorToTypes.Small.{0} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ ∏ᶜ C)
    (hc : ∀ i, IsColimitDiagram (c ≫ Pi.π C i)) :
    IsColimitDiagram (compactTestCone x c) := by
  exact ((hasSmallKappaFilteredColimits_and_isKappaCompactObject_pi hκ hI hC).2 x hx).2
    hK c ((isColimitDiagram_pi_iff c).2 hc)

end HigherToposTheory
