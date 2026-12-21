module

import all HigherToposTheory.Chapter6.SpacesDescent.OriginalEdgeTarget
import all HigherToposTheory.Chapter6.SliceConnectivity

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem endpointPostcomp_restrict {A B C D : SSet.{u}}
    (k : A ⟶ B) (q : B ⟶ C) (F : C ⟶ D) {z : A ⟶ C} {r : A ⟶ D}
    (hs : k ≫ q = z) (ht : k ≫ (q ≫ F) = r) :
    simplicialOvercategoryPostcomp q F ≫ simplicialOvercategoryRestrict k ht =
      simplicialOvercategoryRestrict k hs ≫ simplicialOvercategoryPostcomp z F ≫
        eqToHom (congrArg simplicialOvercategory
          ((congrArg (· ≫ F) hs.symm).trans ((Category.assoc k q F).trans ht))) := by
  subst z
  subst r
  rw [overcategoryPostcomp_restrict, overcategoryPostcomp_restrict_assoc]

/-- The actual endpoint point of a coherent edge commutes with changing
the ambient simplicial set. -/
theorem edgeEndpointPoint_comp {C D : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C)
    (a : C ⟶ D) (i : Fin 2) : edgeEndpointPoint e i ≫ a = edgeEndpointPoint (e ≫ a) i := by
  fin_cases i
  · change edgeEndpointPoint e 0 ≫ a = edgeEndpointPoint (e ≫ a) 0
    simp only [edgeEndpointPoint_zero, Category.assoc]
  · change edgeEndpointPoint e 1 ≫ a = edgeEndpointPoint (e ≫ a) 1
    simp only [edgeEndpointPoint_one, Category.assoc]

/-- Transporting a coherent diagram over an edge commutes with restriction
to the original source. -/
theorem overEdgeToSource_postcomp {C D : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C)
    (a : C ⟶ D) :
    simplicialOvercategoryPostcomp e a ≫ overEdgeToSource (e ≫ a) =
      overEdgeToSource e ≫ simplicialOvercategoryPostcomp (edgeEndpointPoint e 0) a ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_comp e a 0)) :=
  endpointPostcomp_restrict (stdSimplex.δ (1 : Fin 2)) e a (edgeVertex_δ_one e) (edgeVertex_δ_one (e ≫ a))

/-- Transporting a coherent diagram over an edge commutes with restriction
to the original target. -/
theorem overEdgeToTarget_postcomp {C D : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C)
    (a : C ⟶ D) :
    simplicialOvercategoryPostcomp e a ≫ overEdgeToTarget (e ≫ a) =
      overEdgeToTarget e ≫ simplicialOvercategoryPostcomp (edgeEndpointPoint e 1) a ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_comp e a 1)) :=
  endpointPostcomp_restrict (stdSimplex.δ (0 : Fin 2)) e a (edgeVertex_δ_zero e) (edgeVertex_δ_zero (e ≫ a))

/-- The canonical slice isomorphism and ambient postcomposition preserve
the specified identification of the endpoint point. -/
theorem slicePointComparison_transport {C D : SSet.{u}} {p p' : (Δ[0] : SSet.{u}) ⟶ C}
    (h : p = p') (a : C ⟶ D) {v : (Δ[0] : SSet.{u}) ⟶ D} (h' : p' ≫ a = v) :
    eqToHom (congrArg leftJoinExtensions h) ≫ (simplicialOvercategoryIsoShared p').inv ≫
      simplicialOvercategoryPostcomp p' a ≫ eqToHom (congrArg simplicialOvercategory h') =
    (simplicialOvercategoryIsoShared p).inv ≫ simplicialOvercategoryPostcomp p a ≫
      eqToHom (congrArg simplicialOvercategory ((congrArg (· ≫ a) h).trans h')) := by
  subst p'
  rw [eqToHom_refl, Category.id_comp]

end
end HigherToposTheory
