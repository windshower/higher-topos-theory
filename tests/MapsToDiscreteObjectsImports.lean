module

import HigherToposTheory.Chapter6.MapsToDiscreteObjects

/-!
A `module` import of `HigherToposTheory.Chapter6.MapsToDiscreteObjects` exposes its public
declarations, and morphisms from a constant cone can be built and transported with it alone.
-/

open CategoryTheory HigherToposTheory SSet Opposite
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

example : List Lean.Name :=
  [``IsColimitDiagram.homMk_eq_of_isTruncatedObject, ``homMk_map_comp_homMk_colimitConeLeg,
    ``colimitConeLeg_edge, ``IsEffectiveEpimorphism.injective_homMk_comp,
    ``HasTrivialHomotopyGroup.exists_map_evaluation_comp_eq,
    ``HasTrivialHomotopyGroup.injective_constantSpheres_comp,
    ``HasTrivialHomotopyGroup.exists_isConstantConeMorphism,
    ``IsNConnective.hasTrivialHomotopyGroup,
    ``IsLimitDiagram.exists_isConstantConeMorphism, ``IsConstantConeMorphism.homMk_apexEdge_comp,
    ``IsConstantConeMorphism.yonedaEquiv_symm_apexEdge_edge,
    ``IsConstantConeMorphism.apexEdge_comp_edge]

/-- The identity of a constant cone. -/
theorem isConstantConeMorphism_const {C S : SSet.{u}} (x : C _⦋0⦌) :
    IsConstantConeMorphism (S := S) x (SSet.const x) (SSet.const x) :=
  ⟨SSet.comp_const _ _, SSet.comp_const _ _⟩

-- After a functor, the edge between the cone points is still a section of the legs.
example {C D S : SSet.{u}} (F : C ⟶ D) {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (k : S _⦋0⦌)
    {ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q ≫ F))
      (F.app (op ⦋0⦌) x)}
    (hev : SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q ≫ F) :
    homMk (h.comp F).apexEdge ≫ homMk ev = 𝟙 _ :=
  (h.comp F).homMk_apexEdge_comp k hev
