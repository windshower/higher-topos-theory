module

import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.SheafPullbackSections
import HigherToposTheory.Chapter7.SheafSliceLimits

/-!
# Fibres of morphisms of sheaves over a section

Let `f : F ⟶ G` be a morphism of sheaves of spaces on `X` and `s` a global section of `G`. The
section is a morphism from a final sheaf `t`, and pullback along it gives the fibre `t ×_G F`. We
check two consequences of the pullback squares.

* If the class of `s` in `π₀ G(X)` is the image of a component of `F(X)`, then the fibre has a
  global section over this component.
* The pullback of the cotensor of `f` by the sphere `∂Δ[n]` in the slice over `G` is a limit cone in
  `Shv(X)` on the constant diagram at the fibre, that is, its cotensor by the sphere.
-/

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories Opposite SSet
  TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SlicePullbackSquares

variable {X : Type (u + 1)} [TopologicalSpace X]
  {G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}

private instance (n : ℕ) : FunctorToTypes.Small.{u} (∂Δ[n] : SSet.{u + 1}) := by
  intro d
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ((∂Δ[n] : SSet.{u + 1}).obj d)
  exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin m) ≃ Fin m).symm)

/-- **Global sections of a fibre.** The fibre `E` of an object `x` of the slice over `G` over a
global section `s` of `G` has a morphism `q : E ⟶ x` such that every component of `x(X)` over the
class of `s` is the image of a component of `E(X)`. -/
theorem exists_fibre_sections
    (x : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))) _⦋0⦌) (s : (sheafSections G ⊤) _⦋0⦌) :
    ∃ (E : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (q : Edge E ((simplicialOvercategoryProjection (SSet.const G)).app (op ⦋0⦌) x)),
      ∀ z, mapπ₀ (sheafSectionsMap (overVertexEdgeStruct G x) ⊤) z = π₀.mk s →
        ∃ m, mapπ₀ (sheafSectionsMap q ⊤) m = z := by
  obtain ⟨t, -, h, p, hp⟩ := exists_edge_isFinal_sheafSections_top G s
  obtain ⟨P⟩ := nonempty_slicePullback isCartesianFibration_arrowTarget_sheavesOfSpace_spaces h
  refine ⟨_, P.edge x, fun z hz ↦ ?_⟩
  obtain ⟨m, -, hm⟩ := P.exists_π₀_sheafSections_object x (π₀.mk p) z (hp.trans hz.symm)
  exact ⟨m, hm⟩

/-- **Spheres in a fibre.** For a final sheaf `t` and `h : t ⟶ G`, the fibre over `h` of the
cotensor of `x` by `∂Δ[n]` over `G` is the cotensor of the fibre by `∂Δ[n]` in `Shv(X)`. -/
theorem exists_fibre_sphereCotensor {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) (h : Edge t G)
    (x : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))) _⦋0⦌) (n : ℕ) :
    ∃ (P : SlicePullback (SSet.const t) (SSet.const G) (SSet.yonedaEquiv.symm h.edge))
      (q : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const G)),
      HigherToposTheory.simplicialJoinInr _ _ ≫ q = SSet.const x ∧ IsLimitDiagram q ∧
        HigherToposTheory.simplicialJoinInr _ _ ≫ q ≫ P.functor ≫
            simplicialOvercategoryProjection _ =
          SSet.const ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
            (P.functor.app (op ⦋0⦌) x)) ∧
        IsLimitDiagram (q ≫ P.functor ≫ simplicialOvercategoryProjection _) := by
  obtain ⟨P⟩ := nonempty_slicePullback isCartesianFibration_arrowTarget_sheavesOfSpace_spaces h
  obtain ⟨q, hq, hlim⟩ := exists_limitDiagram_overcategory_sheavesOfSpace G
    (SSet.const x : (∂Δ[n] : SSet.{u + 1}) ⟶ _)
  refine ⟨P, q, hq, hlim, ?_, P.isLimitDiagram_comp_functor_projection ht hlim⟩
  rw [← Category.assoc, hq, SSet.const_comp]
  rfl

end HigherToposTheory.Examples.SlicePullbackSquares
