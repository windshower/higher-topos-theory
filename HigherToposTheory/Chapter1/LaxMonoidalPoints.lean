module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Points of the unit under a lax monoidal functor

Call a map `𝟙_ C ⟶ X` a point of `X`. Two points `p` and `q` pair to the point
`(λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q)` of `X ⊗ Y`. A lax monoidal functor `F` sends a point `p` to the
point `ε F ≫ F.map p`. The lemma `unitPoint_tensorHom_comp_μ` says that this assignment
respects pairing up to the tensor comparison `μ F`.

The Book applies it to the singular complex functor in `DiscreteNerves` and to the geometric
localizations in `TopologicalEquivalenceCriterion` and `SimplicialGeometricOrdinaryAction`. The
proof is the calculation first written for the
[topological criterion](https://github.com/higher-category-formalization/higher-topos-theory/pull/116).
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

namespace HigherToposTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Pairing the images of two points of the unit under a lax monoidal functor and then applying
the tensor comparison gives the image of their pair. -/
@[reassoc]
theorem unitPoint_tensorHom_comp_μ (F : C ⥤ D) [F.LaxMonoidal] {X Y : C} (p : 𝟙_ C ⟶ X)
    (q : 𝟙_ C ⟶ Y) :
    (λ_ (𝟙_ D)).inv ≫ ((ε F ≫ F.map p) ⊗ₘ (ε F ≫ F.map q)) ≫ μ F X Y =
      ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q)) := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural, ε_tensorHom_comp_μ_assoc,
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, Functor.map_comp]

end HigherToposTheory
