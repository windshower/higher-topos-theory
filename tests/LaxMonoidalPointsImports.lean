module

import HigherToposTheory.Chapter1.LaxMonoidalPoints

open CategoryTheory MonoidalCategory Functor.LaxMonoidal HigherToposTheory

/-- The narrow import exposes the reassociated form. It recovers the composite form used in
`DiscreteNerves` and `TopologicalEquivalenceCriterion`, where a map follows the paired point. -/
example {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] {X Y Z : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (m : X ⊗ Y ⟶ Z) :
    ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q) ≫ m) =
      (λ_ (𝟙_ D)).inv ≫ ((ε F ≫ F.map p) ⊗ₘ (ε F ≫ F.map q)) ≫ μ F X Y ≫ F.map m := by
  rw [unitPoint_tensorHom_comp_μ_assoc, ← Functor.map_comp, Category.assoc]

example : List Lean.Name :=
  [``HigherToposTheory.unitPoint_tensorHom_comp_μ,
    ``HigherToposTheory.unitPoint_tensorHom_comp_μ_assoc]
