module

public import HigherToposTheory.Chapter3.EnrichedModel.MappingCylinder
public import LeanFormalizations.Quasicategories.SimplicialEnrichedCollage
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# The mapping cylinder in simplicial enrichment

The generic enriched cylinder and the pinned simplicial collage use the same original
mixed Hom and identity. Their choices of the empty reverse Hom are uniquely isomorphic.
-/

@[expose] public section

noncomputable section

namespace HigherToposTheory.EnrichedMappingCylinder

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LeanFormalizations.Quasicategories

universe u c d

variable {C : Type c} {D : Type d}
variable [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
variable (F : EnrichedFunctor SSet.{u} C D)

set_option backward.isDefEq.respectTransparency false

/-- The simplicial comparison is the identity on the source, target, and forward mixed Homs. -/
def toSimplicial : EnrichedFunctor SSet.{u} (EnrichedMappingCylinder F) (SimplicialEnrichedCollage F) where
  obj
    | .inl a => SimplicialEnrichedCollage.source F a
    | .inr b => SimplicialEnrichedCollage.target F b
  map
    | .inl _, .inl _ => 𝟙 _
    | .inl _, .inr _ => 𝟙 _
    | .inr _, .inl _ => initial.to _
    | .inr _, .inr _ => 𝟙 _
  map_id := by
    rintro (a | a)
    all_goals exact Category.comp_id _
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals try first
      | exact (zeroTensor _).hom_ext _ _
      | exact (tensorZero _).hom_ext _ _
    all_goals
      erw [id_tensorHom_id, Category.comp_id]

/-- The inverse simplicial comparison uses the unique map out of the pinned empty Hom. -/
def fromSimplicial : EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage F) (EnrichedMappingCylinder F) where
  obj
    | .inl a => source F a
    | .inr b => target F b
  map
    | .inl _, .inl _ => 𝟙 _
    | .inl _, .inr _ => 𝟙 _
    | .inr _, .inl _ => SimplicialEnrichedCollage.emptyIsInitial.to _
    | .inr _, .inr _ => 𝟙 _
  map_id := by
    rintro (a | a)
    all_goals exact Category.comp_id _
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals try first
      | exact (SimplicialEnrichedCollage.emptyIsInitial.isInitialObj (tensorRight _) _).hom_ext _ _
      | exact (SimplicialEnrichedCollage.emptyIsInitial.isInitialObj (tensorLeft _) _).hom_ext _ _
    all_goals
      erw [id_tensorHom_id, Category.comp_id]

/-- The comparison and its inverse compose to the identity on the generic cylinder. -/
theorem toSimplicial_comp_fromSimplicial :
    (toSimplicial F).comp SSet.{u} (fromSimplicial F) =
      EnrichedFunctor.id SSet.{u} (EnrichedMappingCylinder F) := by
  refine EnrichedFunctor.ext SSet.{u} (fun x ↦ ?_) (fun x y ↦ ?_)
  · cases x <;> rfl
  · cases x <;> cases y
    all_goals try exact initialIsInitial.hom_ext _ _
    all_goals erw [eqToHom_refl, EnrichedFunctor.comp_map, Category.id_comp]

/-- The inverse and the comparison compose to the identity on the pinned collage. -/
theorem fromSimplicial_comp_toSimplicial :
    (fromSimplicial F).comp SSet.{u} (toSimplicial F) =
      EnrichedFunctor.id SSet.{u} (SimplicialEnrichedCollage F) := by
  refine EnrichedFunctor.ext SSet.{u} (fun x ↦ ?_) (fun x y ↦ ?_)
  · cases x <;> rfl
  · cases x <;> cases y
    all_goals try exact SimplicialEnrichedCollage.emptyIsInitial.hom_ext _ _
    all_goals erw [eqToHom_refl, EnrichedFunctor.comp_map, Category.id_comp]

/-- The comparison identifies the original source inclusion with the pinned inclusion. -/
theorem sourceInclusion_comp_toSimplicial :
    (sourceInclusion F).comp SSet.{u} (toSimplicial F) =
      SimplicialEnrichedCollage.sourceInclusion F := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
  change (𝟙 (a ⟶[SSet.{u}] b) ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _
  erw [eqToHom_refl, Category.id_comp]

/-- The comparison identifies the original target inclusion with the pinned inclusion. -/
theorem targetInclusion_comp_toSimplicial :
    (targetInclusion F).comp SSet.{u} (toSimplicial F) =
      SimplicialEnrichedCollage.targetInclusion F := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
  change (𝟙 (a ⟶[SSet.{u}] b) ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _
  erw [eqToHom_refl, Category.id_comp]

/-- The comparison takes the original mixed identity to the pinned mixed identity. -/
theorem bridge_toSimplicial (a : C) :
    bridge F a ≫ (toSimplicial F).map (source F a) (target F (F.obj a)) =
      SimplicialEnrichedCollage.mixedEdge F a := by
  change eId SSet.{u} (F.obj a) ≫ 𝟙 _ = SimplicialEnrichedCollage.mixedEdge F a
  rw [Category.comp_id]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (SimplicialEnrichedCollage.mixedEdge_precomp F a (F.obj a)) n)
    ((eId SSet.{u} (F.obj a)).app n PUnit.unit)
  have huv := ConcreteCategory.congr_hom
    (NatTrans.congr_app (e_comp_id SSet.{u} (F.obj a) (F.obj a)) n)
    ((SimplicialEnrichedCollage.mixedEdge F a).app n PUnit.unit)
  exact h.symm.trans huv

end HigherToposTheory.EnrichedMappingCylinder
