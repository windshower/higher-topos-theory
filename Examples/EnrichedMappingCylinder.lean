module

import HigherToposTheory.Chapter3.EnrichedModel.MappingCylinder
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! A mixed Boolean-to-`Fin 3` arrow moves under enriched descent. -/

open CategoryTheory CategoryTheory.MonoidalCategory HigherToposTheory
open HigherToposTheory.EnrichedMappingCylinder

namespace HigherToposTheory.Examples

noncomputable section

local instance : EnrichedCategory (Type 0) (Discrete PUnit) :=
  enrichedCategoryTypeOfCategory (Discrete PUnit)

local instance : EnrichedCategory (Type 0) (Type 0) :=
  enrichedCategoryTypeOfCategory (Type 0)

private def boolObject : EnrichedFunctor (Type 0) (Discrete PUnit) (Type 0) where
  obj _ := Bool
  map _ _ := ↾fun _ ↦ 𝟙 Bool
  map_id _ := rfl
  map_comp _ _ _ := rfl

private def identityTypes := EnrichedFunctor.id (Type 0) (Type 0)

private def flipBridge : GradedNatTrans (𝟙_ (Center (Type 0))) boolObject
    (boolObject.comp (Type 0) identityTypes) where
  app _ := ↾fun _ ↦ (↾Bool.not : Bool ⟶ Bool)
  naturality _ _ := rfl

private def point : Discrete PUnit := ⟨PUnit.unit⟩

private def mixed : source boolObject point ⟶[(Type 0)] target boolObject (Fin 3) :=
  show Bool ⟶ Fin 3 from ↾fun b ↦ if b then 2 else 0

private def descended := (functorEquiv (E := Type 0) boolObject).symm
  ⟨boolObject, identityTypes, flipBridge⟩

private def descendedMixed : Bool ⟶ Fin 3 :=
  (descended.map (source boolObject point) (target boolObject (Fin 3))) mixed

private def collapsedMixed : Bool ⟶ Fin 3 :=
  ((collapse boolObject).map (source boolObject point) (target boolObject (Fin 3))) mixed

example : descendedMixed false = 2 := rfl

example : collapsedMixed false = 0 := rfl

private def descendedIdentity : Bool ⟶ Bool :=
  (bridge boolObject point ≫ (desc boolObject flipBridge).map
    (source boolObject point) (target boolObject Bool)) PUnit.unit

example : descendedIdentity false = true := by
  have h := ConcreteCategory.congr_hom (bridge_desc boolObject flipBridge point) PUnit.unit
  exact ConcreteCategory.congr_hom (show descendedIdentity = (↾Bool.not : Bool ⟶ Bool) from h) false

end
end HigherToposTheory.Examples
