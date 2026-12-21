module

import HigherToposTheory.Chapter3.EnrichedModel.BifibrantFullSubcategories
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Equivalent bifibrant full subcategories of types

The original full inclusion contains the Boolean object, and its target
also contains the two-element finite type with the same localized class.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
open HigherToposTheory.EnrichedModel
open scoped MonoidalClosed

namespace HigherToposTheory.Examples.BifibrantFullSubcategories

noncomputable section

attribute [local instance] enrichedCategory

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)

local instance (X : Type) : IsCofibrant X :=
  (isCofibrant_iff X).2 (trivialModelStructure_cofibration _ (initial.to X))

local instance (X : Type) : IsFibrant X :=
  (isFibrant_iff X).2 (trivialModelStructure_fibration _ (terminal.from X))

private theorem anyAdjunction_isQuillen {F G : Type ⥤ Type} (a : F ⊣ G) :
    IsQuillenAdjunction a := by
  constructor
  · intro X Y f _
    exact (cofibration_iff _).1 (trivialModelStructure_cofibration _ (F.map f))
  · intro X Y f hf
    have : IsIso f := hf.2
    exact ⟨(cofibration_iff _).1 (trivialModelStructure_cofibration _ (F.map f)),
      (weakEquivalence_iff _).1 ((trivialModelStructure_weakEquivalence_iff _ (F.map f)).2 inferInstance)⟩

local instance : (weakEquivalences (Type 0)).IsMonoidal := by
  apply weakEquivalences_isMonoidal (V := Type 0) (fun _ ↦ inferInstance)
  · intro X Y Z f _ hf
    let : IsIso f := (trivialModelStructure_weakEquivalence_iff _ f).1 hf
    exact (trivialModelStructure_weakEquivalence_iff _ (X ◁ f)).2 inferInstance
  · intro X Y Z f _ hf
    let : IsIso f := (trivialModelStructure_weakEquivalence_iff _ f).1 hf
    exact (trivialModelStructure_weakEquivalence_iff _ (f ▷ X)).2 inferInstance

set_option backward.isDefEq.respectTransparency false in
private def typeTensors : EnrichedModelTensors (Type 0) (Type 0) where
  tensor := (curriedTensor (Type 0)).flip
  tensorHom X := ihom.adjunction X
  tensorHomQuillen X := anyAdjunction_isQuillen (ihom.adjunction X)
  hom_naturality {X X' Y S} f a := by
    change curry (f ▷ S ≫ a) = curry a ≫ eHomWhiskerRight (Type 0) f Y
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerRight]
    exact (curry_pre_app f a).symm
  cotensorQuillen S := by
    intro _
    let a := (ihom.adjunction S).ofNatIsoLeft ((BraidedCategory.curriedBraidingNatIso (C := Type 0)).app S)
    exact ⟨ihom S, a, anyAdjunction_isQuillen a⟩
  unitIso := rightUnitorNatIso (Type 0)
  unit_homEquiv _ := rfl

private abbrev sourceObjects : ObjectProperty (Type 0) := fun T ↦ T = Bool
private abbrev targetObjects : ObjectProperty (Type 0) := fun T ↦ T = Bool ∨ T = Fin 2

private theorem orderedObjects : sourceObjects ≤ targetObjects := fun _ h ↦ Or.inl h

private noncomputable def originalIso : (Bool : Type) ≅ (Fin 2 : Type) :=
  finTwoEquiv.symm.toIso

private theorem sameImage :
    ∀ X, targetObjects X → ∃ Y, sourceObjects Y ∧ Nonempty
      ((weakEquivalences (Type 0)).Q.obj Y ≅ (weakEquivalences (Type 0)).Q.obj X) := by
  rintro X (rfl | rfl)
  · exact ⟨Bool, rfl, ⟨Iso.refl _⟩⟩
  · exact ⟨Bool, rfl, ⟨(weakEquivalences (Type 0)).Q.mapIso originalIso⟩⟩

private def boolObject : (bifibrantPart sourceObjects).FullSubcategory :=
  ⟨Bool, rfl, inferInstance, inferInstance⟩

/-- The literal Hom inclusion keeps the actual Boolean transposition. -/
example : ((bifibrantFullSubcategoryInclusion (Type 0) orderedObjects).map
    boolObject boolObject (TypeCat.ofHom Bool.not)).hom true = false :=
  rfl

/-- The canonical inclusion is an enriched weak equivalence. The
finite two-element target is represented by the Boolean object. -/
example : enrichedWeakEquivalences (Type 0)
    (bifibrantFullSubcategoryInclusion (Type 0) orderedObjects) := by
  apply bifibrantFullSubcategoryInclusion_weakEquivalence (Type 0) typeTensors _ sameImage
  · intro X hX
    refine ⟨X, 𝟙 _, hX, inferInstance, ?_, (weakEquivalences (Type 0)).id_mem _⟩
    exact (fibration_iff _).1 (trivialModelStructure_fibration _ (𝟙 X))
  · intro X hX
    refine ⟨X, 𝟙 _, hX, inferInstance, ?_, (weakEquivalences (Type 0)).id_mem _⟩
    exact (cofibration_iff _).1 (trivialModelStructure_cofibration _ (𝟙 X))

end

end HigherToposTheory.Examples.BifibrantFullSubcategories
