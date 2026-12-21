module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra MonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedModel
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

universe u o

noncomputable section

private abbrev unitEnrichment (A : Type o) : EnrichedCategory SSet.{u} A where
  Hom _ _ := 𝟙_ SSet.{u}
  id _ := 𝟙 _
  comp _ _ _ := (λ_ (𝟙_ SSet.{u})).hom
  id_comp _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  comp_id _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  assoc _ _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

private local instance : EnrichedCategory SSet.{u} Unit := unitEnrichment Unit
private local instance : EnrichedCategory SSet.{u} (Type u) := unitEnrichment (Type u)
private local instance : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
private local instance : (weakEquivalences SSet.{u}).IsMonoidal :=
  inferInstanceAs simplicialGeometricWeakEquivalences.{u}.IsMonoidal

private def includePoint : EnrichedFunctor SSet.{u} Unit (Type u) where
  obj _ := PUnit
  map _ _ := 𝟙 _
  map_id _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  map_comp _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

private abbrev LocalizedBase :=
  LocalizedMonoidal (weakEquivalences SSet.{u}).Q (weakEquivalences SSet.{u}) (Iso.refl _)

private abbrev L : SSet.{u} ⥤ LocalizedBase.{u} := homotopyBase SSet.{u}

private abbrev localizedObject (T : Type u) :=
  ForgetEnrichment.of LocalizedBase.{u} (show TransportEnrichment L.{u} (Type u) from T)

private abbrev unitEdge (T U : Type u) : localizedObject T ⟶ localizedObject U :=
  ForgetEnrichment.homOf LocalizedBase.{u} (Functor.LaxMonoidal.ε L.{u})

private theorem unitEdge_comp (T U W : Type u) :
    unitEdge T U ≫ unitEdge U W = unitEdge T W := by
  rw [← ForgetEnrichment.homOf_comp]
  congr 1
  change (λ_ (𝟙_ _)).inv ≫ (Functor.LaxMonoidal.ε L.{u} ⊗ₘ Functor.LaxMonoidal.ε L.{u}) ≫
      Functor.LaxMonoidal.μ L.{u} _ _ ≫ L.{u}.map (λ_ (𝟙_ SSet.{u})).hom =
    Functor.LaxMonoidal.ε L.{u}
  rw [tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality_assoc]
  simp only [Category.assoc, Functor.LaxMonoidal.left_unitality_inv_assoc,
    ← L.{u}.map_comp, Iso.inv_hom_id, L.{u}.map_id, Category.comp_id]

private def coverageIso (T : Type u) : localizedObject PUnit ≅ localizedObject T where
  hom := unitEdge _ _
  inv := unitEdge _ _
  hom_inv_id := by
    rw [unitEdge_comp]
    change Functor.LaxMonoidal.ε L.{u} = Functor.LaxMonoidal.ε L.{u} ≫ L.{u}.map (𝟙 _)
    rw [L.{u}.map_id, Category.comp_id]
  inv_hom_id := by
    rw [unitEdge_comp]
    change Functor.LaxMonoidal.ε L.{u} = Functor.LaxMonoidal.ε L.{u} ≫ L.{u}.map (𝟙 _)
    rw [L.{u}.map_id, Category.comp_id]

private theorem includePoint_weakEquivalence :
    IsEnrichedWeakEquivalence L.{u} (weakEquivalences SSet.{u}) includePoint.{u} := by
  refine ⟨fun x y ↦ (weakEquivalences _).id_mem _, ⟨?_⟩⟩
  intro y
  let T : Type u := ForgetEnrichment.to LocalizedBase.{u} (C := TransportEnrichment L.{u} (Type u)) y
  exact ⟨ForgetEnrichment.of LocalizedBase.{u} (show TransportEnrichment L.{u} Unit from ()),
    ⟨coverageIso T⟩⟩

-- The original object map omits the empty type. Localized coverage uses the
-- unit edge to that object in a category with genuinely large object type.
example :
    letI := objectULiftEnrichment SSet.{u} Unit
    letI := objectULiftEnrichment SSet.{u} (Type u)
    letI := enrichedCategory.{u + 1, u, u + 1} SSet.{u}
    ¬ Small.{u} (Type u) ∧ ¬ Function.Surjective includePoint.{u}.obj ∧
      ForgetEnrichment.homTo LocalizedBase.{u} (coverageIso (PEmpty : Type u)).hom =
        Functor.LaxMonoidal.ε L.{u} ∧
      enrichedWeakEquivalences SSet.{u}
        (show EnrichedCat.of SSet.{u} (ULift.{u + 1} Unit) ⟶
          EnrichedCat.of SSet.{u} (ULift.{0} (Type u)) from objectULiftFunctor includePoint.{u}) := by
  refine ⟨not_small_type, ?_, rfl,
    (enrichedWeakEquivalences_objectULift_iff includePoint.{u}).2 includePoint_weakEquivalence⟩
  intro h
  obtain ⟨_, hx⟩ := h PEmpty
  exact (cast hx PUnit.unit : PEmpty).elim

-- Raising both object types retains the original Hom map of the fixture.
example (x y : ULift.{u + 1} Unit) :
    (letI := objectULiftEnrichment SSet.{u} Unit
     letI := objectULiftEnrichment SSet.{u} (Type u)
     (show EnrichedFunctor SSet.{u} (ULift.{u + 1} Unit) (ULift.{0} (Type u)) from
        objectULiftFunctor includePoint.{u}).map x y) =
      includePoint.{u}.map x.down y.down := rfl
