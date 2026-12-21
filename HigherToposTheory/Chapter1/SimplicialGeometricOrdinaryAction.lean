module

public import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
public import HigherToposTheory.Chapter1.SimplicialOrdinaryAction
import HigherToposTheory.Chapter1.LaxMonoidalPoints

/-!
# Ordinary action of geometric simplicial enrichment

In [HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
the induced ordinary functor uses the points of each localized hom object.
The image of the standard point `Δ[0]` is canonically isomorphic to the
monoidal unit of the geometric localization. Under this isomorphism, the
pairing from the component category agrees with the pairing defined by the
localization's monoidal structure. The unit and tensor coherence calculation
is `unitPoint_tensorHom_comp_μ`.
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory CartesianMonoidalCategory SSet Simplicial
open Functor.LaxMonoidal
open LeanFormalizations.Quasicategories.SimplicialComponents

universe u v w

namespace HigherToposTheory
noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory

private def pointUnitIso : 𝟙_ SSet.{u} ≅ Δ[0] :=
  isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀

/-- The points of a localized simplicial set, transported from `L.obj Δ[0]`
to the actual tensor unit of the geometric localization. -/
def simplicialGeometricUnitPointEquiv (X : SSet.{u}) :
    ((L).obj Δ[0] ⟶ (L).obj X) ≃ (𝟙_ H ⟶ (L).obj X) :=
  ((Functor.Monoidal.εIso L ≪≫ (L).mapIso pointUnitIso).symm).homCongr (Iso.refl _)

private theorem unitPointEquiv_const {X : SSet.{u}} (x : X _⦋0⦌) :
    simplicialGeometricUnitPointEquiv X ((L).map (SSet.const x)) =
      ε L ≫ (L).map (SSet.const x) := by
  simp only [simplicialGeometricUnitPointEquiv, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id, Iso.trans_hom, Functor.Monoidal.εIso_hom, Functor.mapIso_hom,
    Category.assoc, ← Functor.map_comp, SSet.comp_const]

private theorem const_pair {X Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    SSet.const (X := 𝟙_ SSet.{u}) (Y := X ⊗ Y) (x, y) =
      (λ_ (𝟙_ SSet.{u})).inv ≫ (SSet.const x ⊗ₘ SSet.const y) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, leftUnitor_inv_fst_assoc, toUnit_unit, Category.id_comp]
    rfl
  · simp only [Category.assoc, tensorHom_snd, leftUnitor_inv_snd_assoc]
    rfl

/-- Transporting the point pairing across the localization's unit comparison
gives the pairing defined by its tensor comparison. -/
theorem simplicialGeometricUnitPointEquiv_pair {X Y : SSet.{u}} (p : (L).obj Δ[0] ⟶ (L).obj X)
    (q : (L).obj Δ[0] ⟶ (L).obj Y) :
    simplicialGeometricUnitPointEquiv (X ⊗ Y) ((localizedSimplexProduct L ⦋0⦌ X Y).symm (p, q)) =
      (λ_ (𝟙_ H)).inv ≫
        (simplicialGeometricUnitPointEquiv X p ⊗ₘ simplicialGeometricUnitPointEquiv Y q) ≫ μ L X Y := by
  obtain ⟨a, rfl⟩ := (localizedSimplexEquiv L ⦋0⦌ X).surjective p
  obtain ⟨b, rfl⟩ := (localizedSimplexEquiv L ⦋0⦌ Y).surjective q
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  rw [localizedSimplexProduct_symm_mk, localizedSimplexEquiv_mk L ⦋0⦌ (X := X ⊗ Y) (x, y),
    unitPointEquiv_const (X := X ⊗ Y) (x, y)]
  simp only [localizedSimplexEquiv_mk, unitPointEquiv_const]
  rw [unitPoint_tensorHom_comp_μ, const_pair x y]

private theorem unitPointEquiv_postcomp {X Y : SSet.{u}} (p : (L).obj Δ[0] ⟶ (L).obj X)
    (f : X ⟶ Y) :
    simplicialGeometricUnitPointEquiv Y (p ≫ (L).map f) =
      simplicialGeometricUnitPointEquiv X p ≫ (L).map f := by
  simp only [simplicialGeometricUnitPointEquiv, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    Category.assoc]

namespace SimplicialFunctor

variable {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]

/-- Ordinary hom components correspond to maps from the actual geometric tensor unit. -/
def geometricHomEquiv (x y : C) :
    (of.{u} x ⟶ of.{u} y) ≃ (𝟙_ H ⟶ (L).obj (x ⟶[SSet.{u}] y)) :=
  (localizedHomEquiv L x y).trans (simplicialGeometricUnitPointEquiv _)

/-- An original vertex compares to its actual localized map from the tensor unit. -/
theorem geometricHomEquiv_homMk {x y : C} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    geometricHomEquiv x y (homMk a) = ε L ≫ (L).map (SSet.const a) := by
  change simplicialGeometricUnitPointEquiv _ (localizedHomEquiv L x y (homMk a)) = _
  rw [localizedHomEquiv_homMk, SSet.yonedaEquiv_symm_zero, unitPointEquiv_const]

/-- The ordinary identity maps to the identity of the transported enrichment. -/
theorem geometricHomEquiv_id (x : C) :
    geometricHomEquiv x x (𝟙 (of x)) =
      eId H (show simplicialGeometricHomotopyEnrichment C from x) := by
  change simplicialGeometricUnitPointEquiv _ (localizedHomEquiv L x x (𝟙 (of x))) =
    ε L ≫ (L).map (eId SSet.{u} x)
  rw [localizedHomEquiv_id, SSet.yonedaEquiv_symm_zero, unitPointEquiv_const]
  have h : SSet.const (X := 𝟙_ SSet.{u}) (Y := 𝟙_ SSet.{u}) PUnit.unit = 𝟙 _ :=
    toUnit_unique _ _
  have hId := SSet.const_comp (X := 𝟙_ SSet.{u}) PUnit.unit (eId SSet.{u} x)
  rw [h, Category.id_comp] at hId
  rw [← hId]

/-- The pairing on ordinary arrows computes composition in the transported enrichment. -/
theorem geometricHomEquiv_comp {x y z : C} (f : of.{u} x ⟶ of.{u} y) (g : of.{u} y ⟶ of.{u} z) :
    geometricHomEquiv x z (f ≫ g) = (λ_ (𝟙_ H)).inv ≫
      (geometricHomEquiv x y f ⊗ₘ geometricHomEquiv y z g) ≫
      eComp H (show simplicialGeometricHomotopyEnrichment C from x) y z := by
  simp only [geometricHomEquiv, Equiv.trans_apply]
  rw [localizedHomEquiv_comp, unitPointEquiv_postcomp, simplicialGeometricUnitPointEquiv_pair]
  simp only [Category.assoc]
  rfl

/-- Compare the component category with the underlying category of the actual geometric enrichment. -/
@[expose] def geometricComponentComparison (C : Type v) [EnrichedCategory SSet.{u} C] :
    ComponentCategory.{u} C ⥤ ForgetEnrichment H (simplicialGeometricHomotopyEnrichment C) where
  obj x := ForgetEnrichment.of H (show simplicialGeometricHomotopyEnrichment C from x)
  map {x y} f := ForgetEnrichment.homOf H (geometricHomEquiv (show C from x) (show C from y) f)
  map_id x := by
    exact (congrArg (ForgetEnrichment.homOf H) (geometricHomEquiv_id (C := C) x)).trans
      (ForgetEnrichment.homOf_eId H _)
  map_comp {x y z} f g := by
    exact (congrArg (ForgetEnrichment.homOf H (X := (show simplicialGeometricHomotopyEnrichment C from x))
      (Y := (show simplicialGeometricHomotopyEnrichment C from z)))
      (geometricHomEquiv_comp (C := C) f g)).trans (ForgetEnrichment.homOf_comp H _ _)

/-- The comparison induces the unit-point equivalence on every hom. -/
def geometricComponentComparisonFullyFaithful (C : Type v) [EnrichedCategory SSet.{u} C] :
    (geometricComponentComparison C).FullyFaithful where
  preimage {x y} f := (geometricHomEquiv (show C from x) (show C from y)).symm
    (ForgetEnrichment.homTo H f)
  map_preimage {x y} f := (geometricHomEquiv (show C from x) (show C from y)).apply_symm_apply
    (ForgetEnrichment.homTo H f)
  preimage_map {x y} f := (geometricHomEquiv (show C from x) (show C from y)).symm_apply_apply f

/-- The component map of a simplicial functor is the ordinary map of its geometric hF
under the comparison on homs. -/
theorem geometricComponentComparison_map (F : EnrichedFunctor SSet.{u} C D)
    {x y : C} (f : of.{u} x ⟶ of.{u} y) :
    (geometricComponentComparison D).map ((componentFunctor F).map f) =
      (simplicialGeometricHomotopyFunctor F).forget.map ((geometricComponentComparison C).map f) := by
  change ForgetEnrichment.homOf H (C := simplicialGeometricHomotopyEnrichment D)
    (X := F.obj x) (Y := F.obj y) (geometricHomEquiv (F.obj x) (F.obj y) ((componentFunctor F).map f)) =
    ForgetEnrichment.homOf H (geometricHomEquiv x y f ≫ (L).map (F.map x y))
  exact congrArg (ForgetEnrichment.homOf H) <|
    (congrArg (simplicialGeometricUnitPointEquiv _) (localizedHomEquiv_map L F f)).trans
      (unitPointEquiv_postcomp _ _)

end SimplicialFunctor

end
end HigherToposTheory
