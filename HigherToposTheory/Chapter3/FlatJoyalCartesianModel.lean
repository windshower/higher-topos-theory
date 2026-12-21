module

public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import HigherToposTheory.Chapter3.CartesianEquivalenceBaseIso
import all HigherToposTheory.Chapter3.CartesianPushoutProducts
import LeanFormalizations.Quasicategories.CategoricalGluing
import all HigherToposTheory.Chapter3.SharpSliceEnrichment
import all HigherToposTheory.Chapter3.CartesianEquivalenceSaturation

/-!
# Flat Joyal enrichment of the marked Cartesian model

[HTT Remark 3.1.4.5, printed p. 162](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=180).
The enriching simplicial sets carry the Joyal model structure. The interval collapse
in `FlatMarkingCartesianEquivalence` gives the Kan-model counterexample.
The ordinary adjunction uses the relative marked cotensor from
`CartesianEquivalenceSaturation`, as in `SharpSimplicialCartesianModel`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}}

private local instance : forget.{u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

private local instance (S : SSet.{u}) : EnrichedCategory MarkedSSet.{u} (MarkedSSetOver S) :=
  markedSliceEnrichment S

private abbrev underlyingSlice (S : SSet.{u}) :=
  TransportEnrichment forget.{u} (MarkedSSetOver S)

/-- Compose actual flat families over the base. -/
def flatMapOverComp (X Y Z : MarkedSSetOver S) :
    (flatMapOver X Y : SSet.{u}) ⊗ (flatMapOver Y Z : SSet.{u}) ⟶
      (flatMapOver X Z : SSet.{u}) :=
  eComp SSet.{u} (show underlyingSlice S from X) (show underlyingSlice S from Y)
    (show underlyingSlice S from Z)

/-- The enriched identity is the original constant identity family. -/
def flatMapOverId (X : MarkedSSetOver S) : 𝟙_ SSet.{u} ⟶ (flatMapOver X X : SSet.{u}) :=
  eId SSet.{u} (show underlyingSlice S from X)

/-- The flat enrichment is the transport of marked composition by the forgetful functor.
Install it locally to use flat Homs on the original marked slice. -/
@[instance_reducible, expose] def flatSliceEnrichment (S : SSet.{u}) :
    EnrichedCategory SSet.{u} (MarkedSSetOver S) where
  Hom X Y := flatMapOver X Y
  id := flatMapOverId
  comp := flatMapOverComp
  id_comp X Y := by
    exact e_id_comp SSet.{u} (show underlyingSlice S from X) (show underlyingSlice S from Y)
  comp_id X Y := by
    exact e_comp_id SSet.{u} (show underlyingSlice S from X) (show underlyingSlice S from Y)
  assoc W X Y Z := by
    exact e_assoc SSet.{u} (show underlyingSlice S from W) (show underlyingSlice S from X)
      (show underlyingSlice S from Y) (show underlyingSlice S from Z)

private theorem underlyingSlice_μ (M N : MarkedSSet.{u}) :
    Functor.LaxMonoidal.μ forget M N = 𝟙 (M.obj ⊗ N.obj) := by
  apply CartesianMonoidalCategory.hom_ext
  · change Functor.LaxMonoidal.μ forget M N ≫ forget.map (fst M N) = _
    rw [Functor.Monoidal.μ_fst]
    rfl
  · change Functor.LaxMonoidal.μ forget M N ≫ forget.map (snd M N) = _
    rw [Functor.Monoidal.μ_snd]
    rfl

private theorem flatMapOverComp_eq (X Y Z : MarkedSSetOver S) :
    flatMapOverComp X Y Z = (markedMapOverComp X Y Z).hom := by
  change Functor.LaxMonoidal.μ forget _ _ ≫ forget.map (markedMapOverComp X Y Z) = _
  rw [underlyingSlice_μ]
  exact Category.id_comp (markedMapOverComp X Y Z).hom

/-- The literal flat tensor in both variables. -/
@[expose] def flatTensorBifunctor (S : SSet.{u}) : SSet.{u} ⥤ MarkedSSetOver S ⥤ MarkedSSetOver S :=
  flatOverPointFunctor ⋙ exteriorProductBifunctor _ S ⋙
    (Functor.whiskeringRight _ _ _).obj (pointProductTransport S)

theorem flatTensorBifunctor_flip_obj (X : MarkedSSetOver S) :
    (flatTensorBifunctor S).flip.obj X = flatTensorOver X := rfl

/-- The actual product with a minimally marked simplicial parameter over the given base. -/
abbrev flatTensor (K : SSet.{u}) (X : MarkedSSetOver S) :=
  ((flatTensorBifunctor S).obj K).obj X

/-- Each actual flat tensor functor carries Joyal equivalences to Cartesian
equivalences over its given base. -/
theorem isCartesianEquivalence_flatTensorOver_map (X : MarkedSSetOver S)
    {K L : SSet.{u}} {j : K ⟶ L} (hj : SimplicialMap.IsCategoricalEquivalence j) :
    IsCartesianEquivalence ((flatTensorOver X).map j) :=
  (isCartesianEquivalence_map_baseIso_iff (pointProductIso S) _).2
    (isCartesianEquivalence_exteriorProduct X ((isCartesianEquivalence_flatOverPointMap_iff j).2 hj))

private theorem flatTensor_obj_hom_marked (K : SSet.{u}) (X : MarkedSSetOver S) :
    (flatTensor K X).hom = snd (flat.obj K) X.left ≫ X.hom :=
  MarkedSSet.hom_ext (flatTensorOver_obj_hom X K)

private def flatTensorHomFamilyEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (flatTensor K X ⟶ Y) ≃
      {φ : flat.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} where
  toFun f := ⟨f.left, (Over.w f).trans (flatTensor_obj_hom_marked K X)⟩
  invFun φ := Over.homMk φ.1 (φ.2.trans (flatTensor_obj_hom_marked K X).symm)
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := rfl

/-- Maps out of the original flat tensor represent maps into the flat mapping object. -/
def flatTensorHomEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (flatMapOver X Y : SSet.{u})) ≃ (flatTensor K X ⟶ Y) :=
  (flatMapOverEquiv K X Y).trans (flatTensorHomFamilyEquiv K X Y).symm

/-- Restricting the parameter restricts the family on the actual minimally
marked product. -/
theorem flatTensorHomEquiv_comp_parameter {K L : SSet.{u}} (j : K ⟶ L)
    (X Y : MarkedSSetOver S) (g : L ⟶ (flatMapOver X Y : SSet.{u})) :
    flatTensorHomEquiv K X Y (j ≫ g) =
      ((flatTensorBifunctor S).map j).app X ≫ flatTensorHomEquiv L X Y g :=
  Over.OverMorphism.ext (flatMapOverEquiv_comp_parameter X Y j g)

/-- The relative cotensor is the marked exponential with the constant-base
condition imposed along the projection. -/
abbrev flatCotensorOver (K : SSet.{u}) (Y : MarkedSSetOver S) :=
  Over.mk (pullback.snd ((ihom (flat.obj K)).map Y.hom)
    (MonoidalClosed.curry (snd (flat.obj K) (sharp.obj S))))

/-- Maps into the relative cotensor represent the same families. -/
def flatCotensorOverHomEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (flatMapOver X Y : SSet.{u})) ≃ (X ⟶ flatCotensorOver K Y) :=
  (flatMapOverEquiv K X Y).trans (cotensorHomEquiv (flat.obj K) X Y).symm

private abbrev flatTranspose {P : SSet.{u}} {M : MarkedSSet.{u}} (a : P ⟶ M.obj) :
    flat.obj P ⟶ M :=
  (flatHomEquiv P M).symm a

private theorem flatTranspose_comp_families {P : SSet.{u}} (X Y Z : MarkedSSetOver S)
    (a : P ⟶ (flatMapOver X Y : SSet.{u})) (b : P ⟶ (flatMapOver Y Z : SSet.{u})) :
    flatTranspose (M := markedMapOver X Z) (lift a b ≫ flatMapOverComp X Y Z) =
      lift (flatTranspose (M := markedMapOver X Y) a) (flatTranspose (M := markedMapOver Y Z) b) ≫
        markedMapOverComp X Y Z := by
  apply MarkedSSet.hom_ext
  rw [flatMapOverComp_eq]
  rfl

/-- The flat composition applies two composable families over the same parameter. -/
theorem flatMapOverEquiv_comp_families {P : SSet.{u}} (X Y Z : MarkedSSetOver S)
    (a : P ⟶ (flatMapOver X Y : SSet.{u})) (b : P ⟶ (flatMapOver Y Z : SSet.{u})) :
    (flatMapOverEquiv P X Z (lift a b ≫ flatMapOverComp X Y Z)).1 =
      lift (fst (flat.obj P) X.left) (flatMapOverEquiv P X Y a).1 ≫
        (flatMapOverEquiv P Y Z b).1 := by
  change (β_ (flat.obj P) X.left).hom ≫
    (markedMapOverEquiv X Z _ (flatTranspose (lift a b ≫ flatMapOverComp X Y Z))).1 = _
  rw [flatTranspose_comp_families, markedMapOverEquiv_comp_families, ← Category.assoc, comp_lift,
    braiding_hom_snd]
  change lift ((β_ _ _).hom ≫ _) (fst _ _) ≫ _ = lift (fst _ _) ((β_ _ _).hom ≫ _) ≫
    (β_ _ _).hom ≫ _
  rw [← Category.assoc]
  congr 1

private def flatMarkedUnitTerminal : IsTerminal (flat.obj (𝟙_ SSet.{u})) :=
  isTerminalFlatStdSimplexZero.ofIso (flat.mapIso
    (stdSimplex.isTerminalObj₀.uniqueUpToIso (isTerminalTensorUnit (C := SSet.{u}))))

/-- Tensoring with the simplicial unit is the original marked object via
the projection from the product. -/
def flatTensorUnitIso (X : MarkedSSetOver S) : flatTensor (𝟙_ SSet.{u}) X ≅ X :=
  let e := flatMarkedUnitTerminal.uniqueUpToIso (isTerminalTensorUnit (C := MarkedSSet.{u}))
  Over.isoMk (whiskerRightIso e X.left ≪≫ λ_ X.left) (by
    rw [flatTensor_obj_hom_marked]
    change e.hom ▷ X.left ≫ (λ_ X.left).hom ≫ X.hom = _
    rw [leftUnitor_hom, whiskerRight_snd_assoc])

/-- The flat tensor unit comparison is the literal second projection. -/
theorem flatTensorUnitIso_hom_left (X : MarkedSSetOver S) :
    (flatTensorUnitIso X).hom.left = snd (flat.obj (𝟙_ SSet.{u})) X.left := by
  change (flatMarkedUnitTerminal.uniqueUpToIso (isTerminalTensorUnit (C := MarkedSSet.{u}))).hom ▷
    X.left ≫ (λ_ X.left).hom = _
  rw [leftUnitor_hom, whiskerRight_snd]

/-- The actual slice maps are the points of the flat mapping objects. -/
def flatMapOverUnitEquiv (X Y : MarkedSSetOver S) :
    (X ⟶ Y) ≃ (𝟙_ SSet.{u} ⟶ (flatMapOver X Y : SSet.{u})) :=
  (markedConstantEquiv X Y _ flatMarkedUnitTerminal).trans (flatHomEquiv _ _)

private theorem flatTranspose_unitEquiv {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    flatTranspose (M := markedMapOver X Y) (flatMapOverUnitEquiv X Y f) = markedConstant f _ :=
  Equiv.symm_apply_apply (flatHomEquiv _ _) _

/-- The flat enrichment extends the ordinary category of marked slice maps. -/
@[instance_reducible, expose] def flatOrdinarySliceEnrichment (S : SSet.{u}) :
    EnrichedOrdinaryCategory SSet.{u} (MarkedSSetOver S) where
  toEnrichedCategory := flatSliceEnrichment S
  homEquiv := flatMapOverUnitEquiv _ _
  homEquiv_id X := by
    apply (flatHomEquiv (𝟙_ SSet.{u}) (markedMapOver X X)).symm.injective
    change flatTranspose (M := markedMapOver X X) (flatMapOverUnitEquiv X X (𝟙 X)) =
      flatTranspose (M := markedMapOver X X) (flatMapOverId X)
    rw [flatTranspose_unitEquiv]
    have h : flatTranspose (M := markedMapOver X X) (flatMapOverId X) =
        flatTranspose (M := 𝟙_ MarkedSSet.{u}) (Functor.LaxMonoidal.ε forget) ≫
          markedConstant (𝟙 X) (𝟙_ MarkedSSet.{u}) :=
      MarkedSSet.hom_ext rfl
    rw [h, markedConstant_parameter]
  homEquiv_comp {X Y Z} f g := by
    apply (flatHomEquiv (𝟙_ SSet.{u}) (markedMapOver X Z)).symm.injective
    change flatTranspose (M := markedMapOver X Z) (flatMapOverUnitEquiv X Z (f ≫ g)) =
      flatTranspose (M := markedMapOver X Z) (((λ_ (𝟙_ SSet.{u})).inv ≫
        (flatMapOverUnitEquiv X Y f ⊗ₘ flatMapOverUnitEquiv Y Z g)) ≫ flatMapOverComp X Y Z)
    rw [unit_tensor_pair, flatTranspose_comp_families, flatTranspose_unitEquiv,
      flatTranspose_unitEquiv, flatTranspose_unitEquiv, markedConstant_comp]

private theorem flatMapOverEquiv_comp_postcomp {P : SSet.{u}} (X : MarkedSSetOver S)
    {Y Z : MarkedSSetOver S} (g : Y ⟶ Z) (a : P ⟶ (flatMapOver X Y : SSet.{u})) :
    (flatMapOverEquiv P X Z (a ≫ (markedMapOverPostcomp X g).hom)).1 =
      (flatMapOverEquiv P X Y a).1 ≫ g.left := by
  have h : flatTranspose (a ≫ (markedMapOverPostcomp X g).hom) =
      flatTranspose (M := markedMapOver X Y) a ≫ markedMapOverPostcomp X g :=
    MarkedSSet.hom_ext rfl
  change (β_ _ _).hom ≫ (markedMapOverEquiv X Z _ (flatTranspose _)).1 =
    ((β_ _ _).hom ≫ (markedMapOverEquiv X Y _ (flatTranspose a)).1) ≫ g.left
  rw [h, markedMapOverEquiv_comp_postcomp, Category.assoc]

/-- The flat Hom functor acts by the original slice postcomposition. -/
def flatMapOverFunctor (X : MarkedSSetOver S) : MarkedSSetOver S ⥤ SSet.{u} where
  obj Y := flatMapOver X Y
  map g := forget.map (markedMapOverPostcomp X g)
  map_id Y := by
    change forget.map (markedMapOverPostcomp X (𝟙 Y)) = 𝟙 (forget.obj (markedMapOver X Y))
    rw [markedMapOverPostcomp_id]
    rfl
  map_comp f g := by
    change forget.map (markedMapOverPostcomp X (f ≫ g)) =
      forget.map (markedMapOverPostcomp X f) ≫ forget.map (markedMapOverPostcomp X g)
    rw [markedMapOverPostcomp_comp, Functor.map_comp]

/-- The original flat tensor functor is left adjoint to the actual flat Hom. -/
def flatTensorParameterAdjunction (X : MarkedSSetOver S) :
    flatTensorOver X ⊣ flatMapOverFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K Y ↦ (flatTensorHomEquiv K X Y).symm
      homEquiv_naturality_left_symm := fun _ _ ↦ flatTensorHomEquiv_comp_parameter _ X _ _
      homEquiv_naturality_right := fun {K Y Z} f g ↦ by
        change flatTensor K X ⟶ Y at f
        change (flatTensorHomEquiv K X Z).symm (f ≫ g) =
          (flatTensorHomEquiv K X Y).symm f ≫ (markedMapOverPostcomp X g).hom
        apply (flatTensorHomEquiv K X Z).injective
        rw [Equiv.apply_symm_apply]
        apply Over.OverMorphism.ext
        change f.left ≫ g.left =
          (flatMapOverEquiv K X Z ((flatTensorHomEquiv K X Y).symm f ≫
            (markedMapOverPostcomp X g).hom)).1
        rw [flatMapOverEquiv_comp_postcomp]
        exact congrArg (fun h ↦ h.left ≫ g.left) (Equiv.apply_symm_apply
          (flatTensorHomEquiv K X Y) f).symm }

/-- The relative cotensor acts by exponential postcomposition, retaining the
same projection to the original base. -/
@[expose] def flatCotensorFunctor (S K : SSet.{u}) : MarkedSSetOver S ⥤ MarkedSSetOver S where
  obj := flatCotensorOver K
  map f := Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ (ihom (flat.obj K)).map f.left)
      (pullback.snd _ _) (by
        rw [Category.assoc, ← Functor.map_comp, Over.w f, pullback.condition]))
    (pullback.lift_snd _ _ _)
  map_id Y := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp [Functor.map_comp]

private def flatTensorCotensorHomEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (flatTensor K X ⟶ Y) ≃ (X ⟶ flatCotensorOver K Y) :=
  (flatTensorHomFamilyEquiv K X Y).trans (cotensorHomEquiv (flat.obj K) X Y).symm

private theorem flatTensorCotensorHomEquiv_symm_left (K : SSet.{u}) {X T Y : MarkedSSetOver S}
    (f : T ⟶ X) (g : X ⟶ flatCotensorOver K Y) :
    (flatTensorCotensorHomEquiv K T Y).symm (f ≫ g) =
      ((flatTensorBifunctor S).obj K).map f ≫ (flatTensorCotensorHomEquiv K X Y).symm g :=
  Over.OverMorphism.ext (cotensorHomEquiv_natural (flat.obj K) f Y g)

/-- Tensor and cotensor are adjoint on the original slice maps. -/
def flatTensorCotensorAdjunction (S K : SSet.{u}) :
    (flatTensorBifunctor S).obj K ⊣ flatCotensorFunctor S K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := flatTensorCotensorHomEquiv K
      homEquiv_naturality_left_symm := flatTensorCotensorHomEquiv_symm_left K
      homEquiv_naturality_right := fun f g ↦ by
        apply (cotensorHomEquiv (flat.obj K) _ _).injective
        apply Subtype.ext
        change (cotensorHomEquiv (flat.obj K) _ _ ((cotensorHomEquiv (flat.obj K) _ _).symm
          (flatTensorHomFamilyEquiv K _ _ (f ≫ g)))).1 = _
        rw [Equiv.apply_symm_apply]
        let h := (flatTensorCotensorHomEquiv K _ _) f
        have huncurry : uncurry (h.left ≫ pullback.fst _ _) = f.left :=
          congrArg Subtype.val (Equiv.apply_symm_apply (cotensorHomEquiv (flat.obj K) _ _)
            (flatTensorHomFamilyEquiv K _ _ f))
        change f.left ≫ g.left = uncurry
          ((h.left ≫ ((flatCotensorFunctor S K).map g).left) ≫ pullback.fst _ _)
        rw [Category.assoc, show ((flatCotensorFunctor S K).map g).left ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (ihom (flat.obj K)).map g.left from pullback.lift_fst _ _ _,
          ← Category.assoc, MonoidalClosed.uncurry_natural_right, huncurry] }

private def flatTensorAssoc (K T : SSet.{u}) (X : MarkedSSetOver S) :
    flatTensor (K ⊗ T) X ≅ flatTensor K (flatTensor T X) :=
  Over.isoMk (whiskerRightIso (flatTensorIso K T) X.left ≪≫
    α_ (flat.obj K) (flat.obj T) X.left) (by
    rw [flatTensor_obj_hom_marked, flatTensor_obj_hom_marked, flatTensor_obj_hom_marked]
    change ((flatTensorIso K T).hom ▷ X.left) ≫ (α_ _ _ _).hom ≫
        snd (flat.obj K) (flat.obj T ⊗ X.left) ≫ snd (flat.obj T) X.left ≫ X.hom =
      snd (flat.obj (K ⊗ T)) X.left ≫ X.hom
    rw [associator_hom_snd_snd_assoc, whiskerRight_snd_assoc])

private def flatTensorSwap (K T : SSet.{u}) (X : MarkedSSetOver S) :
    flatTensor (K ⊗ T) X ≅ flatTensor T (flatTensor K X) :=
  ((flatTensorBifunctor S).mapIso (β_ K T)).app X ≪≫ flatTensorAssoc T K X

private theorem flatTensorAssoc_left (K T : SSet.{u}) (X : MarkedSSetOver S) :
    (flatTensorAssoc K T X).hom.left =
      lift (fst _ _ ≫ flat.map (fst K T))
        (lift (fst _ _ ≫ flat.map (snd K T)) (snd _ _)) := by
  change ((flatTensorIso K T).hom ▷ X.left) ≫ (α_ _ _ _).hom = _
  have h₁ : (flatTensorIso K T).hom ≫ fst (flat.obj K) (flat.obj T) = flat.map (fst K T) :=
    MarkedSSet.hom_ext (Category.id_comp (fst K T))
  have h₂ : (flatTensorIso K T).hom ≫ snd (flat.obj K) (flat.obj T) = flat.map (snd K T) :=
    MarkedSSet.hom_ext (Category.id_comp (snd K T))
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, associator_hom_fst, whiskerRight_fst_assoc, lift_fst, h₁]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, associator_hom_snd_fst, whiskerRight_fst_assoc,
        lift_snd, lift_fst, h₂]
    · simp only [Category.assoc, associator_hom_snd_snd, whiskerRight_snd, lift_snd]

private theorem flatTensorSwap_left (K T : SSet.{u}) (X : MarkedSSetOver S) :
    (flatTensorSwap K T X).hom.left =
      lift (fst _ _ ≫ flat.map (snd K T))
        (lift (fst _ _ ≫ flat.map (fst K T)) (snd _ _)) := by
  change (flat.map (β_ K T).hom ▷ X.left) ≫ (flatTensorAssoc T K X).hom.left = _
  rw [flatTensorAssoc_left, comp_lift, comp_lift, whiskerRight_snd, whiskerRight_fst_assoc,
    whiskerRight_fst_assoc, ← Functor.map_comp, ← Functor.map_comp,
    braiding_hom_fst, braiding_hom_snd]

/-- The family represented by the identity of the actual flat tensor. -/
def flatTensorUniversal (K : SSet.{u}) (X : MarkedSSetOver S) :
    K ⟶ (flatMapOver X (flatTensor K X) : SSet.{u}) :=
  (flatTensorHomEquiv K X (flatTensor K X)).symm (𝟙 _)

/-- The family represented by the identity of the actual relative cotensor. -/
def flatCotensorUniversal (K : SSet.{u}) (Y : MarkedSSetOver S) :
    K ⟶ (flatMapOver (flatCotensorOver K Y) Y : SSet.{u}) :=
  (flatCotensorOverHomEquiv K (flatCotensorOver K Y) Y).symm (𝟙 _)

private theorem flatTensorUniversal_family (K : SSet.{u}) (X : MarkedSSetOver S) :
    (flatMapOverEquiv K X (flatTensor K X) (flatTensorUniversal K X)).1 = 𝟙 _ :=
  congrArg Over.Hom.left (Equiv.apply_symm_apply (flatTensorHomEquiv K X (flatTensor K X)) (𝟙 _))

private theorem flatCotensorUniversal_family (K : SSet.{u}) (Y : MarkedSSetOver S) :
    (flatMapOverEquiv K (flatCotensorOver K Y) Y (flatCotensorUniversal K Y)).1 =
      MonoidalClosed.uncurry (pullback.fst _ _) := by
  have h := congrArg (fun f ↦ (cotensorHomEquiv (flat.obj K) (flatCotensorOver K Y) Y f).1)
    (Equiv.apply_symm_apply (flatCotensorOverHomEquiv K (flatCotensorOver K Y) Y) (𝟙 _))
  change (cotensorHomEquiv (flat.obj K) (flatCotensorOver K Y) Y
      ((cotensorHomEquiv (flat.obj K) (flatCotensorOver K Y) Y).symm
        (flatMapOverEquiv K (flatCotensorOver K Y) Y (flatCotensorUniversal K Y)))).val = _ at h
  rw [Equiv.apply_symm_apply] at h
  change _ = uncurry (Over.Hom.left (𝟙 (flatCotensorOver K Y)) ≫ pullback.fst _ _) at h
  simpa only [Over.id_left, Category.id_comp] using h

private def flatTensorMappingEquiv (K T : SSet.{u}) (X Y : MarkedSSetOver S) :
    (T ⟶ (flatMapOver (flatTensor K X) Y : SSet.{u})) ≃
      (K ⊗ T ⟶ (flatMapOver X Y : SSet.{u})) :=
  (flatTensorHomEquiv T (flatTensor K X) Y).trans
    (((flatTensorSwap K T X).symm.homCongr (Iso.refl Y)).trans
      (flatTensorHomEquiv (K ⊗ T) X Y).symm)

private def flatCotensorMappingEquiv (K T : SSet.{u}) (X Y : MarkedSSetOver S) :
    (T ⟶ (flatMapOver X (flatCotensorOver K Y) : SSet.{u})) ≃
      (K ⊗ T ⟶ (flatMapOver X Y : SSet.{u})) :=
  (flatTensorHomEquiv T X (flatCotensorOver K Y)).trans
    (flatTensorCotensorHomEquiv K (flatTensor T X) Y).symm |>.trans
      (((flatTensorAssoc K T X).symm.homCongr (Iso.refl Y)).trans
        (flatTensorHomEquiv (K ⊗ T) X Y).symm)

private theorem flatTensorMappingEquiv_apply (K T : SSet.{u}) (X Y : MarkedSSetOver S)
    (g : T ⟶ (flatMapOver (flatTensor K X) Y : SSet.{u})) :
    flatTensorMappingEquiv K T X Y g =
      lift (fst K T ≫ flatTensorUniversal K X) (snd K T ≫ g) ≫
        flatMapOverComp X (flatTensor K X) Y := by
  simp only [flatTensorMappingEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id]
  apply (flatTensorHomEquiv (K ⊗ T) X Y).injective
  rw [Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  let F := (flatMapOverEquiv T (flatTensor K X) Y g).1
  change (flatTensorSwap K T X).hom.left ≫ F =
    (flatMapOverEquiv (K ⊗ T) X Y (lift (fst K T ≫ flatTensorUniversal K X) (snd K T ≫ g) ≫ _)).1
  rw [flatMapOverEquiv_comp_families, flatMapOverEquiv_comp_parameter _ _ (fst K T),
    flatMapOverEquiv_comp_parameter _ _ (snd K T), flatTensorUniversal_family, Category.comp_id]
  have h : flat.map (fst K T) ▷ X.left =
      lift (fst _ _ ≫ flat.map (fst K T)) (snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, lift_whiskerRight, flatTensorSwap_left, h]

private theorem flatCotensorMappingEquiv_apply (K T : SSet.{u}) (X Y : MarkedSSetOver S)
    (g : T ⟶ (flatMapOver X (flatCotensorOver K Y) : SSet.{u})) :
    flatCotensorMappingEquiv K T X Y g =
      lift (snd K T ≫ g) (fst K T ≫ flatCotensorUniversal K Y) ≫
        flatMapOverComp X (flatCotensorOver K Y) Y := by
  simp only [flatCotensorMappingEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id]
  apply (flatTensorHomEquiv (K ⊗ T) X Y).injective
  rw [Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  let Z := flatCotensorOver K Y
  let F := (flatMapOverEquiv T X Z g).1
  change (flatTensorAssoc K T X).hom.left ≫ uncurry (F ≫ pullback.fst _ _) =
    (flatMapOverEquiv (K ⊗ T) X Y (lift (snd K T ≫ g) (fst K T ≫ flatCotensorUniversal K Y) ≫ _)).1
  rw [flatMapOverEquiv_comp_families, flatMapOverEquiv_comp_parameter _ _ (fst K T),
    flatMapOverEquiv_comp_parameter _ _ (snd K T), flatCotensorUniversal_family,
    MonoidalClosed.uncurry_natural_left]
  let ev : flat.obj K ⊗ Z.left ⟶ Y.left := uncurry (pullback.fst _ _)
  change (flatTensorAssoc K T X).hom.left ≫ (flat.obj K ◁ F) ≫ ev =
    lift (fst _ _) ((flat.map (snd K T) ▷ X.left) ≫ F) ≫ (flat.map (fst K T) ▷ Z.left) ≫ ev
  have h : flat.map (snd K T) ▷ X.left =
      lift (fst _ _ ≫ flat.map (snd K T)) (snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [flatTensorAssoc_left, lift_whiskerLeft_assoc, lift_whiskerRight_assoc, h]

private def flatTensorMappingComparison (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (flatMapOver (flatTensor K X) Y : SSet.{u}) ⟶ (ihom K).obj (flatMapOver X Y : SSet.{u}) :=
  curry (lift (fst _ _ ≫ flatTensorUniversal K X) (snd _ _) ≫
    flatMapOverComp X (flatTensor K X) Y)

private def flatCotensorMappingComparison (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (flatMapOver X (flatCotensorOver K Y) : SSet.{u}) ⟶ (ihom K).obj (flatMapOver X Y : SSet.{u}) :=
  curry (lift (snd _ _) (fst _ _ ≫ flatCotensorUniversal K Y) ≫
    flatMapOverComp X (flatCotensorOver K Y) Y)

/-- The canonical enriched tensor comparison is invertible. Its forward map
is transposed composition with the universal family. -/
def flatTensorMappingIso (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (flatMapOver (flatTensor K X) Y : SSet.{u}) ≅ (ihom K).obj (flatMapOver X Y : SSet.{u}) := by
  have : IsIso (flatTensorMappingComparison K X Y) := isIso_of_yoneda_map_bijective _ (fun T ↦ by
    let e := (flatTensorMappingEquiv K T X Y).trans ((ihom.adjunction K).homEquiv T _)
    convert e.bijective using 1
    funext g
    change g ≫ flatTensorMappingComparison K X Y = curry (flatTensorMappingEquiv K T X Y g)
    rw [flatTensorMappingComparison, ← curry_natural_left, flatTensorMappingEquiv_apply,
      ← Category.assoc, comp_lift, whiskerLeft_fst_assoc, whiskerLeft_snd])
  exact asIso (flatTensorMappingComparison K X Y)

/-- The canonical enriched cotensor comparison is invertible. Its forward map
is transposed composition with the universal family. -/
def flatCotensorMappingIso (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (flatMapOver X (flatCotensorOver K Y) : SSet.{u}) ≅ (ihom K).obj (flatMapOver X Y : SSet.{u}) := by
  have : IsIso (flatCotensorMappingComparison K X Y) := isIso_of_yoneda_map_bijective _ (fun T ↦ by
    let e := (flatCotensorMappingEquiv K T X Y).trans ((ihom.adjunction K).homEquiv T _)
    convert e.bijective using 1
    funext g
    change g ≫ flatCotensorMappingComparison K X Y = curry (flatCotensorMappingEquiv K T X Y g)
    rw [flatCotensorMappingComparison, ← curry_natural_left, flatCotensorMappingEquiv_apply,
      ← Category.assoc, comp_lift, whiskerLeft_snd, whiskerLeft_fst_assoc])
  exact asIso (flatCotensorMappingComparison K X Y)

/-- The literal tensor comparison is induced by flat family composition. -/
theorem flatTensorMappingIso_uncurry (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    uncurry (flatTensorMappingIso K X Y).hom =
      lift (fst _ _ ≫ flatTensorUniversal K X) (snd _ _) ≫
        flatMapOverComp X (flatTensor K X) Y :=
  uncurry_curry _

/-- The literal cotensor comparison is induced by flat family composition. -/
theorem flatCotensorMappingIso_uncurry (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    uncurry (flatCotensorMappingIso K X Y).hom =
      lift (snd _ _) (fst _ _ ≫ flatCotensorUniversal K Y) ≫
        flatMapOverComp X (flatCotensorOver K Y) Y :=
  uncurry_curry _

/-- The transported exterior pushout square, with its original coprojections
and comparison map. -/
@[expose] def flatTensorPushoutProduct {K L : SSet.{u}} (j : K ⟶ L)
    {X Y : MarkedSSetOver S} (i : X ⟶ Y) : (flatTensorBifunctor S).PushoutObjObj j i where
  pt := (pointProductTransport S).obj (exteriorPushoutProduct (flatOverPointMap j) i).pt
  inl := (pointProductTransport S).map (exteriorPushoutProduct (flatOverPointMap j) i).inl
  inr := (pointProductTransport S).map (exteriorPushoutProduct (flatOverPointMap j) i).inr
  isPushout := by
    have : (pointProductTransport S).IsEquivalence :=
      (Over.mapIso (sharp.mapIso (pointProductIso S))).isEquivalence_functor
    exact (exteriorPushoutProduct (flatOverPointMap j) i).isPushout.map (pointProductTransport S)
  ι := (pointProductTransport S).map (exteriorPushoutProduct (flatOverPointMap j) i).ι
  inl_ι := by
    rw [← Functor.map_comp, Functor.PushoutObjObj.inl_ι]
    rfl
  inr_ι := by
    rw [← Functor.map_comp, Functor.PushoutObjObj.inr_ι]
    rfl

/-- The actual pushout product is a marked cofibration. It is a Cartesian
equivalence if either input is a weak equivalence in its stated model. -/
theorem cartesian_flatTensorPushoutProduct {K L : SSet.{u}} (j : K ⟶ L)
    {X Y : MarkedSSetOver S} (i : X ⟶ Y) (hi : cofibrations i.left) (hj : Mono j) :
    cofibrations (flatTensorPushoutProduct j i).ι.left ∧
      (IsCartesianEquivalence i ∨ SimplicialMap.IsCategoricalEquivalence j →
        IsCartesianEquivalence (flatTensorPushoutProduct j i).ι) := by
  obtain ⟨hc, hw⟩ := cartesian_pushoutProduct (flatOverPointMap j) i
    ((cofibrations_iff _).2 hj) hi
  refine ⟨hc, fun h ↦ (isCartesianEquivalence_map_baseIso_iff (pointProductIso S) _).2
    (hw (h.symm.imp (isCartesianEquivalence_flatOverPointMap_iff j).2 id))⟩

open HomotopicalAlgebra MorphismProperty in
/-- The enriching Joyal model satisfies the pushout-product axiom for the
Cartesian tensor on every supplied pushout square. -/
theorem joyal_cartesian_pushoutProduct {K L A B : SSet.{u}} {i : K ⟶ L} {j : A ⟶ B}
    (P : (curriedTensor SSet.{u}).PushoutObjObj i j) :
    letI := joyalModelCategory.{u}
    Cofibration i → Cofibration j → Cofibration P.ι ∧
      (WeakEquivalence i ∨ WeakEquivalence j → trivialCofibrations SSet.{u} P.ι) := by
  let := joyalModelCategory.{u}
  intro hi hj
  have mi : Mono i := by
    rw [← monomorphisms.iff, ← joyalModelCategory_classes.{u}.1, ← cofibration_iff]
    exact hi
  have mj : Mono j := by
    rw [← monomorphisms.iff, ← joyalModelCategory_classes.{u}.1, ← cofibration_iff]
    exact hj
  have hP : Cofibration P.ι := by
    rw [cofibration_iff, joyalModelCategory_classes.{u}.1]
    exact SSet.mono_pushoutProduct P
  refine ⟨hP, fun h ↦ (mem_trivialCofibrations_iff _).2 ⟨hP, (weakEquivalence_iff _).2 ?_⟩⟩
  rw [joyalModelCategory_classes.{u}.2.1]
  rcases h with h | h
  · have hW : categoricalEquivalences i := by
      rw [← joyalModelCategory_classes.{u}.2.1, ← weakEquivalence_iff]
      exact h
    let : Mono (((curriedTensor SSet.{u}).obj K).map j) := by
      change Mono (K ◁ j)
      rw [← id_tensorHom]
      exact mono_tensorHom _ _
    have hIn := categoricalEquivalences_of_isPushout_of_mono P.isPushout (hW.whiskerRight A)
    exact categoricalEquivalences.of_precomp P.inr P.ι hIn (P.inr_ι.symm ▸ hW.whiskerRight B)
  · have hW : categoricalEquivalences j := by
      rw [← joyalModelCategory_classes.{u}.2.1, ← weakEquivalence_iff]
      exact h
    let : Mono (((curriedTensor SSet.{u}).map i).app A) := by
      change Mono (i ▷ A)
      rw [← tensorHom_id]
      exact mono_tensorHom _ _
    have hIn := categoricalEquivalences_of_isPushout_of_mono P.isPushout.flip (hW.whiskerLeft K)
    exact categoricalEquivalences.of_precomp P.inl P.ι hIn (P.inl_ι.symm ▸ hW.whiskerLeft L)

open HomotopicalAlgebra in
/-- The Cartesian model on the marked slice over any simplicial base has the
flat mapping enrichment over the Joyal model. The two enriched representing
isomorphisms are induced by the same composition. -/
theorem exists_flatJoyalCartesianModelCategory (S : SSet.{u}) :
    letI := joyalModelCategory.{u}
    ∃ M : ModelCategory (MarkedSSetOver S), letI := M
      IsLeftProper (MarkedSSetOver S) ∧
      HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
      weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S ∧
      fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp ∧
      (∀ X : MarkedSSetOver S, Nonempty (flatTensorOver X ⊣ flatMapOverFunctor X)) ∧
      (∀ K : SSet.{u}, Nonempty ((flatTensorBifunctor S).obj K ⊣ flatCotensorFunctor S K)) ∧
      (∀ (K : SSet.{u}) (X Y : MarkedSSetOver S),
        (∃ e : (flatMapOver (flatTensor K X) Y : SSet.{u}) ≅
            (ihom K).obj (flatMapOver X Y : SSet.{u}),
          uncurry e.hom = lift (fst _ _ ≫ flatTensorUniversal K X) (snd _ _) ≫
            flatMapOverComp X (flatTensor K X) Y) ∧
        (∃ e : (flatMapOver X (flatCotensorOver K Y) : SSet.{u}) ≅
            (ihom K).obj (flatMapOver X Y : SSet.{u}),
          uncurry e.hom = lift (snd _ _) (fst _ _ ≫ flatCotensorUniversal K Y) ≫
            flatMapOverComp X (flatCotensorOver K Y) Y)) ∧
      ∀ ⦃K L : SSet.{u}⦄ ⦃X Y : MarkedSSetOver S⦄ (j : K ⟶ L) (i : X ⟶ Y),
        HomotopicalAlgebra.cofibrations SSet.{u} j →
        HomotopicalAlgebra.cofibrations (MarkedSSetOver S) i →
          HomotopicalAlgebra.cofibrations (MarkedSSetOver S) (flatTensorPushoutProduct j i).ι ∧
          ((trivialCofibrations (MarkedSSetOver S) i ∨ trivialCofibrations SSet.{u} j) →
            trivialCofibrations (MarkedSSetOver S) (flatTensorPushoutProduct j i).ι) := by
  let := joyalModelCategory.{u}
  obtain ⟨M, hproper, hC, hW, hF, _⟩ := exists_cartesianModelCategory S
  let := M
  refine ⟨M, hproper, hC, hW, hF, fun X ↦ ⟨flatTensorParameterAdjunction X⟩,
    fun K ↦ ⟨flatTensorCotensorAdjunction S K⟩,
    fun K X Y ↦ ⟨⟨flatTensorMappingIso K X Y, flatTensorMappingIso_uncurry K X Y⟩,
      ⟨flatCotensorMappingIso K X Y, flatCotensorMappingIso_uncurry K X Y⟩⟩, ?_⟩
  intro K L X Y j i hj hi
  rw [joyalModelCategory_classes.{u}.1] at hj
  rw [hC] at hi ⊢
  rw [trivialCofibrations, hC, hW]
  obtain ⟨hc, hw⟩ := cartesian_flatTensorPushoutProduct j i hi hj
  refine ⟨hc, ?_⟩
  rintro (h | h)
  · exact ⟨hc, hw (Or.inl h.2)⟩
  · exact ⟨hc, hw (Or.inr ((joyalModelCategory_weakEquivalences_iff j).1 h.2))⟩

end

end HigherToposTheory.MarkedSSet
