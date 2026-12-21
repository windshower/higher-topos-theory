module

public import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy

/-!
# Replacing the generating cofibrations of a Bousfield localization

HTT Remark A.3.7.5 (April 2017, printed p. 911) replaces a small family of
cofibrations by cofibrations between cofibrant objects. Both vertical maps
in the replacement square are weak equivalences in the original model.
The cofibrant resolution of the source is a trivial fibration, as used in
the proof of A.3.7.1.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty Opposite

namespace HigherToposTheory

universe u v s d w j

variable {C : Type u} [Category.{v} C] [orig : ModelCategory C]

/-- A cofibrant arrow with its original weak-equivalence comparison square. -/
structure CofibrantGeneratorReplacement {A B : C} (f : A ⟶ B) where
  source : C
  target : C
  hom : source ⟶ target
  left : source ⟶ A
  right : target ⟶ B
  square : hom ≫ right = left ≫ f
  source_cofibrant : IsCofibrant source
  target_cofibrant : IsCofibrant target
  hom_cofibration : Cofibration hom
  left_weakEquivalence : WeakEquivalence left
  right_weakEquivalence : WeakEquivalence right

namespace CofibrantGeneratorReplacement

attribute [instance] source_cofibrant target_cofibrant hom_cofibration
  left_weakEquivalence right_weakEquivalence

/-- Factor the composite of the actual cofibrant resolution and the original arrow. -/
@[expose] noncomputable def ofHom {A B : C} (f : A ⟶ B) : CofibrantGeneratorReplacement f := by
  let a := CofibrantObject.HoCat.pResolutionObj A
  let d := factorizationData (cofibrations C) (trivialFibrations C) (a ≫ f)
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : WeakEquivalence d.p := (mem_trivialFibrations_iff d.p).1 d.hp |>.2
  exact {
    source := _
    target := d.Z
    hom := d.i
    left := a
    right := d.p
    square := d.fac
    source_cofibrant := inferInstance
    target_cofibrant := isCofibrant_of_cofibration d.i
    hom_cofibration := inferInstance
    left_weakEquivalence := inferInstance
    right_weakEquivalence := inferInstance }

/-- The left comparison in the chosen square is the original cofibrant resolution. -/
theorem ofHom_left {A B : C} (f : A ⟶ B) :
    (ofHom f).left = CofibrantObject.HoCat.pResolutionObj A := rfl

/-- The right comparison is the trivial fibration of the original factorization. -/
theorem ofHom_right_fibration {A B : C} (f : A ⟶ B) : Fibration (ofHom f).right :=
  (mem_trivialFibrations_iff _).1 (factorizationData (cofibrations C) (trivialFibrations C)
    (CofibrantObject.HoCat.pResolutionObj A ≫ f)).hp |>.1

/-- The map from the intermediate pushout to the original target. -/
noncomputable def pushoutDesc {A B : C} {f : A ⟶ B} (r : CofibrantGeneratorReplacement f) :
    Limits.pushout r.hom r.left ⟶ B :=
  Limits.pushout.desc r.right f r.square

/-- The intermediate map with source the original domain, followed by the map to the original
codomain, is the given generator. -/
@[reassoc]
theorem pushout_inr_desc {A B : C} {f : A ⟶ B} (r : CofibrantGeneratorReplacement f) :
    Limits.pushout.inr r.hom r.left ≫ r.pushoutDesc = f :=
  Limits.pushout.inr_desc _ _ _

/-- In the source proof's pushout square, the upper right comparison is weak by left properness. -/
theorem pushout_inl_weakEquivalence {A B : C} {f : A ⟶ B} (r : CofibrantGeneratorReplacement f)
    (hL : IsLeftProper C) : WeakEquivalence (Limits.pushout.inl r.hom r.left) :=
  ((isLeftProper_iff C).1 hL) (IsPushout.of_hasPushout r.hom r.left) inferInstance inferInstance

/-- The other comparison out of the original pushout is weak by the actual triangle. -/
theorem pushoutDesc_weakEquivalence {A B : C} {f : A ⟶ B} (r : CofibrantGeneratorReplacement f)
    (hL : IsLeftProper C) : WeakEquivalence r.pushoutDesc := by
  let : WeakEquivalence (Limits.pushout.inl r.hom r.left) := r.pushout_inl_weakEquivalence hL
  exact weakEquivalence_of_precomp_of_fac (Limits.pushout.inl_desc r.right f r.square)


set_option quotPrecheck false

local notation "Qₘ" => (weakEquivalences C).Q

/-- Applying a contravariant functor on the original localization to the replacement square
identifies inversion of the two horizontal arrows. -/
theorem isIso_map_op_iff {D : Type d} [Category.{w} D] {A B : C} {f : A ⟶ B}
    (r : CofibrantGeneratorReplacement f) (K : (weakEquivalences C).Localizationᵒᵖ ⥤ D) :
    IsIso (K.map ((Qₘ).map f).op) ↔ IsIso (K.map ((Qₘ).map r.hom).op) := by
  let H := (Qₘ).op ⋙ K
  let : IsIso ((Qₘ).map r.left) := Localization.inverts Qₘ _ r.left (mem_weakEquivalences r.left)
  let : IsIso ((Qₘ).map r.right) := Localization.inverts Qₘ _ r.right (mem_weakEquivalences r.right)
  let : IsIso (H.map r.left.op) := K.map_isIso ((Qₘ).map r.left).op
  let : IsIso (H.map r.right.op) := K.map_isIso ((Qₘ).map r.right).op
  change IsIso (H.map f.op) ↔ IsIso (H.map r.hom.op)
  have h : H.map f.op ≫ H.map r.left.op = H.map r.right.op ≫ H.map r.hom.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, r.square]
  rw [← isIso_comp_right_iff (H.map f.op) (H.map r.left.op), h, isIso_comp_left_iff]

section Families

variable {ι : Type j} {A B : ι → C} {f : ∀ i, A i ⟶ B i}
variable (r : ∀ i, CofibrantGeneratorReplacement (f i))

/-- The original generators read as maps in the homotopy category. -/
abbrev localizedGenerators (f : ∀ i, A i ⟶ B i) :
    MorphismProperty (weakEquivalences C).Localization := ofHoms fun i ↦ (Qₘ).map (f i)

private theorem isInvertedBy_op_ofHoms {D : Type d} [Category.{w} D]
    {P : Type*} [Category* P] {X Y : ι → P} (a : ∀ i, X i ⟶ Y i) (K : Pᵒᵖ ⥤ D) :
    (ofHoms a).op.IsInvertedBy K ↔ ∀ i, IsIso (K.map (a i).op) := by
  constructor
  · intro h i
    exact h _ (show (ofHoms a).op (a i).op from ofHoms.mk i)
  · intro h
    have h' : (ofHoms a).IsInvertedBy K.rightOp := by
      rintro X Y a' ⟨i⟩
      have := h i
      change IsIso ((K.map (a i).op).op)
      infer_instance
    exact h'.leftOp

/-- The original generator family and the replacement family give the same inversion tests. -/
theorem isInvertedBy_op_iff {D : Type d} [Category.{w} D]
    (K : (weakEquivalences C).Localizationᵒᵖ ⥤ D) :
    (localizedGenerators f).op.IsInvertedBy K ↔
      (localizedGenerators (fun i ↦ (r i).hom)).op.IsInvertedBy K := by
  rw [isInvertedBy_op_ofHoms, isInvertedBy_op_ofHoms]
  exact forall_congr' fun i ↦ (r i).isIso_map_op_iff K

variable [EnrichedOrdinaryCategory SSet.{s} C]
variable (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)

/-- Fibrant objects have the same derived locality for the original and replacement families. -/
theorem isFibrantMappingLocal_iff (X : C) [IsFibrant X] :
    IsFibrantMappingLocal T hT (localizedGenerators f) X ↔
      IsFibrantMappingLocal T hT (localizedGenerators (fun i ↦ (r i).hom)) X :=
  isInvertedBy_op_iff r (derivedMappingInto T hT X)

/-- The two families determine the same derived local equivalences, on every original
homotopy-category arrow. -/
theorem isDerivedLocalEquivalence_iff {U V : (weakEquivalences C).Localization} (g : U ⟶ V) :
    IsDerivedLocalEquivalence T hT (localizedGenerators f) g ↔
      IsDerivedLocalEquivalence T hT (localizedGenerators (fun i ↦ (r i).hom)) g := by
  constructor
  · exact fun h X _ hX ↦ h X ((isFibrantMappingLocal_iff r T hT X).2 hX)
  · exact fun h X _ hX ↦ h X ((isFibrantMappingLocal_iff r T hT X).1 hX)


/-- A replacement-local fibrant object has the original raw lifting test against each original
cofibration, even when its endpoints are not cofibrant. -/
theorem original_restriction_trivial (hL : IsLeftProper C) (i : ι) [Cofibration (f i)]
    (X : C) [IsFibrant X]
    (hX : IsFibrantMappingLocal T hT (localizedGenerators (fun k ↦ (r k).hom)) X) :
    (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet (f i) X) := by
  have hS : IsDerivedLocalEquivalence T hT (localizedGenerators f) ((Qₘ).map (f i)) :=
    fun Y _ hY ↦ hY _ (show (localizedGenerators f).op ((Qₘ).map (f i)).op from ofHoms.mk i)
  exact (isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hL _ _).1 hS X
    ((isFibrantMappingLocal_iff r T hT X).2 hX)

/-- The morphism class prescribed for a Bousfield localization on the original category. -/
def bousfieldWeakEquivalences (S : MorphismProperty (weakEquivalences C).Localization) :
    MorphismProperty C := fun _ _ g ↦ IsDerivedLocalEquivalence T hT S ((Qₘ).map g)

/-- Both families give the same class of localized weak equivalences on the original category. -/
theorem bousfieldWeakEquivalences_eq :
    bousfieldWeakEquivalences T hT (localizedGenerators f) =
      bousfieldWeakEquivalences T hT (localizedGenerators (fun i ↦ (r i).hom)) := by
  ext U V g
  exact isDerivedLocalEquivalence_iff r T hT ((Qₘ).map g)

/-- The actual horizontal maps of the replacement squares. -/
abbrev replacementMaps (i : ι) : (r i).source ⟶ (r i).target := (r i).hom

/-- Every supplied model for the original local equivalences has exactly the cofibrations,
weak equivalences and fibrations prescribed by the replacement family. -/
theorem suppliedModel_classes (M : ModelCategory C)
    (hC : @cofibrations C _ M.categoryWithCofibrations = @cofibrations C _ orig.categoryWithCofibrations)
    (hW : @weakEquivalences C _ M.categoryWithWeakEquivalences =
      bousfieldWeakEquivalences (orig := orig) T hT (localizedGenerators (orig := orig) f)) :
    @cofibrations C _ M.categoryWithCofibrations = @cofibrations C _ orig.categoryWithCofibrations ∧
    @weakEquivalences C _ M.categoryWithWeakEquivalences =
      bousfieldWeakEquivalences (orig := orig) T hT
        (localizedGenerators (orig := orig) (replacementMaps (orig := orig) r)) ∧
    @fibrations C _ M.categoryWithFibrations =
      (@cofibrations C _ orig.categoryWithCofibrations ⊓ bousfieldWeakEquivalences (orig := orig) T hT
        (localizedGenerators (orig := orig) (replacementMaps (orig := orig) r))).rlp := by
  have h' := hW.trans (bousfieldWeakEquivalences_eq (orig := orig) r T hT)
  refine ⟨hC, h', ?_⟩
  have hM : (@trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences).rlp =
      @fibrations C _ M.categoryWithFibrations := by
    let : ModelCategory C := M
    exact trivialCofibrations_rlp C
  rw [← hM, trivialCofibrations, hC, h']

/-- Every replacement generator is a trivial cofibration in the supplied model. -/
theorem replacement_trivialCofibration (M : ModelCategory C)
    (hC : @cofibrations C _ M.categoryWithCofibrations = @cofibrations C _ orig.categoryWithCofibrations)
    (hW : @weakEquivalences C _ M.categoryWithWeakEquivalences =
      bousfieldWeakEquivalences (orig := orig) T hT (localizedGenerators (orig := orig) f)) (i : ι) :
    @trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
      _ _ (replacementMaps (orig := orig) r i) := by
  rw [trivialCofibrations, hC, (suppliedModel_classes (orig := orig) r T hT M hC hW).2.1]
  refine ⟨(CofibrantGeneratorReplacement.hom_cofibration (orig := orig) (r i)).mem, ?_⟩
  intro X _ hX
  exact hX _ (show (localizedGenerators (orig := orig) (replacementMaps (orig := orig) r)).op
    (((@weakEquivalences C _ orig.categoryWithWeakEquivalences).Q).map
      (replacementMaps (orig := orig) r i)).op from ofHoms.mk i)

end Families
end CofibrantGeneratorReplacement
end HigherToposTheory
