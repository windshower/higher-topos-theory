module

public import HigherToposTheory.Chapter2.CovariantSimplicialModel
public import HigherToposTheory.Chapter5.EnrichedNerveAdjunction
public import HigherToposTheory.Chapter5.SmoothRightFibrationSections
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter2.SimplicialSliceBaseChange

/-!
# Simplicial parameters for slice base change

The original adjunctions on simplicial slices extend to families with a
simplicial parameter. Their ordinary pullback and dependent product are
the ones used in the proof of HTT Lemma 6.1.3.14.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SimplicialUnstraightening

universe u

namespace HigherToposTheory.SimplicialSliceAdjoints

noncomputable section

variable {X Y : SSet.{u}} (f : X ⟶ Y)

local notation "P" => Over.pullback f
local notation "Σₓ" => Over.map f
local notation "Πₓ" => dependentProduct f

/-- The canonical comparison between tensoring the pullback and pulling
back the tensor. Both objects lie over the original source of the base map. -/
def pullbackTensor (A : Over Y) (K : SSet.{u}) :
    (sliceSimplicialTensor X K).obj ((Over.pullback f).obj A) ≅ (Over.pullback f).obj ((sliceSimplicialTensor Y K).obj A) :=
  Over.isoMk (SimplicialSliceBaseChange.pullbackTensorIso f A.hom K)
    (by change pullback.lift _ _ _ ≫ pullback.snd (fst A.left K ≫ A.hom) f = _
        exact pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
theorem pullbackTensor_hom_fst (A : Over Y) (K : SSet.{u}) :
    (pullbackTensor f A K).hom.left ≫ pullback.fst ((sliceSimplicialTensor Y K).obj A).hom f =
      pullback.fst A.hom f ▷ K := by
  apply pullback.lift_fst

@[reassoc (attr := simp)]
theorem pullbackTensor_hom_snd (A : Over Y) (K : SSet.{u}) :
    (pullbackTensor f A K).hom.left ≫ pullback.snd ((sliceSimplicialTensor Y K).obj A).hom f =
      fst _ K ≫ pullback.snd A.hom f := Over.w _

set_option backward.isDefEq.respectTransparency false in
theorem pullbackTensor_naturality {A B : Over Y} {K L : SSet.{u}}
    (i : A ⟶ B) (j : K ⟶ L) :
    sliceSimplicialTensorMap ((Over.pullback f).map i) j ≫ (pullbackTensor f B L).hom =
      (pullbackTensor f A K).hom ≫ (Over.pullback f).map (sliceSimplicialTensorMap i j) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc, pullbackTensor_hom_fst,
      Over.pullback_map_left, pullback.lift_fst]
    rw [← Category.assoc (pullbackTensor f A K).hom.left, pullbackTensor_hom_fst]
    change (((Over.pullback f).map i).left ⊗ₘ j) ≫ (pullback.fst B.hom f ▷ L) =
      (pullback.fst A.hom f ▷ K) ≫ (i.left ⊗ₘ j)
    have hh : ((Over.pullback f).map i).left ≫ pullback.fst B.hom f =
        pullback.fst A.hom f ≫ i.left := by simp only [Over.pullback_map_left, pullback.lift_fst]
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      hh, Category.comp_id, Category.id_comp]
  · exact (Over.w (_ ≫ _)).trans (Over.w (_ ≫ _)).symm

/-- The left adjunction on maps with an arbitrary simplicial parameter. -/
def postcomposeHomEquiv (A : Over X) (B : Over Y) (K : SSet.{u}) :
    SliceParameterizedMap ((Over.map f).obj A) B K ≃ SliceParameterizedMap A ((Over.pullback f).obj B) K :=
  (sliceSimplicialTensorHomEquiv _ _ K).symm.trans
    (((Over.mapPullbackAdj f).homEquiv ((sliceSimplicialTensor X K).obj A) B).trans
      (sliceSimplicialTensorHomEquiv _ _ K))

@[reassoc (attr := simp)]
theorem postcomposeHomEquiv_val_fst (A : Over X) (B : Over Y) (K : SSet.{u})
    (a : SliceParameterizedMap ((Over.map f).obj A) B K) :
    (postcomposeHomEquiv f A B K a).val ≫ pullback.fst B.hom f = a.val := by
  simp only [postcomposeHomEquiv, sliceSimplicialTensorHomEquiv,
    Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact pullback.lift_fst _ _ _

/-- The dependent product adjunction on maps with an arbitrary simplicial
parameter. The comparison uses the actual pullback of the tensor. -/
def dependentProductHomEquiv (A : Over Y) (B : Over X) (K : SSet.{u}) :
    SliceParameterizedMap ((Over.pullback f).obj A) B K ≃ SliceParameterizedMap A ((dependentProduct f).obj B) K :=
  (sliceSimplicialTensorHomEquiv _ _ K).symm.trans
    (((pullbackTensor f A K).homCongr (Iso.refl B)).trans
      (((dependentProductAdjunction f).homEquiv ((sliceSimplicialTensor Y K).obj A) B).trans
        (sliceSimplicialTensorHomEquiv _ _ K)))

theorem postcomposeHomEquiv_reparameterize (A : Over X) (B : Over Y) {K L : SSet.{u}}
    (j : K ⟶ L) (a : SliceParameterizedMap ((Over.map f).obj A) B L) :
    postcomposeHomEquiv f A B K (a.reparameterize j) =
      (postcomposeHomEquiv f A B L a).reparameterize j := by
  apply Subtype.ext
  apply pullback.hom_ext
  · simp only [SliceParameterizedMap.reparameterize, Category.assoc, postcomposeHomEquiv_val_fst]
    rfl
  · change _ ≫ ((Over.pullback f).obj B).hom = _ ≫ ((Over.pullback f).obj B).hom
    exact (postcomposeHomEquiv f A B K (a.reparameterize j)).property.trans
      ((postcomposeHomEquiv f A B L a).reparameterize j).property.symm

set_option backward.isDefEq.respectTransparency false in
theorem dependentProductHomEquiv_reparameterize (A : Over Y) (B : Over X)
    {K L : SSet.{u}} (j : K ⟶ L) (a : SliceParameterizedMap ((Over.pullback f).obj A) B L) :
    dependentProductHomEquiv f A B K (a.reparameterize j) =
      (dependentProductHomEquiv f A B L a).reparameterize j := by
  apply (sliceSimplicialTensorHomEquiv A ((dependentProduct f).obj B) K).symm.injective
  let h := (sliceSimplicialTensorHomEquiv ((Over.pullback f).obj A) B L).symm a
  let T := dependentProductAdjunction f
  let v := sliceSimplicialTensorMap (𝟙 A) j
  let u := sliceSimplicialTensorMap (𝟙 ((Over.pullback f).obj A)) j
  simp only [dependentProductHomEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, Equiv.symm_apply_apply]
  change T.homEquiv _ B ((pullbackTensor f A K).inv ≫ (u ≫ h)) =
    v ≫ T.homEquiv _ B ((pullbackTensor f A L).inv ≫ h)
  rw [← T.homEquiv_naturality_left, ← Category.assoc, ← Category.assoc]
  apply congrArg (fun k ↦ T.homEquiv _ B (k ≫ h))
  have e := pullbackTensor_naturality f (𝟙 A) j
  rw [(Over.pullback f).map_id] at e
  calc
    (pullbackTensor f A K).inv ≫ u =
        (pullbackTensor f A K).inv ≫ (u ≫ (pullbackTensor f A L).hom) ≫
          (pullbackTensor f A L).inv := by simp
    _ = (Over.pullback f).map v ≫ (pullbackTensor f A L).inv := by rw [e]; simp [v]

/-- The postcomposition adjunction on the actual slice simplicial Homs. -/
def postcomposeMappingIso (A : Over X) (B : Over Y) :
    sliceEnrichedMapping ((Over.map f).obj A) B ≅ sliceEnrichedMapping A ((Over.pullback f).obj B) :=
  NatIso.ofComponents (fun d ↦ (postcomposeHomEquiv f A B (stdSimplex.obj d.unop)).toIso)
    (by
      intro d e j
      apply ConcreteCategory.hom_ext
      exact postcomposeHomEquiv_reparameterize f A B (stdSimplex.map j.unop))

/-- The dependent product adjunction on the actual slice simplicial Homs. -/
def dependentProductMappingIso (A : Over Y) (B : Over X) :
    sliceEnrichedMapping ((Over.pullback f).obj A) B ≅ sliceEnrichedMapping A ((dependentProduct f).obj B) :=
  NatIso.ofComponents (fun d ↦ (dependentProductHomEquiv f A B (stdSimplex.obj d.unop)).toIso)
    (by
      intro d e j
      apply ConcreteCategory.hom_ext
      exact dependentProductHomEquiv_reparameterize f A B (stdSimplex.map j.unop))

/-- Postcomposition on a parameterized slice map retains its underlying
simplicial map and postcomposes its structure equation with the base map. -/
def postcomposeFamily {A B : Over X} {K : SSet.{u}} (a : SliceParameterizedMap A B K) :
    SliceParameterizedMap ((Over.map f).obj A) ((Over.map f).obj B) K :=
  ⟨a.val, by
    change a.val ≫ B.hom ≫ f = fst A.left K ≫ A.hom ≫ f
    rw [← Category.assoc, a.property, Category.assoc]⟩

/-- Pullback of a parameterized slice map, given by its two projections
to the given target object and to the new base. -/
def pullbackFamily {A B : Over Y} {K : SSet.{u}} (a : SliceParameterizedMap A B K) :
    SliceParameterizedMap ((Over.pullback f).obj A) ((Over.pullback f).obj B) K :=
  ⟨pullback.lift ((pullback.fst A.hom f ▷ K) ≫ a.val) (fst _ K ≫ pullback.snd A.hom f)
    (by
      change ((pullback.fst A.hom f ▷ K) ≫ a.val) ≫ B.hom =
        (fst (pullback A.hom f) K ≫ pullback.snd A.hom f) ≫ f
      rw [Category.assoc, a.property, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        Category.assoc, pullback.condition, Category.assoc]), pullback.lift_snd _ _ _⟩

@[reassoc (attr := simp)]
theorem pullbackFamily_fst {A B : Over Y} {K : SSet.{u}} (a : SliceParameterizedMap A B K) :
    (pullbackFamily f a).val ≫ pullback.fst B.hom f = (pullback.fst A.hom f ▷ K) ≫ a.val :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pullbackFamily_snd {A B : Over Y} {K : SSet.{u}} (a : SliceParameterizedMap A B K) :
    (pullbackFamily f a).val ≫ pullback.snd B.hom f = fst _ K ≫ pullback.snd A.hom f :=
  pullback.lift_snd _ _ _

private theorem pullbackFamily_reparameterize {A B : Over Y} {K L : SSet.{u}}
    (j : K ⟶ L) (a : SliceParameterizedMap A B L) :
    pullbackFamily f (a.reparameterize j) = (pullbackFamily f a).reparameterize j := by
  apply Subtype.ext
  apply pullback.hom_ext
  · simp only [pullbackFamily_fst, SliceParameterizedMap.reparameterize, Category.assoc]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ a.val) ((whisker_exchange (pullback.fst A.hom f) j).symm)
  · simp only [pullbackFamily_snd, SliceParameterizedMap.reparameterize, Over.pullback_obj_left,
      Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem pullbackFamily_id (A : Over Y) (K : SSet.{u}) :
    pullbackFamily f (SliceParameterizedMap.id A K) = SliceParameterizedMap.id ((Over.pullback f).obj A) K := by
  apply Subtype.ext
  apply pullback.hom_ext
  · simp only [pullbackFamily_fst, SliceParameterizedMap.id,
      CartesianMonoidalCategory.whiskerRight_fst]
    rfl
  · exact pullbackFamily_snd f _

private theorem pullbackFamily_comp {A B C : Over Y} {K : SSet.{u}}
    (a : SliceParameterizedMap A B K) (b : SliceParameterizedMap B C K) :
    pullbackFamily f (a.comp b) = (pullbackFamily f a).comp (pullbackFamily f b) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · simp only [pullbackFamily_fst, SliceParameterizedMap.comp, Category.assoc]
    rw [← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ b.val)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Over.pullback_obj_left, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerRight_fst,
        pullbackFamily_fst]
    · simp only [Category.assoc, Over.pullback_obj_left, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerRight_snd]
  · simp only [pullbackFamily_snd, SliceParameterizedMap.comp,
      Category.assoc, Over.pullback_obj_left,
      CartesianMonoidalCategory.lift_fst_assoc]

/-- The original postcomposition functor acting on the whole simplicial Hom. -/
def enrichedPostcompose : EnrichedFunctor SSet.{u} (Over X) (Over Y) where
  obj := (Over.map f).obj
  map _ _ :=
    { app _ := ↾(postcomposeFamily f)
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro a
        apply Subtype.ext
        rfl }
  map_id _ := by
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    intro _
    apply Subtype.ext
    rfl
  map_comp _ _ _ := by
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    apply Subtype.ext
    rfl

/-- The original pullback functor acting on the whole simplicial Hom. -/
def enrichedPullback : EnrichedFunctor SSet.{u} (Over Y) (Over X) where
  obj := (Over.pullback f).obj
  map _ _ :=
    { app _ := ↾(pullbackFamily f)
      naturality _ _ j := by
        apply ConcreteCategory.hom_ext
        exact pullbackFamily_reparameterize f (stdSimplex.map j.unop) }
  map_id A := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro _
    exact pullbackFamily_id f A (stdSimplex.obj d.unop)
  map_comp _ _ _ := by
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    exact pullbackFamily_comp f a b

private theorem postcomposeHomEquiv_symm_val (A : Over X) (B : Over Y) (K : SSet.{u})
    (a : SliceParameterizedMap A ((P).obj B) K) :
    ((postcomposeHomEquiv f A B K).symm a).val = a.val ≫ pullback.fst B.hom f := by
  simp only [postcomposeHomEquiv, Over.mapPullbackAdj,
    Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The postcomposition adjunction is natural for simplicial families in
both variables. Its enriched left and right functors are the original ones. -/
def postcomposeEnrichedAdjunction :
    SplitUniverseQuillen.EnrichedAdjunction (enrichedPostcompose f) (enrichedPullback f) := by
  apply SplitUniverseQuillen.EnrichedAdjunction.ofHomIso
    (fun A B ↦ (postcomposeMappingIso f A B).symm)
  · intro A B C
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    change (postcomposeFamily f a).comp
        ((postcomposeHomEquiv f B C (stdSimplex.obj d.unop)).symm b) =
      (postcomposeHomEquiv f A C (stdSimplex.obj d.unop)).symm (a.comp b)
    apply Subtype.ext
    simp only [SliceParameterizedMap.comp, postcomposeHomEquiv_symm_val, Category.assoc]
    rfl
  · intro A B C
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    change SliceParameterizedMap A ((P).obj B) (stdSimplex.obj d.unop) at a
    change SliceParameterizedMap B C (stdSimplex.obj d.unop) at b
    change ((postcomposeHomEquiv f A B (stdSimplex.obj d.unop)).symm a).comp b =
      (postcomposeHomEquiv f A C (stdSimplex.obj d.unop)).symm (a.comp (pullbackFamily f b))
    apply Subtype.ext
    simp only [SliceParameterizedMap.comp, postcomposeHomEquiv_symm_val, Category.assoc,
      pullbackFamily_fst]
    rw [← Category.assoc (lift a.val (snd A.left _))]
    apply congrArg (· ≫ b.val)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Over.pullback_obj_left, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
    · simp only [Category.assoc, Over.pullback_obj_left, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerRight_snd]
      rfl

/-- An ordinary slice map as a family independent of its parameter. -/
def constantFamily {S K : SSet.{u}} {A B : Over S} (a : A ⟶ B) :
    SliceParameterizedMap A B K :=
  ⟨fst A.left K ≫ a.left, by rw [Category.assoc, Over.w]⟩

private theorem constantFamily_comp {S K : SSet.{u}} {A B C : Over S}
    (a : A ⟶ B) (b : B ⟶ C) :
    (constantFamily (K := K) a).comp (constantFamily b) = constantFamily (a ≫ b) := by
  apply Subtype.ext
  simp only [constantFamily, SliceParameterizedMap.comp, Category.assoc,
    CartesianMonoidalCategory.lift_fst_assoc, Over.comp_left]

/-- On a parameter-independent family, enriched pullback is the original
ordinary pullback of the slice triangle. -/
theorem pullbackFamily_constant {A B : Over Y} {K : SSet.{u}} (a : A ⟶ B) :
    pullbackFamily f (constantFamily (K := K) a) = constantFamily ((P).map a) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · simp only [constantFamily, pullbackFamily_fst, Category.assoc, Over.pullback_map_left,
      pullback.lift_fst, CartesianMonoidalCategory.whiskerRight_fst_assoc, Over.pullback_obj_left]
  · simp only [constantFamily, Category.assoc, pullbackFamily_snd, Over.pullback_map_left,
      pullback.lift_snd, Over.pullback_obj_left]

private theorem family_comp_assoc {S K : SSet.{u}} {A B C D : Over S}
    (a : SliceParameterizedMap A B K) (b : SliceParameterizedMap B C K)
    (c : SliceParameterizedMap C D K) : (a.comp b).comp c = a.comp (b.comp c) := by
  apply Subtype.ext
  change lift (lift a.val (snd A.left K) ≫ b.val) (snd A.left K) ≫ c.val =
    lift a.val (snd A.left K) ≫ (lift b.val (snd B.left K) ≫ c.val)
  rw [← Category.assoc]
  apply congrArg (· ≫ c.val)
  apply CartesianMonoidalCategory.hom_ext <;> simp

private abbrev transpose {A : Over Y} {B : Over X} {K : SSet.{u}}
    (a : SliceParameterizedMap A ((Πₓ).obj B) K) : SliceParameterizedMap ((P).obj A) B K :=
  (dependentProductHomEquiv f A B K).symm a

set_option backward.isDefEq.respectTransparency false in
private theorem transpose_eq {A : Over Y} {B : Over X} {K : SSet.{u}}
    (a : SliceParameterizedMap A ((Πₓ).obj B) K) :
    transpose f a = (pullbackFamily f a).comp (constantFamily ((dependentProductAdjunction f).counit.app B)) := by
  let T := dependentProductAdjunction f
  let v := (sliceSimplicialTensorHomEquiv A ((Πₓ).obj B) K).symm a
  apply Subtype.ext
  change (((pullbackTensor f A K).hom ≫ (T.homEquiv _ B).symm v).left) = _
  rw [T.homEquiv_counit]
  simp only [Over.comp_left, SliceParameterizedMap.comp, constantFamily,
    CartesianMonoidalCategory.lift_fst_assoc]
  rw [← Category.assoc (pullbackTensor f A K).hom.left]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst, pullbackFamily_fst]
    rw [← Category.assoc, pullbackTensor_hom_fst]
    rfl
  · exact (Over.w ((pullbackTensor f A K).hom ≫ (P).map v)).trans (pullbackFamily_snd f a).symm

private theorem transpose_comp {A B : Over Y} {C : Over X} {K : SSet.{u}}
    (a : SliceParameterizedMap A B K) (b : SliceParameterizedMap B ((Πₓ).obj C) K) :
    transpose f (a.comp b) = (pullbackFamily f a).comp (transpose f b) := by
  rw [transpose_eq, pullbackFamily_comp, family_comp_assoc, ← transpose_eq]

private theorem transpose_id (B : Over X) (K : SSet.{u}) :
    transpose f (SliceParameterizedMap.id ((Πₓ).obj B) K) =
      constantFamily ((dependentProductAdjunction f).counit.app B) := by
  rw [transpose_eq, pullbackFamily_id]
  apply Subtype.ext
  change lift (fst _ K) (snd _ K) ≫ _ = _
  rw [CartesianMonoidalCategory.lift_fst_snd]
  exact Category.id_comp _

/-- The dependent product carries each simplicial family to the transpose
of that family after the original counit. -/
def dependentProductFamily {A B : Over X} {K : SSet.{u}} (a : SliceParameterizedMap A B K) :
    SliceParameterizedMap ((Πₓ).obj A) ((Πₓ).obj B) K :=
  dependentProductHomEquiv f ((Πₓ).obj A) B K
    ((constantFamily ((dependentProductAdjunction f).counit.app A)).comp a)

private theorem transpose_dependentProductFamily {A B : Over X} {K : SSet.{u}}
    (a : SliceParameterizedMap A B K) :
    transpose f (dependentProductFamily f a) =
      (constantFamily ((dependentProductAdjunction f).counit.app A)).comp a :=
  Equiv.symm_apply_apply _ _

/-- On a parameter-independent family, enriched dependent product is the
ordinary dependent product of the slice triangle. -/
theorem dependentProductFamily_constant {A B : Over X} {K : SSet.{u}} (a : A ⟶ B) :
    dependentProductFamily f (constantFamily (K := K) a) = constantFamily ((Πₓ).map a) := by
  apply (dependentProductHomEquiv f ((Πₓ).obj A) B K).symm.injective
  change transpose f (dependentProductFamily f _) = transpose f (constantFamily _)
  rw [transpose_dependentProductFamily, transpose_eq, pullbackFamily_constant,
    constantFamily_comp, constantFamily_comp, ← CategoryTheory.Functor.comp_map]
  exact congrArg constantFamily ((dependentProductAdjunction f).counit.naturality a).symm

/-- The right adjoint acts on all simplicial parameters by the original
dependent product, with the counit in the original slice. -/
def enrichedDependentProduct : EnrichedFunctor SSet.{u} (Over X) (Over Y) where
  obj := (Πₓ).obj
  map A B :=
    { app _ := ↾(dependentProductFamily f)
      naturality d _ j := by
        apply ConcreteCategory.hom_ext
        intro a
        change SliceParameterizedMap A B (stdSimplex.obj d.unop) at a
        change dependentProductFamily f (a.reparameterize _) =
          (dependentProductFamily f a).reparameterize _
        unfold dependentProductFamily
        rw [← dependentProductHomEquiv_reparameterize]
        congr 1 }
  map_id A := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro _
    change dependentProductFamily f (SliceParameterizedMap.id A (stdSimplex.obj d.unop)) = _
    apply (dependentProductHomEquiv f ((Πₓ).obj A) A _).symm.injective
    change transpose f (dependentProductFamily f _) = transpose f (SliceParameterizedMap.id _ _)
    rw [transpose_dependentProductFamily, transpose_id]
    apply Subtype.ext
    simp only [SliceParameterizedMap.comp, SliceParameterizedMap.id, CartesianMonoidalCategory.lift_fst]
  map_comp A B C := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    change SliceParameterizedMap A B (stdSimplex.obj d.unop) at a
    change SliceParameterizedMap B C (stdSimplex.obj d.unop) at b
    change dependentProductFamily f (a.comp b) =
      (dependentProductFamily f a).comp (dependentProductFamily f b)
    apply (dependentProductHomEquiv f ((Πₓ).obj A) C (stdSimplex.obj d.unop)).symm.injective
    change transpose f (dependentProductFamily f (a.comp b)) =
      transpose f ((dependentProductFamily f a).comp (dependentProductFamily f b))
    rw [transpose_comp, transpose_dependentProductFamily, transpose_dependentProductFamily]
    rw [← family_comp_assoc (pullbackFamily f (dependentProductFamily f a)), ← transpose_eq,
      transpose_dependentProductFamily, family_comp_assoc]

/-- The original pullback and dependent product form an enriched
adjunction, with the ordinary counit used to transpose every simplex. -/
def dependentProductEnrichedAdjunction :
    SplitUniverseQuillen.EnrichedAdjunction (enrichedPullback f) (enrichedDependentProduct f) := by
  apply SplitUniverseQuillen.EnrichedAdjunction.ofHomIso
    (fun A B ↦ (dependentProductMappingIso f A B).symm)
  · intro A B C
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    exact (transpose_comp f a b).symm
  · intro A B C
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    change SliceParameterizedMap A ((Πₓ).obj B) (stdSimplex.obj d.unop) at a
    change SliceParameterizedMap B C (stdSimplex.obj d.unop) at b
    change (transpose f a).comp b = transpose f (a.comp (dependentProductFamily f b))
    rw [transpose_comp, transpose_dependentProductFamily, ← family_comp_assoc (pullbackFamily f a),
      ← transpose_eq]

end

end HigherToposTheory.SimplicialSliceAdjoints
