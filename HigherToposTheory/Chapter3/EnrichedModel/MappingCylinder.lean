module

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# The enriched mapping cylinder

The mapping cylinder used in HTT A.3.5.6 (April 2017, printed pp. 893–894)
has two full blocks and a mixed arrow from each source object to its image.
The reverse Hom is the initial object of the enriching category.
-/

@[expose] public section

noncomputable section

namespace HigherToposTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v w c d e

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {C : Type c} {D : Type d} [EnrichedCategory V C] [EnrichedCategory V D]

/-- The objects of the mapping cylinder of an enriched functor are the two disjoint blocks. -/
def EnrichedMappingCylinder (_ : EnrichedFunctor V C D) : Type (max c d) := C ⊕ D

namespace EnrichedMappingCylinder

variable (F : EnrichedFunctor V C D)

/-- Inclusion of an object of the source. -/
def source (c : C) : EnrichedMappingCylinder F := Sum.inl c

/-- Inclusion of an object of the target. -/
def target (d : D) : EnrichedMappingCylinder F := Sum.inr d

variable [HasInitial V]

/-- The four original Hom objects of the enriched mapping cylinder. -/
def hom : EnrichedMappingCylinder F → EnrichedMappingCylinder F → V
  | .inl a, .inl b => a ⟶[V] b
  | .inl a, .inr b => F.obj a ⟶[V] b
  | .inr _, .inl _ => ⊥_ V
  | .inr a, .inr b => a ⟶[V] b

variable [BraidedCategory V] [MonoidalClosed V]

/-- An initial left tensor factor makes the tensor initial. -/
def zeroTensor (A : V) : IsInitial ((⊥_ V) ⊗ A) :=
  initialIsInitial.isInitialObj (tensorRight A) _

/-- An initial right tensor factor makes the tensor initial. -/
def tensorZero (A : V) : IsInitial (A ⊗ (⊥_ V)) :=
  initialIsInitial.isInitialObj (tensorLeft A) _

/-- Composition in each of the original Hom blocks. -/
def composition :
    (a b c : EnrichedMappingCylinder F) → (hom F a b ⊗ hom F b c) ⟶ hom F a c
  | .inl a, .inl b, .inl c => eComp V a b c
  | .inl a, .inl b, .inr c => (F.map a b ▷ _) ≫ eComp V (F.obj a) (F.obj b) c
  | .inl a, .inr b, .inr c => eComp V (F.obj a) b c
  | .inr a, .inr b, .inr c => eComp V a b c
  | .inr _, .inl _, _ => (zeroTensor _).to _
  | .inl _, .inr _, .inl _ => (tensorZero _).to _
  | .inr _, .inr _, .inl _ => (tensorZero _).to _

/-- Composition in the cylinder acts by `F` on source morphisms entering the target block. -/
instance : EnrichedCategory V (EnrichedMappingCylinder F) where
  Hom := hom F
  id
    | .inl a => eId V a
    | .inr a => eId V a
  comp := composition F
  id_comp := by
    rintro (a | a) (b | b)
    · exact e_id_comp V a b
    · dsimp only [hom, composition]
      rw [← comp_whiskerRight_assoc, F.map_id]
      exact e_id_comp V (F.obj a) b
    · exact initialIsInitial.hom_ext _ _
    · exact e_id_comp V a b
  comp_id := by
    rintro (a | a) (b | b)
    · exact e_comp_id V a b
    · exact e_comp_id V (F.obj a) b
    · exact initialIsInitial.hom_ext _ _
    · exact e_comp_id V a b
  assoc := by
    rintro (a | a) (b | b) (c | c) (d | d)
    all_goals dsimp only [hom, composition]
    all_goals try first
      | exact ((zeroTensor _).isInitialObj (tensorLeft _) _).hom_ext _ _
      | exact ((tensorZero _).isInitialObj (tensorLeft _) _).hom_ext _ _
      | exact (zeroTensor _).hom_ext _ _
      | exact e_assoc V _ _ _ _
    · rw [← comp_whiskerRight_assoc, F.map_comp, tensorHom_def,
        comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        ← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc,
        e_assoc, ← whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
    · rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc, e_assoc,
        ← whisker_exchange_assoc]

/-- The source block includes with its original Hom maps. -/
def sourceInclusion : EnrichedFunctor V C (EnrichedMappingCylinder F) where
  obj := source F
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp a b c := by
    change eComp V a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V a b c
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

/-- The target block includes with its original Hom maps. -/
def targetInclusion : EnrichedFunctor V D (EnrichedMappingCylinder F) where
  obj := target F
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp a b c := by
    change eComp V a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V a b c
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

/-- The mixed morphism represented by the identity of the image of a source object. -/
def bridge (a : C) : 𝟙_ V ⟶ source F a ⟶[V] target F (F.obj a) := eId V (F.obj a)

private def precomp {E : Type e} [EnrichedCategory V E] {a b : E}
    (t : 𝟙_ V ⟶ a ⟶[V] b) (c : E) : (b ⟶[V] c) ⟶ (a ⟶[V] c) :=
  (λ_ _).inv ≫ t ▷ _ ≫ eComp V a b c

private def postcomp {E : Type e} [EnrichedCategory V E] {b c : E}
    (t : 𝟙_ V ⟶ b ⟶[V] c) (a : E) : (a ⟶[V] b) ⟶ (a ⟶[V] c) :=
  (ρ_ _).inv ≫ _ ◁ t ≫ eComp V a b c

omit [HasInitial V] [BraidedCategory V] [MonoidalClosed V] in
private theorem precomp_eComp {E : Type e} [EnrichedCategory V E] {a b : E}
    (t : 𝟙_ V ⟶ a ⟶[V] b) (c d : E) :
    eComp V b c d ≫ precomp t d = precomp t c ▷ _ ≫ eComp V a c d := by
  simp only [precomp, comp_whiskerRight_assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← e_assoc,
    associator_inv_naturality_left_assoc, leftUnitor_tensor_inv_assoc,
    Iso.hom_inv_id_assoc]

omit [HasInitial V] [BraidedCategory V] [MonoidalClosed V] in
private theorem eComp_precomp {E : Type e} [EnrichedCategory V E] {b c : E}
    (t : 𝟙_ V ⟶ b ⟶[V] c) (a d : E) :
    (a ⟶[V] b) ◁ precomp t d ≫ eComp V a b d = postcomp t a ▷ _ ≫ eComp V a c d := by
  simp only [precomp, postcomp, whiskerLeft_comp_assoc, comp_whiskerRight_assoc]
  rw [← triangle_assoc_comp_right_inv_assoc, ← associator_naturality_middle_assoc, e_assoc']

private theorem precomp_compatible {E : Type e} [EnrichedCategory V E]
    {a b : EnrichedMappingCylinder F} (G : EnrichedFunctor V (EnrichedMappingCylinder F) E)
    (t : 𝟙_ V ⟶ a ⟶[V] b) (c : EnrichedMappingCylinder F) :
    precomp t c ≫ G.map a c = G.map b c ≫ precomp (t ≫ G.map a b) (G.obj c) := by
  simp only [precomp, Category.assoc, G.map_comp, leftUnitor_inv_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, ← tensorHom_id,
    ← id_tensorHom, Category.id_comp, Category.comp_id]

private theorem postcomp_compatible {E : Type e} [EnrichedCategory V E]
    {b c : EnrichedMappingCylinder F} (G : EnrichedFunctor V (EnrichedMappingCylinder F) E)
    (t : 𝟙_ V ⟶ b ⟶[V] c) (a : EnrichedMappingCylinder F) :
    postcomp t a ≫ G.map a c = G.map a b ≫ postcomp (t ≫ G.map b c) (G.obj a) := by
  simp only [postcomp, Category.assoc, G.map_comp, rightUnitor_inv_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, ← tensorHom_id,
    ← id_tensorHom, Category.id_comp, Category.comp_id]

private theorem precomp_bridge (a : C) (b : D) :
    precomp (bridge F a) (target F b) = 𝟙 (F.obj a ⟶[V] b) :=
  e_id_comp V (F.obj a) b

private theorem postcomp_bridge (a b : C) :
    postcomp (bridge F b) (source F a) = F.map a b := by
  change (ρ_ _).inv ≫ _ ◁ eId V (F.obj b) ≫ (F.map a b ▷ _) ≫
    eComp V (F.obj a) (F.obj b) (F.obj b) = _
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]

section Descent

set_option backward.isDefEq.respectTransparency false

variable {E : Type e} [EnrichedCategory V E]
variable {S : EnrichedFunctor V C E} {T : EnrichedFunctor V D E}
variable (η : GradedNatTrans (𝟙_ (Center V)) S (F.comp V T))

omit [HasInitial V] [BraidedCategory V] [MonoidalClosed V] in
private theorem naturality_precomp (a b : C) :
    S.map a b ≫ postcomp (η.app b) (S.obj a) =
      F.map a b ≫ T.map (F.obj a) (F.obj b) ≫ precomp (η.app a) (T.obj (F.obj b)) := by
  have h := congrArg ((λ_ (a ⟶[V] b)).inv ≫ ·) (η.naturality a b)
  simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom, EnrichedFunctor.comp_map] at h
  rw [← Category.assoc (λ_ _).inv, Iso.inv_hom_id_assoc] at h
  erw [leftUnitor_inv_comp_tensorHom_assoc, rightUnitor_inv_comp_tensorHom_assoc] at h
  unfold precomp postcomp
  erw [Category.assoc] at h
  with_unfolding_all exact h

/-- The two restrictions and their natural transformation extend to the mapping cylinder.
A forward mixed map is the target Hom map followed by precomposition with the component. -/
def desc : EnrichedFunctor V (EnrichedMappingCylinder F) E where
  obj
    | .inl a => S.obj a
    | .inr b => T.obj b
  map
    | .inl a, .inl b => S.map a b
    | .inl a, .inr b => T.map (F.obj a) b ≫ (λ_ _).inv ≫ η.app a ▷ _ ≫
        eComp V (S.obj a) (T.obj (F.obj a)) (T.obj b)
    | .inr _, .inl _ => initial.to _
    | .inr a, .inr b => T.map a b
  map_id := by
    rintro (a | b)
    · exact S.map_id a
    · exact T.map_id b
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals try first
      | exact (zeroTensor _).hom_ext _ _
      | exact (tensorZero _).hom_ext _ _
    · exact S.map_comp a b c
    · change ((F.map a b ▷ _) ≫ eComp V (F.obj a) (F.obj b) c) ≫
          T.map (F.obj a) c ≫ precomp (η.app a) (T.obj c) =
        (S.map a b ⊗ₘ (T.map (F.obj b) c ≫ precomp (η.app b) (T.obj c))) ≫
          eComp V (S.obj a) (S.obj b) (T.obj c)
      erw [Category.assoc, T.map_comp_assoc, precomp_eComp, ← tensorHom_id, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, Category.comp_id, Category.assoc, ← naturality_precomp F η]
      rw [← Category.comp_id (T.map (F.obj b) c),
        ← tensorHom_comp_tensorHom_assoc]
      conv_rhs =>
        rw [← Category.comp_id (S.map a b), ← tensorHom_comp_tensorHom_assoc]
      erw [tensorHom_id, id_tensorHom, eComp_precomp, Category.comp_id]
      rfl
    · change eComp V (F.obj a) b c ≫ T.map (F.obj a) c ≫ precomp (η.app a) (T.obj c) =
        ((T.map (F.obj a) b ≫ precomp (η.app a) (T.obj b)) ⊗ₘ T.map b c) ≫
          eComp V (S.obj a) (T.obj b) (T.obj c)
      erw [T.map_comp_assoc, precomp_eComp, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        Category.comp_id]
    · exact T.map_comp a b c

/-- Descent has the prescribed restriction to the source block. -/
theorem sourceInclusion_comp_desc : (sourceInclusion F).comp V (desc F η) = S := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  simp only [EnrichedFunctor.comp_map, sourceInclusion, source, desc, Category.id_comp, eqToHom_refl,
    Category.comp_id]

/-- Descent has the prescribed restriction to the target block. -/
theorem targetInclusion_comp_desc : (targetInclusion F).comp V (desc F η) = T := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  simp only [EnrichedFunctor.comp_map, targetInclusion, target, desc, Category.id_comp, eqToHom_refl,
    Category.comp_id]

/-- The image of each original mixed identity under descent is the prescribed component. -/
theorem bridge_desc (a : C) :
    bridge F a ≫ (desc F η).map (source F a) (target F (F.obj a)) = η.app a := by
  change eId V (F.obj a) ≫ T.map (F.obj a) (F.obj a) ≫
    (λ_ _).inv ≫ η.app a ▷ _ ≫ eComp V (S.obj a) (T.obj (F.obj a)) (T.obj (F.obj a)) = _
  have hu : (λ_ (𝟙_ V)) = (ρ_ (𝟙_ V)) := Iso.ext unitors_equal
  erw [T.map_id_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    hu, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]

end Descent
section Classification

set_option backward.isDefEq.respectTransparency false

variable {E : Type e} [EnrichedCategory V E]

/-- The images of the original mixed identities form a transformation on the full source Homs. -/
def bridgeTransform (G : EnrichedFunctor V (EnrichedMappingCylinder F) E) :
    GradedNatTrans (𝟙_ (Center V)) ((sourceInclusion F).comp V G)
      (F.comp V ((targetInclusion F).comp V G)) where
  app a := bridge F a ≫ G.map (source F a) (target F (F.obj a))
  naturality a b := by
    rw [← cancel_epi (λ_ (a ⟶[V] b)).inv]
    simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, EnrichedFunctor.comp_map, sourceInclusion, targetInclusion, Category.id_comp]
    erw [rightUnitor_inv_comp_tensorHom_assoc, leftUnitor_inv_comp_tensorHom_assoc]
    change G.map (source F a) (source F b) ≫
        postcomp (bridge F b ≫ G.map (source F b) (target F (F.obj b))) (G.obj (source F a)) =
      (F.map a b ≫ G.map (target F (F.obj a)) (target F (F.obj b))) ≫
        precomp (bridge F a ≫ G.map (source F a) (target F (F.obj a))) (G.obj (target F (F.obj b)))
    erw [Category.assoc (F.map a b), ← precomp_compatible, precomp_bridge, Category.id_comp,
      ← postcomp_compatible, postcomp_bridge]

/-- The functor recovered from its two restrictions and mixed identity images is the original. -/
theorem desc_bridgeTransform (G : EnrichedFunctor V (EnrichedMappingCylinder F) E) :
    desc F (bridgeTransform F G) = G := by
  refine EnrichedFunctor.ext V (fun a ↦ ?_) (fun a b ↦ ?_)
  · cases a <;> rfl
  · cases a with
    | inl a =>
      cases b with
      | inl b =>
        change (𝟙 _ ≫ G.map (source F a) (source F b)) ≫ eqToHom _ = _
        rw [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      | inr b =>
        change ((𝟙 _ ≫ G.map (target F (F.obj a)) (target F b)) ≫
          precomp (bridge F a ≫ G.map (source F a) (target F (F.obj a))) (G.obj (target F b))) ≫
          eqToHom _ = G.map (source F a) (target F b)
        erw [eqToHom_refl, Category.id_comp, Category.comp_id,
          ← precomp_compatible, precomp_bridge, Category.id_comp]
    | inr a =>
      cases b with
      | inl b => exact initialIsInitial.hom_ext _ _
      | inr b =>
        change (𝟙 _ ≫ G.map (target F a) (target F b)) ≫ eqToHom _ = _
        rw [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl

omit [HasInitial V] [BraidedCategory V] [MonoidalClosed V] in
private theorem data_ext {S S' : EnrichedFunctor V C E} {T T' : EnrichedFunctor V D E}
    (hS : S = S') (hT : T = T')
    {η : GradedNatTrans (𝟙_ (Center V)) S (F.comp V T)}
    {η' : GradedNatTrans (𝟙_ (Center V)) S' (F.comp V T')}
    (h : ∀ a, HEq (η.app a) (η'.app a)) :
    (⟨S, T, η⟩ : Σ A : EnrichedFunctor V C E, Σ B : EnrichedFunctor V D E,
      GradedNatTrans (𝟙_ (Center V)) A (F.comp V B)) = ⟨S', T', η'⟩ := by
  subst S'
  subst T'
  obtain rfl : η = η' := GradedNatTrans.ext (funext fun a ↦ eq_of_heq (h a))
  rfl

/-- The enriched universal property of the mapping cylinder of HTT A.3.5.6.
Restriction to the two full blocks and evaluation at the mixed identities equivalently give
an enriched functor on the source, one on the target, and a unit-graded transformation. -/
def functorEquiv : EnrichedFunctor V (EnrichedMappingCylinder F) E ≃
    (Σ S : EnrichedFunctor V C E, Σ T : EnrichedFunctor V D E,
      GradedNatTrans (𝟙_ (Center V)) S (F.comp V T)) where
  toFun G := ⟨(sourceInclusion F).comp V G, (targetInclusion F).comp V G, bridgeTransform F G⟩
  invFun X := desc F X.2.2
  left_inv := desc_bridgeTransform F
  right_inv := by
    rintro ⟨S, T, η⟩
    apply data_ext F (sourceInclusion_comp_desc F η) (targetInclusion_comp_desc F η)
    intro a
    exact heq_of_eq (bridge_desc F η a)

end Classification

/-- The original cylinder retraction applies `F` on the source and fixes the target. -/
def collapse : EnrichedFunctor V (EnrichedMappingCylinder F) D where
  obj
    | .inl a => F.obj a
    | .inr b => b
  map
    | .inl a, .inl b => F.map a b
    | .inl _, .inr _ => 𝟙 _
    | .inr _, .inl _ => initial.to _
    | .inr _, .inr _ => 𝟙 _
  map_id := by
    rintro (a | a)
    · exact F.map_id a
    · exact Category.comp_id _
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals try first
      | exact (zeroTensor _).hom_ext _ _
      | exact (tensorZero _).hom_ext _ _
    · exact F.map_comp a b c
    · change ((F.map a b ▷ _) ≫ eComp V (F.obj a) (F.obj b) c) ≫ 𝟙 _ =
        (F.map a b ⊗ₘ 𝟙 _) ≫ eComp V (F.obj a) (F.obj b) c
      rw [tensorHom_id, Category.comp_id]
    · change eComp V (F.obj a) b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V (F.obj a) b c
      rw [id_tensorHom_id, Category.comp_id, Category.id_comp]
    · change eComp V a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V a b c
      rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

/-- Collapsing after the source inclusion recovers the input functor. -/
theorem sourceInclusion_comp_collapse : (sourceInclusion F).comp V (collapse F) = F := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun a b ↦ ?_)
  change (𝟙 _ ≫ F.map a b) ≫ eqToHom _ = F.map a b
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Collapsing after the target inclusion is the identity. -/
theorem targetInclusion_comp_collapse :
    (targetInclusion F).comp V (collapse F) = EnrichedFunctor.id V D := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun a b ↦ ?_)
  change (𝟙 (a ⟶[V] b) ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The cylinder retraction sends each mixed identity to the identity of its image. -/
theorem bridge_collapse (a : C) :
    bridge F a ≫ (collapse F).map (source F a) (target F (F.obj a)) = eId V (F.obj a) :=
  Category.comp_id _


set_option backward.isDefEq.respectTransparency false in
/-- The deformation to the target has the original mixed identities on the source block
and identities on the target block. -/
def collapseUnit : GradedNatTrans (𝟙_ (Center V))
    (EnrichedFunctor.id V (EnrichedMappingCylinder F))
    ((collapse F).comp V (targetInclusion F)) where
  app
    | .inl a => bridge F a
    | .inr b => eId V (target F b)
  naturality a b := by
    rw [← cancel_epi (λ_ (a ⟶[V] b)).inv]
    simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, rightUnitor_inv_comp_tensorHom_assoc, leftUnitor_inv_comp_tensorHom_assoc,
      EnrichedFunctor.id_map, EnrichedFunctor.comp_map, targetInclusion, Category.id_comp, Category.comp_id]
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change postcomp (bridge F b) (source F a) =
          F.map a b ≫ precomp (bridge F a) (target F (F.obj b))
        erw [postcomp_bridge, precomp_bridge, Category.comp_id]
      | inr b =>
        change (ρ_ _).inv ≫ _ ◁ eId V (target F b) ≫ eComp V (source F a) (target F b) (target F b) =
          𝟙 _ ≫ precomp (bridge F a) (target F b)
        erw [e_comp_id, precomp_bridge, Category.id_comp]
        rfl
    | inr a =>
      cases b with
      | inl b => exact initialIsInitial.hom_ext _ _
      | inr b =>
        change (ρ_ _).inv ≫ _ ◁ eId V b ≫ eComp V a b b =
          𝟙 _ ≫ (λ_ _).inv ≫ eId V a ▷ _ ≫ eComp V a a b
        rw [Category.id_comp, e_comp_id, e_id_comp]

end EnrichedMappingCylinder
end HigherToposTheory
