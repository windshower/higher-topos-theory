module

public import HigherToposTheory.Chapter1.SliceNerve
public import HigherToposTheory.Chapter2.OrdinaryCorrespondences
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherToposTheory.Chapter4.OppositeSimplexLeftFibration
public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import all LeanFormalizations.Quasicategories.NerveJoin

/-!
# Indices for the simplicial resolution by representable presheaves

The represented collage of the opposite simplex projection retains the actual
maps of ordinals. Its target inclusion is cofinal, and the fiber of the
simplex projection at each degree is discrete and cofinal in the corresponding
comma category.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial
open HigherToposTheory.OrdinaryCorrespondence

namespace HigherToposTheory.PresheafSimplicialResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {J B : Type u} [SmallCategory J] [SmallCategory B]

/-- The correspondence represented by the given functor in its first variable. -/
@[expose] def represented (F : J ⥤ B) : Correspondence J B where
  obj x := F.obj x.1.unop ⟶ x.2
  map f := TypeCat.ofHom fun h ↦ F.map f.1.unop ≫ h ≫ f.2
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [Category.assoc]

/-- The left row of the represented collage. -/
@[expose] def source (F : J ⥤ B) : J ⥤ Collage (represented F) where
  obj x := Sum.inl x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The right row of the represented collage. -/
@[expose] def target (F : J ⥤ B) : B ⥤ Collage (represented F) where
  obj x := Sum.inr x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The transition from a source object to the target over its image. -/
@[expose] def transition (F : J ⥤ B) (x : J) : (source F).obj x ⟶ (target F).obj (F.obj x) :=
  𝟙 _

/-- The right row is cofinal, with initial arrows given by the identities at
the images under the original functor. -/
theorem isCofinal_target (F : J ⥤ B) : IsCofinal (nerveMap (target F)) := by
  apply (isCofinal_nerveMap_iff _).2
  rintro (a | b)
  · let z : StructuredArrow ((source F).obj a) (target F) := .mk (transition F a)
    apply isWeaklyContractible_nerve_of_isInitial (c := z)
    refine IsInitial.ofUniqueHom (fun y ↦ StructuredArrow.homMk
      (show F.obj a ⟶ y.right from y.hom) ?_) ?_
    · change F.map (𝟙 a) ≫ (𝟙 (F.obj a)) ≫ y.hom = y.hom
      rw [F.map_id, Category.id_comp]
      exact Category.id_comp (show F.obj a ⟶ y.right from y.hom)
    · intro y f
      apply StructuredArrow.hom_ext
      change f.right = y.hom
      have h := StructuredArrow.w f
      change F.map (𝟙 a) ≫ (𝟙 (F.obj a)) ≫ f.right = y.hom at h
      simpa using h
  · let z : StructuredArrow ((target F).obj b) (target F) := .mk (𝟙 _)
    apply isWeaklyContractible_nerve_of_isInitial (c := z)
    refine IsInitial.ofUniqueHom (fun y ↦ StructuredArrow.homMk
      (show b ⟶ y.right from y.hom) ?_) ?_
    · exact Category.id_comp (show b ⟶ y.right from y.hom)
    · intro y f
      apply StructuredArrow.hom_ext
      change f.right = y.hom
      have h := StructuredArrow.w f
      change (𝟙 b) ≫ f.right = y.hom at h
      simpa using h

instance sourceFaithful (F : J ⥤ B) : (source F).Faithful where
  map_injective h := h

instance sourceFull (F : J ⥤ B) : (source F).Full where
  map_surjective f := ⟨f, rfl⟩

/-- The full subcategory selecting precisely the original source row. -/
@[expose] def sourceObjects (F : J ⥤ B) : ObjectProperty (nerve (Collage (represented F))).HomotopyCategory :=
  fun x ↦ ∃ a : J, nerveEquiv (SSet.HomotopyCategory.objEquiv x) = (source F).obj a

private theorem sourceVertices (F : J ⥤ B) (x : (nerve J) _⦋0⦌) :
    sourceObjects F (SSet.HomotopyCategory.mk ((nerveMap (source F)).app (op ⦋0⦌) x)) :=
  ⟨x.obj 0, rfl⟩

/-- The nerve of the original source row has exactly the simplices of the
selected full subcategory. -/
private theorem range_source (F : J ⥤ B) :
    Subcomplex.range (nerveMap (source F)) = fullSubcategory _ (sourceObjects F) := by
  apply le_antisymm (range_le_fullSubcategory_of_vertices _ _ (sourceVertices F))
  rintro ⟨⟨n⟩⟩ x hx
  change ∃ y : (nerve J) _⦋n⦌, (nerveMap (source F)).app (op ⦋n⦌) y = x
  have h (k : Fin (n + 1)) : ∃ a : J, (source F).obj a = x.obj k := by
    obtain ⟨a, ha⟩ := hx (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)
    exact ⟨a, ha.symm⟩
  exact LeanFormalizations.Quasicategories.lift_chain (source F) x h

private instance mono_sourceNerve (F : J ⥤ B) : Mono (nerveMap (source F)) :=
  LeanFormalizations.Quasicategories.nerveMap_mono_of_injective (source F) (fun _ _ h ↦ Sum.inl.inj h)

/-- The source comparison is an isomorphism over the literal collage nerve. -/
def sourceIso (F : J ⥤ B) :
    nerve J ≅ (fullSubcategory (nerve (Collage (represented F))) (sourceObjects F) : SSet.{u}) := by
  exact asIso (Subcomplex.toRange (nerveMap (source F))) ≪≫
    Subcomplex.eqToIso (range_source F)

@[reassoc]
theorem sourceIso_hom_inclusion (F : J ⥤ B) :
    (sourceIso F).hom ≫ (fullSubcategory _ (sourceObjects F)).ι = nerveMap (source F) := by
  unfold sourceIso
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

open PointwiseKanExtension

private theorem overNerve_projection (b : B) :
    (nerveOvercategoryIso B b).hom ≫ nerveMap (Over.forget b) =
      simplicialOvercategoryProjection (nervePoint b) := by
  apply NatTrans.ext
  funext d
  obtain ⟨⟨n⟩⟩ := d
  apply ConcreteCategory.hom_ext
  intro x
  change ((nerveOvercategoryIso B b).hom.app (op ⦋n⦌) x :
    ComposableArrows (Over b) n) ⋙ Over.forget b = _
  let g := (simplicialOvercategorySimplexEquiv (nervePoint b) ⦋n⦌ x).val
  have h := nerveOvercategoryIso_hom_app_forget b n x
  have hπ := congrArg SSet.yonedaEquiv
    (simplicialOvercategoryProjection_homEquiv (nervePoint b) (SSet.yonedaEquiv.symm x))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_stdSimplex,
    simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at hπ
  change _ = SSet.yonedaEquiv (simplicialJoinInl Δ[n] Δ[0] ≫ g) at hπ
  rw [h, hπ, SSet.yonedaEquiv_naturality]
  rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]

private def overMap (F : J ⥤ B) (b : B) :
    nerve (CostructuredArrow F b) ⟶ simplicialOvercategory (nervePoint b) :=
  nerveMap (CostructuredArrow.toOver F b) ≫ (nerveOvercategoryIso B b).inv

private theorem overMap_projection (F : J ⥤ B) (b : B) :
    overMap F b ≫ simplicialOvercategoryProjection (nervePoint b) =
      nerveMap (CostructuredArrow.proj F b) ≫ nerveMap F := by
  rw [overMap, ← overNerve_projection, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The nerve of the ordinary comma category maps to the literal simplicial
comma by retaining the source chain and its arrows into the selected object. -/
def nerveToLink (F : J ⥤ B) (b : B) :
    nerve (CostructuredArrow F b) ⟶ relativeLink (nerveMap F) (nervePoint b) :=
  pullback.lift (overMap F b) (nerveMap (CostructuredArrow.proj F b)) (overMap_projection F b)

@[reassoc]
theorem nerveToLink_projection (F : J ⥤ B) (b : B) :
    nerveToLink F b ≫ linkProjection (nerveMap F) (nervePoint b) =
      nerveMap (CostructuredArrow.proj F b) :=
  pullback.lift_snd _ _ _

private theorem commaChains_ext {F : J ⥤ B} {b : B} {n : ℕ}
    {x y : ComposableArrows (CostructuredArrow F b) n}
    (h₁ : x ⋙ CostructuredArrow.proj F b = y ⋙ CostructuredArrow.proj F b)
    (h₂ : x ⋙ CostructuredArrow.toOver F b = y ⋙ CostructuredArrow.toOver F b) :
    x = y := by
  refine CategoryTheory.Functor.ext (fun (k : Fin (n + 1)) ↦ ?_) ?_
  · have hk := Functor.congr_obj h₂ k
    have hh := Over.w (eqToHom hk)
    change (Over.forget b).map (eqToHom hk) ≫ (y.obj k).hom = (x.obj k).hom at hh
    rw [eqToHom_map] at hh
    apply CostructuredArrow.obj_ext _ _ (Functor.congr_obj h₁ k)
    rw [eqToHom_map]
    exact hh
  · intro j k f
    apply CostructuredArrow.hom_ext
    simp only [CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left]
    exact Functor.congr_hom h₁ f

private theorem exists_commaChain {F : J ⥤ B} {b : B} {n : ℕ}
    (x : ComposableArrows J n) (y : ComposableArrows (Over b) n)
    (h : x ⋙ F = y ⋙ Over.forget b) :
    ∃ z : ComposableArrows (CostructuredArrow F b) n,
      z ⋙ CostructuredArrow.proj F b = x ∧ z ⋙ CostructuredArrow.toOver F b = y := by
  let e (k : Fin (n + 1)) : F.obj (x.obj k) = (y.obj k).left := Functor.congr_obj h k
  let z := x.toCostructuredArrow F b
    (fun k ↦ eqToHom (e k) ≫ (y.obj k).hom) (fun {i j} f ↦ by
      have hf := Functor.congr_hom h f
      change F.map (x.map f) = eqToHom (e i) ≫ (y.map f).left ≫ eqToHom (e j).symm at hf
      rw [hf]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom (e j).symm), eqToHom_trans, eqToHom_refl, Category.id_comp,
        Over.w])
  refine ⟨z, rfl, ?_⟩
  have he (k : Fin (n + 1)) : (z ⋙ CostructuredArrow.toOver F b).obj k = y.obj k :=
    CostructuredArrow.obj_ext (S := 𝟭 B) _ _ (e k) rfl
  refine CategoryTheory.Functor.ext he ?_
  intro i j f
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left]
  change F.map (x.map f) = (Over.forget b).map (eqToHom (he i)) ≫
    (y.map f).left ≫ (Over.forget b).map (eqToHom (he j).symm)
  rw [eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- The ordinary comma and the literal simplicial comma agree in every degree. -/
instance nerveToLink_isIso (F : J ⥤ B) (b : B) : IsIso (nerveToLink F b) := by
  apply isIso_of_bijective_comp
  intro n
  constructor
  · intro x y hxy
    have h₁ : x ≫ nerveMap (CostructuredArrow.proj F b) =
        y ≫ nerveMap (CostructuredArrow.proj F b) := by
      simpa only [Category.assoc, nerveToLink_projection] using
        congrArg (· ≫ pullback.snd _ _) hxy
    have h₂ : x ≫ nerveMap (CostructuredArrow.toOver F b) =
        y ≫ nerveMap (CostructuredArrow.toOver F b) := by
      have h := congrArg (· ≫ pullback.fst _ _ ≫ (nerveOvercategoryIso B b).hom) hxy
      simpa only [Category.assoc, nerveToLink, pullback.lift_fst_assoc, overMap,
        Iso.inv_hom_id, Category.comp_id] using h
    apply SSet.yonedaEquiv.injective
    apply commaChains_ext
    · change (nerveMap (CostructuredArrow.proj F b)).app _ (SSet.yonedaEquiv x) =
        (nerveMap (CostructuredArrow.proj F b)).app _ (SSet.yonedaEquiv y)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, h₁]
    · change (nerveMap (CostructuredArrow.toOver F b)).app _ (SSet.yonedaEquiv x) =
        (nerveMap (CostructuredArrow.toOver F b)).app _ (SSet.yonedaEquiv y)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, h₂]
  · intro z
    let x := SSet.yonedaEquiv (z ≫ pullback.snd _ _)
    let y := SSet.yonedaEquiv (z ≫ pullback.fst _ _ ≫ (nerveOvercategoryIso B b).hom)
    have h : x ⋙ F = y ⋙ Over.forget b := by
      change (nerveMap F).app _ x = (nerveMap (Over.forget b)).app _ y
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      apply congrArg SSet.yonedaEquiv
      rw [Category.assoc, Category.assoc, Category.assoc, overNerve_projection, pullback.condition]
    obtain ⟨a, ha, hb⟩ := exists_commaChain x y h
    refine ⟨SSet.yonedaEquiv.symm a, pullback.hom_ext ?_ ?_⟩
    · apply (cancel_mono (nerveOvercategoryIso B b).hom).1
      rw [Category.assoc, Category.assoc, nerveToLink, pullback.lift_fst_assoc, overMap,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply SSet.yonedaEquiv.injective
      have e := (SSet.yonedaEquiv : (Δ[n] ⟶ nerve (CostructuredArrow F b)) ≃ _).apply_symm_apply a
      rw [SSet.yonedaEquiv_comp, e]
      exact hb
    · rw [Category.assoc, nerveToLink, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      have e := (SSet.yonedaEquiv : (Δ[n] ⟶ nerve (CostructuredArrow F b)) ≃ _).apply_symm_apply a
      rw [SSet.yonedaEquiv_comp, e]
      exact ha

private theorem sourceLinkPullback (F : J ⥤ B) (x : (nerve (Collage (represented F))) _⦋0⦌) :
    IsPullback
      (pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x)) (nerveMap (source F)))
      (pullback.snd _ _ ≫ (sourceIso F).hom)
      (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x))
      (fullSubcategory _ (sourceObjects F)).ι := by
  refine (IsPullback.of_hasPullback _ (nerveMap (source F))).of_iso
    (Iso.refl _) (Iso.refl _) (sourceIso F) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp only [Iso.refl_hom, Category.comp_id, sourceIso_hom_inclusion]

/-- The actual ordinary comma link of the source full subcategory. -/
def sourceCommaIso (F : J ⥤ B) (x : Collage (represented F)) :
    nerve (CostructuredArrow (source F) x) ≅ commaLink (sourceObjects F) (nerveVertex x) :=
  asIso (nerveToLink (source F) x) ≪≫
    (sourceLinkPullback F (nerveVertex x)).isoPullback

@[reassoc]
theorem sourceCommaIso_projection (F : J ⥤ B) (x : Collage (represented F)) :
    (sourceCommaIso F x).hom ≫
      linkProjection (fullSubcategory _ (sourceObjects F)).ι (nervePoint x) =
      nerveMap (CostructuredArrow.proj (source F) x) ≫ (sourceIso F).hom := by
  rw [sourceCommaIso, Iso.trans_hom, Category.assoc]
  have h := (sourceLinkPullback F (nerveVertex x)).isoPullback_hom_snd
  exact (congrArg (nerveToLink (source F) x ≫ ·) h).trans (nerveToLink_projection_assoc _ _ _)

/-- Regard a map into the given degree as the actual mixed arrow into the
target of the represented collage. -/
@[expose] def degreeCommaToCollage (F : J ⥤ B) (b : B) :
    CostructuredArrow F b ⥤ CostructuredArrow (source F) ((target F).obj b) :=
  (CostructuredArrow.proj F b).toCostructuredArrow (source F) ((target F).obj b)
    (fun x ↦ x.hom) (fun f ↦ by
      change F.map f.left ≫ _ ≫ 𝟙 b = _
      simpa only [Category.comp_id] using CostructuredArrow.w f)

private def degreeCommaFromCollage (F : J ⥤ B) (b : B) :
    CostructuredArrow (source F) ((target F).obj b) ⥤ CostructuredArrow F b :=
  (CostructuredArrow.proj _ _).toCostructuredArrow F b
    (fun x ↦ x.hom) (fun f ↦ by
      have h := CostructuredArrow.w f
      change F.map f.left ≫ _ ≫ 𝟙 b = _ at h
      rw [Category.comp_id] at h
      exact h)

private theorem degreeComma_comp_id (F : J ⥤ B) (b : B) :
    degreeCommaToCollage F b ⋙ degreeCommaFromCollage F b = 𝟭 _ := by
  have he (x : CostructuredArrow F b) :
      ((degreeCommaToCollage F b ⋙ degreeCommaFromCollage F b).obj x) = x :=
    CostructuredArrow.obj_ext _ _ rfl (by
      change F.map (𝟙 _) ≫ x.hom = x.hom
      rw [F.map_id, Category.id_comp])
  refine CategoryTheory.Functor.ext he ?_
  intro x y f
  apply CostructuredArrow.hom_ext
  rw [CostructuredArrow.comp_left, CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left,
    CostructuredArrow.eqToHom_left]
  change f.left = (𝟙 _) ≫ f.left ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private theorem degreeComma_id_comp (F : J ⥤ B) (b : B) :
    degreeCommaFromCollage F b ⋙ degreeCommaToCollage F b = 𝟭 _ := by
  have he (x : CostructuredArrow (source F) ((target F).obj b)) :
      ((degreeCommaFromCollage F b ⋙ degreeCommaToCollage F b).obj x) = x :=
    CostructuredArrow.obj_ext _ _ rfl (Category.id_comp x.hom)
  refine CategoryTheory.Functor.ext he ?_
  intro x y f
  apply CostructuredArrow.hom_ext
  rw [CostructuredArrow.comp_left, CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left,
    CostructuredArrow.eqToHom_left]
  change f.left = (𝟙 _) ≫ f.left ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private def degreeCommaIso (F : J ⥤ B) (b : B) :
    nerve (CostructuredArrow F b) ≅ nerve (CostructuredArrow (source F) ((target F).obj b)) where
  hom := nerveMap (degreeCommaToCollage F b)
  inv := nerveMap (degreeCommaFromCollage F b)
  hom_inv_id := by
    change nerveMap (degreeCommaToCollage F b ⋙ degreeCommaFromCollage F b) = _
    rw [degreeComma_comp_id]
    rfl
  inv_hom_id := by
    change nerveMap (degreeCommaFromCollage F b ⋙ degreeCommaToCollage F b) = _
    rw [degreeComma_id_comp]
    rfl

/-- Identify the Kan extension comma at a target degree with the actual
ordinary comma of the original indexing functor. -/
def degreeLinkIso (F : J ⥤ B) (b : B) :
    nerve (CostructuredArrow F b) ≅
      commaLink (sourceObjects F) (nerveVertex ((target F).obj b)) :=
  degreeCommaIso F b ≪≫ sourceCommaIso F ((target F).obj b)

@[reassoc]
theorem degreeLinkIso_projection (F : J ⥤ B) (b : B) :
    (degreeLinkIso F b).hom ≫ linkProjection (fullSubcategory _ (sourceObjects F)).ι
      (nervePoint ((target F).obj b)) =
      nerveMap (CostructuredArrow.proj F b) ≫ (sourceIso F).hom := by
  rw [degreeLinkIso, Iso.trans_hom, Category.assoc, sourceCommaIso_projection, ← Category.assoc]
  rfl

open CategoryOfSimplices

/-- The raised opposite ordinal in the projection's actual target category. -/
@[expose] def degree (n : ℕ) : AsSmall.{u} SimplexCategoryᵒᵖ := ⟨op ⦋n⦌⟩

/-- The actual discrete degree fiber, included in the incoming comma by the
identity of the original degree. -/
@[expose] def degreeFiber (K : SSet.{u}) (n : ℕ) :
    Discrete ((Δ[n] : SSet.{u}) ⟶ K) ⥤ CostructuredArrow (oppositeProjection K) (degree n) :=
  Discrete.functor fun x ↦ CostructuredArrow.mk
    (Y := op (CategoryOfSimplices.mk x)) (𝟙 _)

/-- The underlying source object of a degree summand is its actual simplex. -/
@[simp]
theorem degreeFiber_obj_left (K : SSet.{u}) (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ K) :
    ((degreeFiber K n).obj ⟨σ⟩).left = op (CategoryOfSimplices.mk σ) :=
  rfl

private def degreeFiberLift (K : SSet.{u}) (n : ℕ)
    (x : CostructuredArrow (oppositeProjection K) (degree n)) :
    StructuredArrow x (degreeFiber K n) := by
  let θ : ⦋n⦌ ⟶ ⦋x.left.unop.dim⦌ := x.hom.down.unop
  refine StructuredArrow.mk (Y := ⟨(restrictSimplex x.left.unop θ).simplex⟩) ?_
  refine CostructuredArrow.homMk (restrictSimplexHom x.left.unop θ).op ?_
  change (oppositeProjection K).map (restrictSimplexHom x.left.unop θ).op ≫ 𝟙 _ = x.hom
  rw [Category.comp_id, oppositeProjection_map_restrictSimplexHom]
  rfl

/-- The strict degree fiber is cofinal in the actual incoming comma. Its
initial lift restricts the original simplex along the prescribed ordinal map. -/
theorem isCofinal_degreeFiber (K : SSet.{u}) (n : ℕ) :
    IsCofinal (nerveMap (degreeFiber K n)) := by
  apply (isCofinal_nerveMap_iff _).2
  intro x
  let z := degreeFiberLift K n x
  apply isWeaklyContractible_nerve_of_isInitial (c := z)
  refine IsInitial.ofUniqueHom (fun y ↦ ?_) (fun y f ↦ ?_)
  · let θ : ⦋n⦌ ⟶ ⦋x.left.unop.dim⦌ := x.hom.down.unop
    have hm := CostructuredArrow.w y.hom
    change (oppositeProjection K).map y.hom.left ≫ 𝟙 _ = x.hom at hm
    rw [Category.comp_id] at hm
    have hw := CategoryOfSimplices.w y.hom.left.unop
    rw [← stdSimplex_map_oppositeProjection y.hom.left, hm] at hw
    have he : z.right = y.right := by
      apply Discrete.ext
      exact hw
    refine StructuredArrow.homMk (eqToHom he) ?_
    apply CostructuredArrow.hom_ext
    apply (oppositeProjection K).map_injective
    have h₁ := CostructuredArrow.w (z.hom ≫ (degreeFiber K n).map (eqToHom he))
    have h₂ := CostructuredArrow.w y.hom
    change _ ≫ 𝟙 _ = x.hom at h₁ h₂
    rw [Category.comp_id] at h₁ h₂
    exact h₁.trans h₂.symm
  · apply StructuredArrow.hom_ext
    exact Subsingleton.elim _ _

end

end HigherToposTheory.PresheafSimplicialResolution
