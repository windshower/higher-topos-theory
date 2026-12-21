module

public import HigherToposTheory.Chapter5.PresheafSimplicialResolutionIndex
public import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalFirstVertex
import HigherToposTheory.Chapter4.CofinalNerve
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-!
# Simplicial resolutions by coproducts of representable presheaves

[HTT Lemma 5.5.8.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=527)
(April 2017, printed p. 509, proof pp. 515–516). Use the small Yoneda density
diagram and its cofinal simplex category. Its pushforward along the opposite
simplex projection is computed by the discrete fibers.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.PresheafSimplicialResolution

open PointwiseKanExtension OrdinaryCorrespondence CategoryOfSimplices

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem relative_iff_absolute {K D : SSet.{v}}
    (c : simplicialRightCone K ⟶ D) :
    PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from D) c ↔ IsColimitDiagram c := by
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_terminal_iff]

private theorem exists_pointwiseKan {B D : SSet.{u + 1}} [B.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (f : (fullSubcategory B P : SSet.{u + 1}) ⟶ D)
    (h : ∀ x : B _⦋0⦌, ∃ c : simplicialRightCone (commaLink P x) ⟶ D,
      simplicialRightConeDiagram.app _ ≫ c =
        linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ f ∧
      IsColimitDiagram c) :
    ∃ F : B ⟶ D, IsPointwiseRelativeLeftKanExtension P f (terminal.from D) (terminal.from B) F := by
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp : categoricalFibrations (terminal.from D) :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  exact (exists_pointwiseRelativeLeftKanExtension_iff P f _ _ hp
    (terminalIsTerminal.hom_ext _ _)).2 fun x ↦ by
      obtain ⟨c, hprefix, hc⟩ := h x
      exact ⟨c, hprefix, terminalIsTerminal.hom_ext _ _, (relative_iff_absolute c).2 hc⟩

private def terminalUndercategory {T : SSet.{v}} (f : T ⟶ ⊤_ SSet.{v}) :
    IsTerminal (simplicialUndercategory f) := by
  refine IsTerminal.ofUniqueHom (fun Y ↦ (simplicialUndercategoryHomEquiv f Y).symm
    ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩) ?_
  intro Y a
  apply (simplicialUndercategoryHomEquiv f Y).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (terminalIsTerminal.hom_ext _ _)

/-- A colimit cone on the actual source of an absolute pointwise left Kan
extension lifts strictly to a colimit cone on the whole extension. -/
private theorem exists_extendColimitCone {B D : SSet.{v}} [B.Quasicategory] [D.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {f : (fullSubcategory B P : SSet.{v}) ⟶ D}
    {F : B ⟶ D}
    (hF : IsPointwiseRelativeLeftKanExtension P f (terminal.from D) (terminal.from B) F)
    (c : simplicialRightCone (fullSubcategory B P : SSet.{v}) ⟶ D)
    (hc : simplicialRightConeDiagram.app _ ≫ c = f) (hcolim : IsColimitDiagram c) :
    ∃ d : simplicialRightCone B ⟶ D,
      simplicialRightConeDiagram.app B ≫ d = F ∧
      simplicialRightConeFunctor.map (fullSubcategory B P).ι ≫ d = c ∧ IsColimitDiagram d := by
  let : (⊤_ SSet.{v}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let p := terminal.from D
  let : InnerFibration p := (quasicategory_iff_innerFibration D).1 inferInstance
  let i := (fullSubcategory B P).ι
  let a : (Δ[0] : SSet.{v}) ⟶ simplicialUndercategory (i ≫ F) :=
    (simplicialUndercategoryHomEquiv (i ≫ F) Δ[0]).symm ⟨c, hc.trans hF.prefix_eq.symm⟩
  let b : (Δ[0] : SSet.{v}) ⟶ simplicialUndercategory (F ≫ p) :=
    (terminalUndercategory _).from _
  let z : (Δ[0] : SSet.{v}) ⟶ relativeSimplicialUndercategory i F p :=
    pullback.lift a b ((terminalUndercategory _).hom_ext _ _)
  let r := simplicialUndercategoryRelativeComparison i F p
  have hr : trivialKanFibrations r :=
    trivialKanFibrations_relativeComparison_of_pointwiseRelativeLeftKanExtension hF
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hr
  let w : (Δ[0] : SSet.{v}) ⟶ simplicialUndercategory F := z ≫ s
  have hw : w ≫ r = z := by rw [Category.assoc, hs, Category.comp_id]
  have hw' : w ≫ simplicialUndercategoryChange (r := i ≫ F) F i (𝟙 D) (by simp) = a := by
    rw [← simplicialUndercategoryRelativeComparison_fst, ← Category.assoc, hw, pullback.lift_fst]
  let d := (simplicialUndercategoryHomEquiv F Δ[0] w).val
  have hd : simplicialRightConeDiagram.app B ≫ d = F :=
    (simplicialUndercategoryHomEquiv F Δ[0] w).property
  have hdc : simplicialRightConeFunctor.map i ≫ d = c := by
    have h := simplicialUndercategoryHomEquiv_change (r := i ≫ F) F i (𝟙 D) (by simp) w
    rw [hw'] at h
    change simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫
      (simplicialUndercategoryHomEquiv F Δ[0] w).val = c
    simpa only [a, Equiv.apply_symm_apply, Category.comp_id] using h.symm
  refine ⟨d, hd, hdc, ?_⟩
  apply (isRelativeColimitDiagram_terminal_iff d).1
  refine (isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension hF d hd).2 ?_
  change HigherToposTheory.IsRelativeColimitDiagram p (simplicialRightConeFunctor.map i ≫ d)
  rw [hdc]
  exact (isRelativeColimitDiagram_terminal_iff c).2 hcolim

private theorem small_nerve {C : Type v} [Category.{v} C] [Small.{u} C] [LocallySmall.{u} C] :
    FunctorToTypes.Small.{u} (nerve C) := fun d ↦
  inferInstanceAs (Small.{u} (Fin (d.unop.len + 1) ⥤ C))

private theorem small_nerve_of_iso {K L : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (e : K ≅ L) : FunctorToTypes.Small.{u} L := fun d ↦
  small_of_injective (f := e.inv.app d) ((mono_iff_injective _).1 inferInstance)

private theorem small_oppositeCategoryOfSimplices (K : SSet.{v}) [FunctorToTypes.Small.{u} K] :
    Small.{u} (CategoryOfSimplices K)ᵒᵖ := by
  let encode (x : (CategoryOfSimplices K)ᵒᵖ) : Σ n : ℕ, K _⦋n⦌ :=
    ⟨x.unop.dim, SSet.yonedaEquiv x.unop.simplex⟩
  apply small_of_injective (f := encode)
  rintro ⟨⟨n, x⟩⟩ ⟨⟨m, y⟩⟩ h
  obtain rfl : n = m := congrArg Sigma.fst h
  have hxy : (SSet.yonedaEquiv x : K _⦋n⦌) = SSet.yonedaEquiv y :=
    eq_of_heq ((Sigma.mk.inj_iff.mp h).2)
  obtain rfl := SSet.yonedaEquiv.injective hxy
  rfl

private theorem locallySmall_oppositeCategoryOfSimplices (K : SSet.{v}) :
    LocallySmall.{u} (CategoryOfSimplices K)ᵒᵖ where
  hom_small a b := by
    exact small_of_injective (f := fun f : a ⟶ b ↦ ULift.up.{u} ((oppositeProjection K).map f).down)
      (fun f g h ↦ by
        have hdown : ((oppositeProjection K).map f).down = ((oppositeProjection K).map g).down :=
          ULift.up.inj h
        exact (oppositeProjection K).map_injective (ULift.ext hdown))

private theorem locallySmall_collage {J B : Type v} [SmallCategory J] [SmallCategory B]
    [LocallySmall.{u} J] [LocallySmall.{u} B] (F : J ⥤ B) :
    LocallySmall.{u} (Collage (represented F)) where
  hom_small := by
    rintro (a | a) (b | b)
    · exact inferInstanceAs (Small.{u} (a ⟶ b))
    · exact inferInstanceAs (Small.{u} (F.obj a ⟶ b))
    · exact inferInstanceAs (Small.{u} PEmpty)
    · exact inferInstanceAs (Small.{u} (a ⟶ b))

private theorem small_sourceComma {J B : Type v} [SmallCategory J] [SmallCategory B]
    [Small.{u} J] [LocallySmall.{u} J] [LocallySmall.{u} B] (F : J ⥤ B)
    (x : (nerve (Collage (represented F))) _⦋0⦌) :
    FunctorToTypes.Small.{u} (commaLink (sourceObjects F) x) := by
  obtain ⟨x, rfl⟩ := nerveVertex_surjective x
  let := locallySmall_collage.{u} F
  let e := sourceCommaIso F x
  let : FunctorToTypes.Small.{u} (nerve (CostructuredArrow (source F) x)) := small_nerve
  exact small_nerve_of_iso e

private theorem exists_resolutionExtension {J : Type (u + 1)} [SmallCategory J]
    [Small.{u} J] [LocallySmall.{u} J]
    {B : Type (u + 1)} [SmallCategory B] [LocallySmall.{u} B]
    {A : SSet.{u}} (F : J ⥤ B) (f : nerve J ⟶ printedPresheaves A) :
    ∃ H : nerve (Collage (represented F)) ⟶ printedPresheaves A,
      IsPointwiseRelativeLeftKanExtension (sourceObjects F) ((sourceIso F).inv ≫ f)
        (terminal.from _) (terminal.from _) H := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  apply exists_pointwiseKan
  intro x
  let := small_sourceComma F x
  exact exists_colimitDiagram_functorSpaces
    (linkProjection (fullSubcategory _ (sourceObjects F)).ι (SSet.yonedaEquiv.symm x) ≫
      (sourceIso F).inv ≫ f)

private abbrev ordinaryIndexToOpposite : (AsSmall.{v} SimplexCategory)ᵒᵖ ⥤
    AsSmall.{v} SimplexCategoryᵒᵖ :=
  (AsSmall.down (C := SimplexCategory)).op ⋙ AsSmall.up

private abbrev ordinaryIndexFromOpposite : AsSmall.{v} SimplexCategoryᵒᵖ ⥤
    (AsSmall.{v} SimplexCategory)ᵒᵖ :=
  AsSmall.down ⋙ (AsSmall.up (C := SimplexCategory)).op

/-- The printed opposite simplex nerve identifies with the ordinary nerve
of the actual target of the opposite simplex projection. -/
def indexIso : (simplexCategoryNerve.{v}).op ≅ nerve (AsSmall.{v} SimplexCategoryᵒᵖ) :=
  (nerveOpIso (AsSmall.{v} SimplexCategory)).symm ≪≫
    { hom := nerveMap ordinaryIndexToOpposite
      inv := nerveMap ordinaryIndexFromOpposite
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- The printed degree and the corresponding raised ordinal have the same
vertex under the shape comparison. -/
theorem indexIso_vertex (n : ℕ) :
    indexIso.hom.app (op ⦋0⦌)
      ((nerveOpIso (AsSmall.{v} SimplexCategory)).hom.app (op ⦋0⦌) (nerveVertex (op ⟨⦋n⦌⟩))) =
      nerveVertex (degree n) := by
  have h := Iso.hom_inv_id (nerveOpIso (AsSmall.{v} SimplexCategory))
  change (nerveMap ordinaryIndexToOpposite).app _ (((nerveOpIso _).hom ≫
    (nerveOpIso _).inv).app _ (nerveVertex (op ⟨⦋n⦌⟩))) = _
  rw [h]
  rfl

/-- The degree vertex of the printed simplicial shape. -/
def degreeVertex (n : ℕ) : (simplexCategoryNerve.{v}).op _⦋0⦌ :=
  indexIso.inv.app (op ⦋0⦌) (nerveVertex (degree n))

/-- A small coproduct with every summand in the literal image of the printed
Yoneda diagram. The witness includes the entire coproduct cone. -/
def IsSmallYonedaCoproduct (A : SSet.{u}) (x : (printedPresheaves A) _⦋0⦌) : Prop :=
  ∃ (I : Type (u + 1)) (_ : Small.{u} I)
    (a : nerve (Discrete I) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj A)
    (c : simplicialRightCone (nerve (Discrete I)) ⟶ printedPresheaves A),
    simplicialRightConeDiagram.app _ ≫ c = a ≫ printedYonedaEmbedding A ∧
      simplicialRightConePoint.app _ ≫ c = SSet.const x ∧ IsColimitDiagram c

/-- A simplicial resolution of a printed presheaf, with its actual
augmentation and the coproduct witnesses at every degree. -/
structure Resolution (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) where
  cone : simplicialRightCone (simplexCategoryNerve.{u + 1}).op ⟶ printedPresheaves A
  apex : simplicialRightConePoint.app _ ≫ cone = SSet.const X
  isColimit : IsColimitDiagram cone
  degreeCoproduct : ∀ n, IsSmallYonedaCoproduct A
    ((simplicialRightConeDiagram.app _ ≫ cone).app (op ⦋0⦌) (degreeVertex n))

private theorem exists_cofinalNerve_small {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] :
    ∃ (I : Type u) (_ : SmallCategory I) (q : nerve (AsSmall.{u + 1} I) ⟶ K), IsCofinal q := by
  let K₀ := FunctorToTypes.shrink.{u} K
  obtain ⟨I, hI, q, hq⟩ := exists_isCofinal_nerve K₀
  let := hI
  let e := nerveAsSmallIso.{u, u, u + 1} I
  let eK := simplicialShrinkLiftIso K
  exact ⟨I, hI, e.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map q ≫ eK.hom,
    (isCofinal_of_isIso e.inv).comp (((isCofinal_cofinalLift_iff q).2 hq).comp
      (isCofinal_of_isIso eK.hom))⟩

private theorem colimitDegree {A : SSet.{u}} {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (α : nerve (CategoryOfSimplices K)ᵒᵖ ⟶ (SSet.uliftFunctor.{u + 1, u}).obj A)
    (H : nerve (Collage (represented (oppositeProjection K))) ⟶ printedPresheaves A)
    (hH : IsPointwiseRelativeLeftKanExtension (sourceObjects (oppositeProjection K))
      ((sourceIso (oppositeProjection K)).inv ≫ α ≫ printedYonedaEmbedding A)
      (terminal.from _) (terminal.from _) H) (n : ℕ) :
    IsSmallYonedaCoproduct A (H.app (op ⦋0⦌) (nerveVertex ((target (oppositeProjection K)).obj (degree n)))) := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  let F := oppositeProjection K
  let z := nerveVertex ((target F).obj (degree n))
  let e := degreeLinkIso F (degree n)
  let v := nerveMap (degreeFiber K n) ≫ e.hom
  let c := simplicialRightConeFunctor.map v ≫ inducedCommaCone (sourceObjects F) H z
  let a := nerveMap (degreeFiber K n ⋙ CostructuredArrow.proj F (degree n)) ≫ α
  let hs : Small.{u} ((Δ[n] : SSet.{u + 1}) ⟶ K) :=
    small_of_injective (f := SSet.yonedaEquiv) SSet.yonedaEquiv.injective
  refine ⟨_, hs, a, c, ?_, ?_, ?_⟩
  · change simplicialJoinInl _ Δ[0] ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 Δ[0]) ≫ _ =
      a ≫ printedYonedaEmbedding A
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl_assoc,
      Category.assoc, hH.prefix_eq]
    have hl : e.hom ≫ linkProjection (fullSubcategory _ (sourceObjects F)).ι
        (SSet.yonedaEquiv.symm z) =
        nerveMap (CostructuredArrow.proj F (degree n)) ≫ (sourceIso F).hom :=
      degreeLinkIso_projection F (degree n)
    rw [reassoc_of% hl, Iso.hom_inv_id_assoc]
    rfl
  · change simplicialJoinInr _ Δ[0] ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 Δ[0]) ≫ _ = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    exact (linkEvaluation_inr_assoc _ _ H).trans (by
    rw [show SSet.yonedaEquiv.symm z = SSet.const z from
      SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]),
      SSet.const_comp])
  · exact (isColimitDiagram_restrict_iff
      ((isCofinal_degreeFiber K n).comp (isCofinal_of_isIso e.hom)) _).1
        ((relative_iff_absolute _).1 (hH.pointwise z))

/-- **HTT Lemma 5.5.8.13.** Every printed presheaf is the colimit of a
simplicial diagram of small coproducts of actual Yoneda representables.
The resolution keeps the original presheaf as its apex. -/
theorem exists_printedPresheaf_simplicialResolution (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) : Nonempty (Resolution A X) := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  let D := printedYonedaDensityIndex A X
  let : FunctorToTypes.Small.{u} D := printedYonedaDensityIndex_degreewiseSmall A X
  obtain ⟨I, hI, q, hq⟩ := exists_cofinalNerve_small (K := D)
  let := hI
  let I' := AsSmall.{u + 1} I
  let K := nerve I'
  let : Small.{u} I' := inferInstanceAs (Small.{u} (ULift.{u + 1} I))
  let : LocallySmall.{u} I' :=
    ⟨fun a b ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (AsSmall.down.obj a ⟶ AsSmall.down.obj b)))⟩
  let : FunctorToTypes.Small.{u} K := small_nerve
  let J := (CategoryOfSimplices K)ᵒᵖ
  let : Small.{u} J := small_oppositeCategoryOfSimplices K
  let : LocallySmall.{u} J := locallySmall_oppositeCategoryOfSimplices K
  let v : nerve J ⟶ D := nerveMap (simplexCategoryFirstVertex I') ≫ q
  have hv : IsCofinal v := (isCofinal_nerveMap_simplexCategoryFirstVertex I').comp hq
  let F := oppositeProjection K
  let : LocallySmall.{u} (AsSmall.{u + 1} SimplexCategoryᵒᵖ) :=
    ⟨fun a b ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (AsSmall.down.obj a ⟶ AsSmall.down.obj b)))⟩
  let α := v ≫ linkProjection (printedYonedaEmbedding A) (SSet.const X)
  obtain ⟨H, hH⟩ := exists_resolutionExtension F (α ≫ printedYonedaEmbedding A)
  let e := sourceIso F
  let r := e.inv ≫ v
  let c := simplicialRightConeFunctor.map r ≫ printedYonedaDensityCone A X
  have hc : simplicialRightConeDiagram.app _ ≫ c = e.inv ≫ α ≫ printedYonedaEmbedding A := by
    change simplicialJoinInl _ Δ[0] ≫ simplicialJoinBifunctor.map (r ×ₘ 𝟙 Δ[0]) ≫ _ = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    exact (congrArg (r ≫ ·) (printedYonedaDensityCone_diagram A X)).trans rfl
  have hcolim : IsColimitDiagram c := (isColimitDiagram_restrict_iff
    ((isCofinal_of_isIso e.inv).comp hv) _).1 (isColimitDiagram_printedYonedaDensityCone A X)
  obtain ⟨a, ha, hac, haColim⟩ := exists_extendColimitCone hH c hc hcolim
  let w := indexIso.hom ≫ nerveMap (target F)
  let d := simplicialRightConeFunctor.map w ≫ a
  have hcof : IsCofinal w := (isCofinal_of_isIso indexIso.hom).comp (isCofinal_target F)
  have apex_naturality {S T : SSet.{u + 1}} (f : S ⟶ T) :
      simplicialRightConePoint.app S ≫ simplicialRightConeFunctor.map f =
        simplicialRightConePoint.app T := by
    have h := (simplicialRightConePoint.naturality f).symm
    change _ = 𝟙 (Δ[0] : SSet.{u + 1}) ≫ _ at h
    exact h.trans (Category.id_comp _)
  refine ⟨⟨d, ?_, (isColimitDiagram_restrict_iff hcof _).1 haColim, fun n ↦ ?_⟩⟩
  · dsimp only [d, c] at *
    rw [← Category.assoc, apex_naturality, ← apex_naturality (fullSubcategory _ (sourceObjects F)).ι,
      Category.assoc, hac, ← Category.assoc, apex_naturality, printedYonedaDensityCone_apex]
  · have hprefix : simplicialRightConeDiagram.app _ ≫ d = w ≫ H := by
      have hw := (simplicialRightConeDiagram.naturality w).symm
      change _ = w ≫ simplicialRightConeDiagram.app _ at hw
      change simplicialRightConeDiagram.app _ ≫ (simplicialRightConeFunctor.map w ≫ a) = _
      rw [← Category.assoc, hw, Category.assoc]
      exact congrArg (w ≫ ·) ha
    rw [hprefix]
    change IsSmallYonedaCoproduct A
      ((indexIso.inv ≫ indexIso.hom ≫ nerveMap (target F) ≫ H).app (op ⦋0⦌) (nerveVertex (degree n)))
    rw [Iso.inv_hom_id_assoc]
    exact colimitDegree α H hH n

end

end HigherToposTheory.PresheafSimplicialResolution
