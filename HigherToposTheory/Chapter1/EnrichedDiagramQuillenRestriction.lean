module

public import HigherToposTheory.Chapter1.EnrichedDiagramModels
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.SolutionSetCondition

/-!
# Enriched diagram restriction and its Quillen adjunctions

HTT Proposition A.3.3.7. The precomposition functor on the original enriched
functors has both adjoints. Its pointwise action gives the projective right
Quillen and injective left Quillen assertions.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Category Limits Opposite HomotopicalAlgebra MorphismProperty

universe u v w a h p q

namespace HigherToposTheory.EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

variable (A) in
/-- Literal precomposition of both enriched functors and their transformations. -/
def restriction (f : EnrichedFunctor V C D) :
    EnrichedFunctorCategory V D A ⥤ EnrichedFunctorCategory V C A where
  obj F := of (EnrichedFunctor.comp V f F.toEnrichedFunctor)
  map {F G} α := homOfOrdinaryComponents (fun x ↦ component α (f.obj x)) (by
    intro x y
    change (f.map x y ≫ F.toEnrichedFunctor.map (f.obj x) (f.obj y)) ≫
      eHomWhiskerLeft V (F.toEnrichedFunctor.obj (f.obj x)) (component α (f.obj y)) =
      (f.map x y ≫ G.toEnrichedFunctor.map (f.obj x) (f.obj y)) ≫
        eHomWhiskerRight V (component α (f.obj x)) (G.toEnrichedFunctor.obj (f.obj y))
    simp only [assoc, component_naturality α])
  map_id F := ordinaryComponent_ext (fun x ↦ by
    simp only [component_homOfOrdinaryComponents, component_id]
    rfl)
  map_comp α β := ordinaryComponent_ext (fun x ↦ by
    simp only [component_homOfOrdinaryComponents, component_comp])

@[simp]
theorem restriction_map_component (f : EnrichedFunctor V C D)
    {F G : EnrichedFunctorCategory V D A} (α : F ⟶ G) (x : C) :
    component ((restriction A f).map α) x = component α (f.obj x) :=
  by simp only [restriction, component_homOfOrdinaryComponents]

/-- Evaluating a restricted diagram is evaluation at the image of its vertex. -/
def restrictionEvaluation (f : EnrichedFunctor V C D) (x : C) :
    restriction A f ⋙ evaluation x ≅ evaluation (f.obj x) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun α ↦ by
    simpa only [Functor.comp_map, evaluation_map, Iso.refl_hom, comp_id, id_comp]
      using restriction_map_component f α x)


private theorem exists_presheaf_reflection (B : Type p) [Category B]
    [IsLocallyPresentable.{w} B] :
    ∃ (K : Type w) (_ : SmallCategory K) (R : B ⥤ Kᵒᵖ ⥤ Type w), Nonempty (Reflective R) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} B
  let P := isCardinalPresentable B κ
  let K := SmallModel.{w} P.FullSubcategory
  let i : K ⥤ B := (equivSmallModel.{w} P.FullSubcategory).inverse ⋙ P.ι
  let R := Presheaf.restrictedShrinkYoneda.{w} i
  exact ⟨K, inferInstance, R, ⟨{
    L := shrinkYoneda.leftKanExtension i
    adj := Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.leftKanExtensionUnit i)
    toFull := inferInstance
    toFaithful := inferInstance }⟩⟩

private theorem isLeftAdjoint_of_reflector_comp {P : Type*} [Category* P]
    {B : Type*} [Category* B] {E : Type*} [Category* E]
    (R : B ⥤ P) [Reflective R] (F : B ⥤ E) (G : E ⥤ P)
    (b : reflector R ⋙ F ⊣ G) : F.IsLeftAdjoint := by
  let a := reflectorAdjunction R
  have hη (Y : E) : IsIso (a.unit.app (G.obj Y)) := by
    let η : G.obj Y ⟶ R.obj ((reflector R).obj (G.obj Y)) := a.unit.app (G.obj Y)
    have : IsIso ((reflector R).map η) := by
      have ht := a.left_triangle_components (G.obj Y)
      exact ⟨⟨a.counit.app _, ht, by
        apply (cancel_mono (a.counit.app _)).1
        rw [assoc, show (reflector R).map η ≫ a.counit.app _ = 𝟙 _ from ht,
          comp_id, id_comp]⟩⟩
    have : IsIso ((reflector R ⋙ F).map η) :=
      inferInstanceAs (IsIso (F.map ((reflector R).map η)))
    let k := (b.homEquiv (R.obj ((reflector R).obj (G.obj Y))) Y)
      (inv ((reflector R ⋙ F).map η) ≫ (b.homEquiv (G.obj Y) Y).symm (𝟙 _))
    have hk : η ≫ k = 𝟙 _ := by
      dsimp only [k]
      rw [← b.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
    let : IsSplitMono η := ⟨⟨⟨k, hk⟩⟩⟩
    exact Functor.essImage.unit_isIso (mem_essImage_of_unit_isSplitMono (i := R) (A := G.obj Y))
  let eη : G ≅ (G ⋙ reflector R) ⋙ R :=
    NatIso.ofComponents (fun Y ↦ asIso (a.unit.app (G.obj Y)))
      (fun f ↦ a.unit.naturality (G.map f))
  let b' := b.ofNatIsoRight eη
  let e (X : B) (Y : E) : (F.obj X ⟶ Y) ≃ (X ⟶ (G ⋙ reflector R).obj Y) :=
    (Iso.homCongr (F.mapIso (asIso (a.counit.app X))).symm (Iso.refl Y)).trans
      ((b'.homEquiv (R.obj X) Y).trans (Functor.fullyFaithfulOfReflective R).homEquiv.symm)
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivRight e (fun X' X Y f g ↦ ?_)⟩⟩
  apply R.map_injective
  have he (Z : B) (d : F.obj Z ⟶ Y) :
      R.map (e Z Y d) = b'.homEquiv (R.obj Z) Y (F.map (a.counit.app Z) ≫ d) := by
    simp [e]
  rw [R.map_comp, he, he, ← b'.homEquiv_naturality_left]
  congr 1
  simp only [Functor.comp_map, ← assoc, ← F.map_comp]
  congr 2
  exact (a.counit_naturality f).symm

private theorem isLeftAdjoint_of_preservesSmallColimits {B : Type*} [Category* B]
    {E : Type*} [Category* E] [IsLocallyPresentable.{w} B] [LocallySmall.{w} E]
    [HasColimitsOfSize.{w, w} E]
    (F : B ⥤ E) [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint := by
  obtain ⟨K, _, R, ⟨_⟩⟩ := exists_presheaf_reflection.{w} B
  let L := reflector R ⋙ F
  have : L.IsLeftAdjoint := Presheaf.isLeftAdjoint_of_preservesColimits L
  exact isLeftAdjoint_of_reflector_comp R F L.rightAdjoint (Adjunction.ofIsLeftAdjoint L)

private theorem hasLimitsOfSize_of_isLocallyPresentable (B : Type p) [Category B]
    [IsLocallyPresentable.{w} B] : HasLimitsOfSize.{w, w} B := by
  obtain ⟨K, _, R, ⟨_⟩⟩ := exists_presheaf_reflection.{w} B
  exact hasLimits_of_reflective R

private theorem hasLimitsOfSize_of_tensors (T : EnrichedTensors V A)
    [HasLimitsOfSize.{w, w} A] : HasLimitsOfSize.{w, w} (EnrichedFunctorCategory V D A) := by
  let (X : A) : (eCoyoneda V X).IsRightAdjoint := (T.tensorParameterAdjunction X).isRightAdjoint
  let (J : Type w) [SmallCategory J] : Enriched.HasConicalLimitsOfShape J V A :=
    ⟨fun _ ↦ { toHasLimit := inferInstance }⟩
  exact ⟨fun _ _ ↦ hasLimitsOfShape_of_hasConicalLimits⟩

/-- Restriction preserves small colimits since evaluation creates them pointwise. -/
theorem restriction_preservesColimits (S : EnrichedCotensors V A) (f : EnrichedFunctor V C D)
    [HasColimitsOfSize.{w, w} A] : PreservesColimitsOfSize.{w, w} (restriction A f) := by
  constructor
  intro J _
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨isColimit_of_components S _ (fun x ↦ ?_)⟩
  let : PreservesColimitsOfSize.{w, w} (evaluation (V := V) (A := A) (f.obj x)) :=
    evaluation_preservesColimitsOfSize S (f.obj x)
  let : PreservesColimitsOfShape J (restriction A f ⋙ evaluation x) :=
    preservesColimitsOfShape_of_natIso (restrictionEvaluation (A := A) f x).symm
  exact isColimitOfPreserves (restriction A f ⋙ evaluation x) hc

private def isLimit_of_evaluations (T : EnrichedTensors V A) {J : Type*} [Category* J]
    {F : J ⥤ EnrichedFunctorCategory V C A} (c : Cone F)
    (hc : ∀ x : C, IsLimit ((evaluation x).mapCone c)) : IsLimit c := by
  let (X : A) : (eCoyoneda V X).IsRightAdjoint := (T.tensorParameterAdjunction X).isRightAdjoint
  let L (x : C) := (evaluation x).mapCone c
  let h := pointwiseLimitIsLimit F L hc
  let m := h.lift c
  have hm (x : C) : component m x = 𝟙 (L x).pt := by
    apply (hc x).hom_ext
    intro j
    have hfac := congrArg (fun g ↦ component g x) (h.fac c j)
    simp only [pointwiseLimitCone, component_comp, component_homOfOrdinaryComponents] at hfac
    change component m x ≫ (L x).π.app j = 𝟙 _ ≫ (L x).π.app j
    exact hfac.trans (id_comp _).symm
  let (x : C) : IsIso (component m x) :=
    (hm x).symm ▸ (inferInstance : IsIso (𝟙 (c.pt.toEnrichedFunctor.obj x)))
  let : IsIso m := isIso_of_components m
  exact h.ofIsoLimit (Cone.ext (asIso m).symm (fun j ↦ by
    symm
    exact (Iso.inv_comp_eq (α := asIso m)).2 (h.fac c j).symm))

/-- Restriction preserves small limits since evaluation creates them pointwise. -/
theorem restriction_preservesLimits (T : EnrichedTensors V A) (f : EnrichedFunctor V C D)
    [HasLimitsOfSize.{w, w} A] : PreservesLimitsOfSize.{w, w} (restriction A f) := by
  constructor
  intro J _
  let (X : A) : (eCoyoneda V X).IsRightAdjoint := (T.tensorParameterAdjunction X).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape J V A := ⟨fun _ ↦ { toHasLimit := inferInstance }⟩
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨isLimit_of_evaluations T _ (fun x ↦ ?_)⟩
  let : PreservesLimitsOfShape J (evaluation (V := V) (A := A) (f.obj x)) :=
    evaluation_preservesLimitsOfShape (f.obj x)
  let : PreservesLimitsOfShape J (restriction A f ⋙ evaluation x) :=
    preservesLimitsOfShape_of_natIso (restrictionEvaluation (A := A) f x).symm
  exact isLimitOfPreserves (restriction A f ⋙ evaluation x) hc

variable (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
  (f : EnrichedFunctor V C D) [IsLocallyPresentable.{w} A]

include T S in
/-- The literal restriction has a left adjoint, obtained from its continuity and accessibility. -/
theorem restriction_isRightAdjoint : (restriction A f).IsRightAdjoint := by
  let : IsLocallyPresentable.{w} (EnrichedFunctorCategory V C A) := isLocallyPresentable C T S
  let : IsLocallyPresentable.{w} (EnrichedFunctorCategory V D A) := isLocallyPresentable D T S
  let : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable A
  let : HasLimitsOfSize.{w, w} (EnrichedFunctorCategory V D A) := hasLimitsOfSize_of_tensors T
  let : PreservesLimitsOfSize.{w, w} (restriction A f) := restriction_preservesLimits T f
  let : PreservesColimitsOfSize.{w, w} (restriction A f) := restriction_preservesColimits S f
  obtain ⟨κ, hκ, _⟩ := IsLocallyPresentable.exists_cardinal.{w} A
  let : Functor.IsAccessible.{w} (restriction A f) := ⟨κ, hκ, ⟨fun _ ↦ inferInstance⟩⟩
  exact isRightAdjoint_of_preservesLimits_of_solutionSetCondition (restriction A f)
    (SolutionSetCondition.of_isCardinalAccessible.{w} (restriction A f))

include T S in
/-- The literal restriction has a right adjoint because it preserves small colimits. -/
theorem restriction_isLeftAdjoint : (restriction A f).IsLeftAdjoint := by
  let : IsLocallyPresentable.{w} (EnrichedFunctorCategory V C A) := isLocallyPresentable C T S
  let : IsLocallyPresentable.{w} (EnrichedFunctorCategory V D A) := isLocallyPresentable D T S
  let : PreservesColimitsOfSize.{w, w} (restriction A f) := restriction_preservesColimits S f
  exact isLeftAdjoint_of_preservesSmallColimits.{w} (restriction A f)

/-- Enriched left Kan extension, as the left adjoint of the original restriction. -/
def extensionLeft : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A :=
  letI := restriction_isRightAdjoint T S f
  (restriction A f).leftAdjoint

/-- Enriched right Kan extension, as the right adjoint of the original restriction. -/
def extensionRight : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V D A :=
  letI := restriction_isLeftAdjoint T S f
  (restriction A f).rightAdjoint

/-- The left extension–restriction adjunction on the original diagram categories. -/
def extensionLeftAdjunction : extensionLeft T S f ⊣ restriction A f :=
  letI := restriction_isRightAdjoint T S f
  Adjunction.ofIsRightAdjoint _

/-- The restriction–right extension adjunction on the original diagram categories. -/
def extensionRightAdjunction : restriction A f ⊣ extensionRight T S f :=
  letI := restriction_isLeftAdjoint T S f
  Adjunction.ofIsLeftAdjoint _

section Quillen

variable [ModelCategory A]

local notation "Dᶜ" => EnrichedFunctorCategory V C A
local notation "Dᵈ" => EnrichedFunctorCategory V D A

/-- Part (1) of HTT Proposition A.3.3.7. The restriction preserves projective
fibrations and trivial fibrations at each original index object. -/
theorem extensionLeft_isQuillen_projective [ModelCategory Dᶜ] [ModelCategory Dᵈ]
    (hc : fibrations Dᶜ = projectiveFibrations) (hd : fibrations Dᵈ = projectiveFibrations)
    (wc : weakEquivalences Dᶜ = diagramWeakEquivalences)
    (wd : weakEquivalences Dᵈ = diagramWeakEquivalences) :
    IsQuillenAdjunction (extensionLeftAdjunction T S f) where
  map_cofibration := by
    intro U W i hi
    rw [← trivialFibrations_llp] at hi ⊢
    intro X Y p hp
    apply ((extensionLeftAdjunction T S f).hasLiftingProperty_iff i p).2
    apply hi
    rw [trivialFibrations, hd, wd] at hp
    rw [trivialFibrations, hc, wc]
    exact ⟨fun x ↦ by simpa only [restriction_map_component] using hp.1 (f.obj x),
      fun x ↦ by simpa only [restriction_map_component] using hp.2 (f.obj x)⟩
  map_trivialCofibration := by
    intro U W i hi
    rw [← fibrations_llp] at hi ⊢
    intro X Y p hp
    apply ((extensionLeftAdjunction T S f).hasLiftingProperty_iff i p).2
    apply hi
    rw [hc]
    rw [hd] at hp
    exact fun x ↦ by simpa only [restriction_map_component] using hp (f.obj x)

/-- Part (2) of HTT Proposition A.3.3.7. The restriction preserves injective
cofibrations and trivial cofibrations at each original index object. -/
theorem extensionRight_isQuillen_injective [ModelCategory Dᶜ] [ModelCategory Dᵈ]
    (hc : cofibrations Dᶜ = injectiveCofibrations) (hd : cofibrations Dᵈ = injectiveCofibrations)
    (wc : weakEquivalences Dᶜ = diagramWeakEquivalences)
    (wd : weakEquivalences Dᵈ = diagramWeakEquivalences) :
    IsQuillenAdjunction (extensionRightAdjunction T S f) where
  map_cofibration := by
    intro U W i hi
    rw [hd] at hi
    rw [hc]
    exact fun x ↦ by simpa only [restriction_map_component] using hi (f.obj x)
  map_trivialCofibration := by
    intro U W i hi
    rw [trivialCofibrations, hd, wd] at hi
    rw [trivialCofibrations, hc, wc]
    exact ⟨fun x ↦ by simpa only [restriction_map_component] using hi.1 (f.obj x),
      fun x ↦ by simpa only [restriction_map_component] using hi.2 (f.obj x)⟩

/-- HTT Proposition A.3.3.7. The original restriction has both adjoints, with
its left adjunction Quillen in the projective structures and its right
adjunction Quillen in the injective structures. The hypotheses on the tensor,
the enriching objects, and the generating families are supplied by excellence
and the combinatorial enriched model structure. -/
theorem exists_enrichedDiagramRestrictionQuillen [ModelCategory V]
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    (∃ (Pc : ModelCategory Dᶜ) (Pd : ModelCategory Dᵈ),
      letI := Pc
      letI := Pd
      fibrations Dᶜ = projectiveFibrations ∧ fibrations Dᵈ = projectiveFibrations ∧
      weakEquivalences Dᶜ = diagramWeakEquivalences ∧ weakEquivalences Dᵈ = diagramWeakEquivalences ∧
      IsQuillenAdjunction (extensionLeftAdjunction T S f)) ∧
    (∃ (Ic : ModelCategory Dᶜ) (Id : ModelCategory Dᵈ),
      letI := Ic
      letI := Id
      cofibrations Dᶜ = injectiveCofibrations ∧ cofibrations Dᵈ = injectiveCofibrations ∧
      weakEquivalences Dᶜ = diagramWeakEquivalences ∧ weakEquivalences Dᵈ = diagramWeakEquivalences ∧
      IsQuillenAdjunction (extensionRightAdjunction T S f)) := by
  constructor
  · obtain ⟨Pc, _, _, wc, fc, _, _⟩ := exists_projectiveEnrichedDiagramModel (C := C) T S hV hT I J hI hJ
    obtain ⟨Pd, _, _, wd, fd, _, _⟩ := exists_projectiveEnrichedDiagramModel (C := D) T S hV hT I J hI hJ
    let := Pc
    let := Pd
    exact ⟨Pc, Pd, fc, fd, wc, wd, extensionLeft_isQuillen_projective T S f fc fd wc wd⟩
  · obtain ⟨Ic, _, _, _, _, _, cc, wc, _, _, _⟩ :=
      exists_injectiveEnrichedDiagramModel (C := C) T S hV hT I J hI hJ
    obtain ⟨Id, _, _, _, _, _, cd, wd, _, _, _⟩ :=
      exists_injectiveEnrichedDiagramModel (C := D) T S hV hT I J hI hJ
    let := Ic
    let := Id
    exact ⟨Ic, Id, cc, cd, wc, wd, extensionRight_isQuillen_injective T S f cc cd wc wd⟩

end Quillen

end HigherToposTheory.EnrichedFunctorCategory
