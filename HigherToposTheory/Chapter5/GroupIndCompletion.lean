module

public import HigherToposTheory.Chapter5.CompactGroups
public import Mathlib.CategoryTheory.Limits.Indization.Category

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.GroupTheory.CoprodI

/-!
# The ordinary Ind-category of finitely presented groups

[HTT Example 5.3.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=398),
April 9, 2017, printed p. 380.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits Opposite
open scoped Cardinal

universe u

namespace HigherToposTheory

noncomputable section

/-- The full category of finitely presented groups. -/
abbrev FinitelyPresentedGroups :=
  ObjectProperty.FullSubcategory (fun G : GrpCat.{u} ↦ Group.IsFinitelyPresented G)

/-- The full embedding of the finitely presented groups into all groups. -/
abbrev finitelyPresentedGroupsInclusion : FinitelyPresentedGroups.{u} ⥤ GrpCat.{u} :=
  ObjectProperty.ι _

private abbrev groupFreeProduct {J : Type u} [SmallCategory J] (F : J ⥤ GrpCat.{u}) :=
  Monoid.CoprodI (fun j ↦ F.obj j : J → Type u)

private abbrev groupFreeProductInclusion {J : Type u} [SmallCategory J]
    (F : J ⥤ GrpCat.{u}) (j : J) : F.obj j →* groupFreeProduct F :=
  Monoid.CoprodI.of (M := (fun i ↦ F.obj i : J → Type u)) (i := j)

private def groupColimitRelations {J : Type u} [SmallCategory J]
    (F : J ⥤ GrpCat.{u}) : Set (groupFreeProduct F) :=
  {r | ∃ (i j : J) (a : i ⟶ j) (x : F.obj i),
    r = groupFreeProductInclusion F i x / groupFreeProductInclusion F j (F.map a x)}

private abbrev groupColimitKernel {J : Type u} [SmallCategory J] (F : J ⥤ GrpCat.{u}) :=
  Subgroup.normalClosure (groupColimitRelations F)

private def groupColimitCocone {J : Type u} [SmallCategory J]
    (F : J ⥤ GrpCat.{u}) : Cocone F where
  pt := GrpCat.of (groupFreeProduct F ⧸ groupColimitKernel F)
  ι.app j := GrpCat.ofHom ((QuotientGroup.mk' _).comp (groupFreeProductInclusion F j))
  ι.naturality i j a := by
    apply GrpCat.ext
    intro x
    change (QuotientGroup.mk' (groupColimitKernel F)) (groupFreeProductInclusion F j (F.map a x)) =
      (QuotientGroup.mk' (groupColimitKernel F)) (groupFreeProductInclusion F i x)
    symm
    apply div_eq_one.mp
    rw [← map_div]
    apply (QuotientGroup.eq_one_iff _).2
    exact Subgroup.subset_normalClosure ⟨i, j, a, x, rfl⟩

private def groupCoconeFreeProductMap {J : Type u} [SmallCategory J] {F : J ⥤ GrpCat.{u}}
    (s : Cocone F) : groupFreeProduct F →* s.pt :=
  Monoid.CoprodI.lift (fun j ↦ (s.ι.app j).hom)

private def groupColimitDesc {J : Type u} [SmallCategory J] {F : J ⥤ GrpCat.{u}}
    (s : Cocone F) : (groupColimitCocone F).pt ⟶ s.pt := by
  refine GrpCat.ofHom (QuotientGroup.lift _ (groupCoconeFreeProductMap s)
    (Subgroup.normalClosure_le_normal ?_))
  rintro _ ⟨i, j, a, x, rfl⟩
  apply MonoidHom.mem_ker.mpr
  rw [map_div]
  apply div_eq_one.mpr
  simp only [groupCoconeFreeProductMap, groupFreeProductInclusion, Monoid.CoprodI.lift_of]
  exact (ConcreteCategory.congr_hom (s.w a) x).symm

private theorem groupColimitDesc_fac {J : Type u} [SmallCategory J] {F : J ⥤ GrpCat.{u}}
    (s : Cocone F) (j : J) :
    (groupColimitCocone F).ι.app j ≫ groupColimitDesc s = s.ι.app j := by
  apply GrpCat.ext
  intro x
  change groupCoconeFreeProductMap s (groupFreeProductInclusion F j x) = (s.ι.app j).hom x
  simp only [groupCoconeFreeProductMap, groupFreeProductInclusion, Monoid.CoprodI.lift_of]

private def groupColimitIsColimit {J : Type u} [SmallCategory J]
    (F : J ⥤ GrpCat.{u}) : IsColimit (groupColimitCocone F) where
  desc := groupColimitDesc
  fac := groupColimitDesc_fac
  uniq s m h := by
    apply GrpCat.hom_ext
    apply (MonoidHom.cancel_right (QuotientGroup.mk'_surjective (groupColimitKernel F))).mp
    apply Monoid.CoprodI.ext_hom
    intro j
    exact congrArg GrpCat.Hom.hom ((h j).trans (groupColimitDesc_fac s j).symm)

private instance groupColimits : HasColimitsOfSize.{u, u} GrpCat.{u} where
  has_colimits_of_shape _ := ⟨fun F ↦ ⟨_, groupColimitIsColimit F⟩⟩

private abbrev freeOne : GrpCat.{u} := GrpCat.of (FreeGroup (ULift.{u} PUnit))

private abbrev freeOneGenerator : ObjectProperty GrpCat.{u} :=
  ObjectProperty.ofObj (fun _ : PUnit.{1} ↦ freeOne)

private def freeOneHom (G : GrpCat.{u}) (x : G) : freeOne ⟶ G :=
  GrpCat.ofHom (FreeGroup.lift (fun _ ↦ x))

private theorem freeOneStrongGenerator : freeOneGenerator.{u}.IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro X Y f g h
    apply GrpCat.ext
    intro x
    simpa [freeOneHom] using ConcreteCategory.congr_hom
      (h _ (ObjectProperty.ofObj_apply _ PUnit.unit) (freeOneHom X x))
      (FreeGroup.of (ULift.up PUnit.unit))
  · intro X Y i _ h
    have hi : Function.Injective i := (GrpCat.mono_iff_injective i).mp inferInstance
    have hs : Function.Surjective i := by
      intro y
      obtain ⟨f, hf⟩ := h _ (ObjectProperty.ofObj_apply _ PUnit.unit) (freeOneHom Y y)
      refine ⟨f (FreeGroup.of (ULift.up PUnit.unit)), ?_⟩
      simpa [freeOneHom] using ConcreteCategory.congr_hom hf (FreeGroup.of (ULift.up PUnit.unit))
    exact (MulEquiv.ofBijective i.hom ⟨hi, hs⟩).toGrpIso.isIso_hom

private instance groupLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{u} GrpCat.{u} := by
  let := Cardinal.fact_isRegular_aleph0.{u}
  apply (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ ℵ₀).2
  refine ⟨freeOneGenerator, inferInstance, freeOneStrongGenerator, ?_⟩
  rintro X ⟨⟨⟩⟩
  rw [← ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
  exact (isFinitelyPresentable_iff_finitelyPresentedGroup freeOne).2 inferInstance


private theorem finitelyPresentedGroups_eq_finitelyPresentable :
    (fun G : GrpCat.{u} ↦ Group.IsFinitelyPresented G) =
      ObjectProperty.isFinitelyPresentable.{u} GrpCat.{u} := by
  funext G
  exact propext (isFinitelyPresentable_iff_finitelyPresentedGroup G).symm

private instance finitelyPresentedGroupsDense : finitelyPresentedGroupsInclusion.{u}.IsDense := by
  change (ObjectProperty.ι (fun G : GrpCat.{u} ↦ Group.IsFinitelyPresented G)).IsDense
  rw [finitelyPresentedGroups_eq_finitelyPresentable]
  infer_instance

private abbrev restrictedGroupYoneda :=
  Presheaf.restrictedYoneda finitelyPresentedGroupsInclusion.{u}

private instance restrictedGroupYonedaPreservesFiltered :
    PreservesFilteredColimitsOfSize.{u, u} restrictedGroupYoneda.{u} where
  preserves_filtered_colimits J _ _ := by
    apply preservesColimitsOfShape_of_evaluation
    intro G
    change PreservesColimitsOfShape J (coyoneda.obj (op G.unop.obj))
    exact (groupCoyoneda_preservesFilteredColimits G.unop.property).preserves_filtered_colimits J

private def finitelyPresentedGroupsYoneda :
    yoneda (C := FinitelyPresentedGroups.{u}) ≅
      finitelyPresentedGroupsInclusion ⋙ restrictedGroupYoneda := by
  refine NatIso.ofComponents (fun G ↦ NatIso.ofComponents
    (fun H ↦ Equiv.toIso ((ObjectProperty.fullyFaithfulι _).homEquiv (X := H.unop) (Y := G)))
    ?_) ?_
  · intros
    rfl
  · intros
    ext
    rfl

private theorem isIndObject_restrictedGroupYoneda (G : GrpCat.{u}) :
    IsIndObject (restrictedGroupYoneda.obj G) := by
  let := Cardinal.fact_isRegular_aleph0.{u}
  obtain ⟨J, _, hJ, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable GrpCat.{u} ℵ₀).exists_colimitsOfShape G
  let := isFiltered_of_isCardinalFiltered J (ℵ₀ : Cardinal.{u})
  let F : J ⥤ FinitelyPresentedGroups.{u} := ObjectProperty.lift _ p.diag (fun j ↦ by
    change (fun G : GrpCat.{u} ↦ Group.IsFinitelyPresented G) (p.diag.obj j)
    rw [finitelyPresentedGroups_eq_finitelyPresentable,
      ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
    exact p.prop_diag_obj j)
  let c := restrictedGroupYoneda.mapCocone p.toColimitPresentation.cocone
  let e : F ⋙ yoneda ≅ p.diag ⋙ restrictedGroupYoneda :=
    isoWhiskerLeft F finitelyPresentedGroupsYoneda
  exact .mk (.ofCocone ((Cocone.precompose e.hom).obj c)
    ((IsColimit.precomposeHomEquiv e c).2 (isColimitOfPreserves restrictedGroupYoneda p.isColimit)))

private def restrictedGroupYonedaToFullInd :
    GrpCat.{u} ⥤ ObjectProperty.FullSubcategory (IsIndObject (C := FinitelyPresentedGroups.{u})) :=
  ObjectProperty.lift _ restrictedGroupYoneda isIndObject_restrictedGroupYoneda

private instance restrictedGroupYonedaToFullIndEquivalence :
    restrictedGroupYonedaToFullInd.{u}.IsEquivalence := by
  let ff : restrictedGroupYoneda.{u}.FullyFaithful := .ofFullyFaithful _
  let ff' := Functor.FullyFaithful.ofCompFaithful (F := restrictedGroupYonedaToFullInd.{u})
    (G := ObjectProperty.ι _) ff
  let := ff'.full
  let := ff'.faithful
  let : restrictedGroupYonedaToFullInd.{u}.EssSurj := ⟨fun P ↦ by
    obtain ⟨p⟩ := P.property.nonempty_presentation
    let F := p.F ⋙ finitelyPresentedGroupsInclusion
    let c := restrictedGroupYoneda.mapCocone (colimit.cocone F)
    let e : p.F ⋙ yoneda ≅ F ⋙ restrictedGroupYoneda :=
      isoWhiskerLeft _ finitelyPresentedGroupsYoneda
    let hc := (IsColimit.precomposeHomEquiv e c).2
      (isColimitOfPreserves restrictedGroupYoneda (colimit.isColimit F))
    exact ⟨colimit F, ⟨ObjectProperty.isoMk _ (hc.coconePointUniqueUpToIso p.coconeIsColimit)⟩⟩⟩
  exact {}

/-- HTT Example 5.3.0.1. The ordinary Ind-category of finitely presented groups is
equivalent to the category of all groups, via the actual restricted Yoneda functor. -/
def groupsEquivIndFinitelyPresented :
    GrpCat.{u} ≌ Ind FinitelyPresentedGroups.{u} :=
  restrictedGroupYonedaToFullInd.asEquivalence.trans (Ind.equivalence _).symm

/-- The presheaf of a group is its ordinary Hom functor restricted to finitely presented groups. -/
def groupsEquivIndFinitelyPresented_inclusion :
    groupsEquivIndFinitelyPresented.{u}.functor ⋙ Ind.inclusion _ ≅
      Presheaf.restrictedYoneda finitelyPresentedGroupsInclusion :=
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (Ind.equivalence _).counitIso _ ≪≫ Functor.leftUnitor _)

private def groupIndYonedaInclusion :
    (finitelyPresentedGroupsInclusion.{u} ⋙ groupsEquivIndFinitelyPresented.functor) ⋙
      Ind.inclusion _ ≅ Ind.yoneda ⋙ Ind.inclusion _ :=
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ groupsEquivIndFinitelyPresented_inclusion ≪≫
    finitelyPresentedGroupsYoneda.symm ≪≫ Ind.yonedaCompInclusion.symm

/-- On the finitely presented groups the equivalence gives the actual Ind Yoneda embedding. -/
def finitelyPresentedGroupsInclusion_comp_groupsEquivInd :
    finitelyPresentedGroupsInclusion.{u} ⋙ groupsEquivIndFinitelyPresented.functor ≅ Ind.yoneda :=
  NatIso.ofComponents
    (fun G ↦ Ind.inclusion.fullyFaithful.preimageIso (groupIndYonedaInclusion.app G)) (by
    intro G H f
    apply (Ind.inclusion _).map_injective
    simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.map_preimage]
    exact groupIndYonedaInclusion.hom.naturality f)

end

end HigherToposTheory
