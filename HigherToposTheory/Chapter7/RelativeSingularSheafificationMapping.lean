module

public import HigherToposTheory.Chapter7.RelativeSingularSheafification
public import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion

/-!
# Sheafification by relative realization, on mapping spaces

[HTT Theorem 7.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=720), printed p. 702.

`unit_mappingSpace_local`: for a projectively cofibrant presheaf `F` and a fibrant homotopy sheaf
`H`, precomposition with the unit `F ⟶ Sing_X |F|_X` is an isomorphism from the mapping space
`Map(Sing_X |F|_X, H)` to `Map(F, H)` in the homotopy category of spaces.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty Opposite SSet
open TopologicalSpace HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeSingularSheafification

noncomputable section

/-- **HTT Theorem 7.1.4.3**, on mapping spaces. The unit `F ⟶ Sing_X |F|_X` induces an isomorphism
on derived mapping spaces into every fibrant homotopy sheaf `H`. -/
theorem unit_mappingSpace_local
    {X : TopCat.{u}} [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    (F : Bᵒᵖ ⥤ SSet.{u})
    [_hCof : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant F]
    (H : Bᵒᵖ ⥤ SSet.{u})
    [hH : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsFibrant H]
    (hSheaf : letI := basisOpensSemilatticeInf hInter
      IsHomotopySheaf (basisOpensCover (B := B)) H) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsIso ((derivedMappingInto (simplicialPresheafSimplicialTensorCotensor B)
      (projectiveKanQuillen_isModelCompatible B) H).map
        ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))).map
          ((relativeRealizationAdjunction X B).unit.app F)).op) := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  let adj := relativeRealizationAdjunction X B
  let Sg := enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)
  let T := simplicialPresheafSimplicialTensorCotensor B
  have hT : T.IsModelCompatible := projectiveKanQuillen_isModelCompatible B
  let QP := MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{u}))
  let QO := MorphismProperty.Q (weakEquivalences (Over X))
  let RF := (relativeRealizationFunctor X B).obj F
  let fac := factorizationData (cofibrations (Bᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Bᵒᵖ ⥤ SSet.{u})) (adj.unit.app F)
  let P := fac.Z
  let a : F ⟶ P := fac.i
  let q : P ⟶ Sg.obj RF := fac.p
  have haq : a ≫ q = adj.unit.app F := fac.fac
  have : Cofibration a := (cofibration_iff _).2 fac.hi
  have : IsCofibrant P := isCofibrant_of_cofibration a
  have hq : WeakEquivalence q := (weakEquivalence_iff _).2 fac.hp.2
  have hqO : WeakEquivalence ((adj.homEquiv P RF).symm q) :=
    isWeakEquivalence_relativeRealization_derivedCounit hBasis hInter hBot hParacompact RF P q
  have hcomp : (relativeRealizationFunctor X B).map a ≫ (adj.homEquiv P RF).symm q = 𝟙 RF := by
    rw [← adj.homEquiv_naturality_left_symm, haq, ← adj.homEquiv_id, Equiv.symm_apply_apply]
  have hRa : WeakEquivalence ((relativeRealizationFunctor X B).map a) :=
    weakEquivalence_of_postcomp_of_fac hcomp
  have hQ := relativeRealization_isQuillenAdjunction X B
  have hCofObj : ∀ (E : Bᵒᵖ ⥤ SSet.{u}) [IsCofibrant E],
      IsCofibrant ((relativeRealizationFunctor X B).obj E) := fun E _ ↦ by
    have := hQ
    exact hQ.isCofibrant_obj E
  have := hCofObj F
  have := hCofObj P
  let S : MorphismProperty (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).Localization :=
    MorphismProperty.ofHoms (fun _ : Unit ↦ QP.map a)
  have hSing : ∀ (Y : Over X) [IsFibrant (Sg.obj Y)], IsFibrantMappingLocal T hT S (Sg.obj Y) := by
    intro Y _ A A' f hf
    have hYf : IsFibrant Y := isFibrant_spacesOverBase Y
    have key : IsIso ((derivedMappingInto T hT (Sg.obj Y)).map (QP.map a).op) := by
      rw [isIso_derivedMappingInto_map_iff]
      have h1 : simplicialGeometricWeakEquivalences
          (eHomWhiskerRight SSet.{u} ((relativeRealizationFunctor X B).map a) Y) := by
        rw [← isIso_derivedMappingInto_map_iff (spacesOverBaseSimplicialTensorCotensor X)
          (spacesOverBase_isModelCompatible X B)]
        have : IsIso (QO.map ((relativeRealizationFunctor X B).map a)) :=
          (weakEquivalence_iff_localization_isIso _).1 hRa
        infer_instance
      have hn := enrichedAdjunctionHom_precomp adj a Y
      have hF : IsIso (enrichedAdjunctionHom adj F Y) :=
        relativeRealization_isIso_enrichedAdjunctionHom X B F Y
      have hP : IsIso (enrichedAdjunctionHom adj P Y) :=
        relativeRealization_isIso_enrichedAdjunctionHom X B P Y
      rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h1 ⊢
      have hn' := congrArg
        (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map) hn
      rw [Functor.map_comp, Functor.map_comp] at hn'
      exact (isIso_comp_left_iff (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (enrichedAdjunctionHom adj P Y)) _).1 (hn' ▸ inferInstance)
    have aux : ∀ {E E' : (weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).Localization} (g : E ⟶ E'),
        S g → IsIso ((derivedMappingInto T hT (Sg.obj Y)).map g.op) := by
      rintro _ _ _ ⟨⟨⟩⟩
      exact key
    exact aux f.unop hf
  -- a sheaf is linked to some `Sing_X Y` by projective weak equivalences of fibrant objects
  let R := CofibrantObject.HoCat.resolutionObj H
  let r : R ⟶ H := CofibrantObject.HoCat.pResolutionObj H
  have : IsFibrant R := isFibrant_of_fibration r
  have hrW : ∀ W, simplicialGeometricWeakEquivalences (r.app W) := by
    have h := (weakEquivalence_iff r).1 inferInstance
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  have hSheafR : IsHomotopySheaf (basisOpensCover (B := B)) R :=
    (isHomotopySheaf_iff_of_weakEquivalence _ r hrW).2 hSheaf
  let η : R ⟶ Sg.obj ((relativeRealizationFunctor X B).obj R) := adj.unit.app R
  have hUnitR : WeakEquivalence η :=
    isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf
      hBasis hInter hBot hParacompact R hSheafR
  have hSgFib : IsFibrant (Sg.obj ((relativeRealizationFunctor X B).obj R)) :=
    relativeSingularPresheaf_isProjectivelyFibrant hInter _
  have hlocR : IsFibrantMappingLocal T hT S R :=
    (isFibrantMappingLocal_iff_of_weakEquivalence T hT S η).2 (hSing _)
  have hlocH : IsFibrantMappingLocal T hT S H :=
    (isFibrantMappingLocal_iff_of_weakEquivalence T hT S r).1 hlocR
  have hiso : IsIso ((derivedMappingInto T hT H).map (QP.map a).op) :=
    hlocH _ (MorphismProperty.ofHoms_iff _ _ |>.2 ⟨(), rfl⟩)
  have hqI : IsIso (QP.map q) := (weakEquivalence_iff_localization_isIso q).1 hq
  have hfac : QP.map (adj.unit.app F) = QP.map a ≫ QP.map q := by
    rw [← QP.map_comp, haq]
  change IsIso ((derivedMappingInto T hT H).map (QP.map (adj.unit.app F)).op)
  rw [hfac, op_comp, Functor.map_comp]
  infer_instance

end

end HigherToposTheory.RelativeSingularSheafification
