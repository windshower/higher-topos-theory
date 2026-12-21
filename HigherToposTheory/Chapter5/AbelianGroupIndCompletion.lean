module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.RestrictedYoneda
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.ULift
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Pi

/-!
# The ordinary Ind-completion of finitely generated abelian groups

[HTT Warning 5.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428)
uses the ordinary category of abelian groups as the Ind-completion of its finitely
generated subcategory. Here the comparison is induced by restricted Yoneda on
the actual inclusion. We use modules over the integers as the ordinary category
of abelian groups.
-/

public section

open CategoryTheory Limits Opposite Presheaf

universe u

namespace HigherToposTheory.AbelianGroupIndCompletion

noncomputable section

variable (R : Type) [Ring R]

private theorem forget_preservesFilteredColimits :
    PreservesFilteredColimits (forget (ModuleCat.{u} R)) where
  preserves_filtered_colimits J _ _ :=
    ⟨fun {F} ↦ by
      apply preservesColimit_of_preserves_colimit_cocone
        (ModuleCat.FilteredColimits.colimitCoconeIsColimit F)
      exact isColimitOfPreserves (forget AddCommGrpCat)
        (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit
          (F ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))⟩

/-- The full inclusion of finitely generated modules. -/
abbrev inclusion : FGModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  (ModuleCat.isFG R).ι

/-- The partially ordered set of finitely generated submodules of a module. -/
abbrev FGSubmodules (M : ModuleCat.{u} R) :=
  {S : Submodule R M // S.FG}

instance (M : ModuleCat.{u} R) : Nonempty (FGSubmodules R M) :=
  ⟨⟨⊥, Submodule.fg_bot⟩⟩

instance (M : ModuleCat.{u} R) : IsDirected (FGSubmodules R M) (· ≤ ·) where
  directed S T := ⟨⟨S.val ⊔ T.val, S.property.sup T.property⟩, le_sup_left, le_sup_right⟩

private abbrev submoduleObject {M : ModuleCat.{u} R} (S : FGSubmodules R M) : ModuleCat.{u} R :=
  ModuleCat.of R S.val

/-- The directed system uses the actual submodule inclusions. -/
def submoduleDiagram (M : ModuleCat.{u} R) : FGSubmodules R M ⥤ FGModuleCat.{u} R where
  obj S := ⟨submoduleObject R S, Module.Finite.iff_fg.2 S.property⟩
  map f := ObjectProperty.homMk (ModuleCat.ofHom (Submodule.inclusion (leOfHom f)))
  map_id _ := by
    apply (inclusion R).map_injective
    ext
    rfl
  map_comp _ _ := by
    apply (inclusion R).map_injective
    ext
    rfl

/-- The cocone is given by the actual embeddings of the finitely generated submodules. -/
def submoduleCocone (M : ModuleCat.{u} R) : Cocone (submoduleDiagram R M ⋙ inclusion R) where
  pt := M
  ι :=
    { app S := ModuleCat.ofHom S.val.subtype
      naturality _ _ _ := by ext; rfl }

/-- Every module is the filtered colimit of its finitely generated submodules, with the
given inclusions as the structure maps. -/
def submoduleCoconeIsColimit (M : ModuleCat.{u} R) : IsColimit (submoduleCocone R M) := by
  let : CategoryTheory.IsFiltered (FGSubmodules R M) := inferInstance
  haveI : PreservesFilteredColimits (forget (ModuleCat.{u} R)) :=
    forget_preservesFilteredColimits R
  haveI : PreservesFilteredColimitsOfSize.{0, u} (forget (ModuleCat.{u} R)) :=
    preservesFilteredColimitsOfSize_of_univLE.{u, u, 0, u} (forget (ModuleCat.{u} R))
  let : ReflectsColimit (submoduleDiagram R M ⋙ inclusion R) (forget (ModuleCat.{u} R)) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget (ModuleCat.{u} R))
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    change M at x
    let S : FGSubmodules R M := ⟨Submodule.span R {x}, Submodule.fg_span_singleton x⟩
    exact ⟨S, ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩, rfl⟩
  · intro S x y h
    refine ⟨S, 𝟙 S, ?_⟩
    change S.val at x y
    have h' : x = y := Subtype.ext (show (x : M) = (y : M) from h)
    rw [h']

/-- The submodule diagram inside the actual category of arrows from finitely
generated modules to `M`. -/
def submoduleToComma (M : ModuleCat.{u} R) :
    FGSubmodules R M ⥤ CostructuredArrow (inclusion R) M :=
  (submoduleDiagram R M).toCostructuredArrow (inclusion R) M (submoduleCocone R M).ι.app
    (fun f ↦ (submoduleCocone R M).w f)

private def rangeInclusion (M : ModuleCat.{u} R)
    (X : CostructuredArrow (inclusion R : FGModuleCat.{u} R ⥤ _) M) :
    StructuredArrow X (submoduleToComma R M) := by
  have : Module.Finite R ((inclusion R).obj X.left) := X.left.property
  let I : FGSubmodules R M := ⟨X.hom.hom.range, Submodule.fg_range X.hom.hom⟩
  exact StructuredArrow.mk (Y := I)
    (CostructuredArrow.homMk (ObjectProperty.homMk (ModuleCat.ofHom X.hom.hom.rangeRestrict))
      (by ext; rfl))

private def rangeInclusionIsInitial (M : ModuleCat.{u} R)
    (X : CostructuredArrow (inclusion R : FGModuleCat.{u} R ⥤ _) M) :
    IsInitial (rangeInclusion R M X) := by
  refine IsInitial.ofUniqueHom (fun Y ↦ ?_) (fun Y f ↦ ?_)
  · have h : X.hom.hom.range ≤ Y.right.val := by
      rintro _ ⟨x, rfl⟩
      let y : Y.right.val := ((inclusion R).map Y.hom.left).hom x
      have h : (y : M) = X.hom.hom x := ConcreteCategory.congr_hom (CostructuredArrow.w Y.hom) x
      exact h ▸ y.property
    refine StructuredArrow.homMk (homOfLE h) ?_
    apply CostructuredArrow.hom_ext
    apply (inclusion R).map_injective
    ext x
    change (⟨X.hom.hom x, _⟩ : Y.right.val) = ((inclusion R).map Y.hom.left).hom x
    exact Subtype.ext (ConcreteCategory.congr_hom (CostructuredArrow.w Y.hom) x).symm
  · apply StructuredArrow.hom_ext
    exact Subsingleton.elim _ _

private theorem submoduleToComma_final (M : ModuleCat.{u} R) : (submoduleToComma R M).Final where
  out X := by
    let : HasInitial (StructuredArrow X (submoduleToComma R M)) :=
      haveI (Y : StructuredArrow X (submoduleToComma R M)) : Nonempty (rangeInclusion R M X ⟶ Y) :=
        ⟨(rangeInclusionIsInitial R M X).to Y⟩
      haveI (Y : StructuredArrow X (submoduleToComma R M)) : Subsingleton (rangeInclusion R M X ⟶ Y) :=
        ⟨fun f g ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim f.right g.right)⟩
      hasInitial_of_unique (rangeInclusion R M X)
    exact isConnected_of_hasInitial _

private theorem inclusion_dense : (inclusion R : FGModuleCat.{u} R ⥤ ModuleCat.{u} R).IsDense where
  isDenseAt M := by
    have := submoduleToComma_final R M
    exact ⟨(Functor.Final.isColimitWhiskerEquiv (submoduleToComma R M) _).1
      (submoduleCoconeIsColimit R M)⟩

private abbrev rankOne : ModuleCat.{u} R :=
  ModuleCat.of R (ULift.{u} R)

private def rankOneHomEquiv (M : ModuleCat.{u} R) : (rankOne R ⟶ M) ≃ M where
  toFun f := f.hom ⟨1⟩
  invFun x := ModuleCat.ofHom ((LinearMap.toSpanSingleton R M x).comp
    (ULift.moduleEquiv (R := R)).toLinearMap)
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨r⟩
    change r • f.hom ⟨1⟩ = f.hom ⟨r⟩
    rw [← map_smul]
    congr
    exact congrArg ULift.up (mul_one r)
  right_inv x := by
    change (1 : R) • x = x
    exact one_smul R x

private def rankOneCoyonedaIso :
    coyoneda.obj (op (rankOne.{u} R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun M ↦ (rankOneHomEquiv R M).toIso)
    (fun f ↦ by ext g; rfl)

private theorem rankOne_isFinitelyPresentable :
    IsFinitelyPresentable.{u} (rankOne.{u} R) := by
  apply isFinitelyPresentable_iff_preservesFilteredColimits.2
  have : PreservesFilteredColimits (forget (ModuleCat.{u} R)) :=
    forget_preservesFilteredColimits R
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso (rankOneCoyonedaIso R).symm⟩

private abbrev finiteFree (n : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (ULift.{u} (Fin n → R))

private def finiteFreeBasis (n : ℕ) : Module.Basis (Fin n) R (finiteFree R n) :=
  (Pi.basisFun R (Fin n)).map (ULift.moduleEquiv (R := R)).symm

private def finiteFreeCofan (n : ℕ) :
    Cofan (fun _ : Fin n ↦ rankOne.{u} R) :=
  Cofan.mk (finiteFree R n) (fun i ↦ (rankOneHomEquiv R (finiteFree R n)).symm (finiteFreeBasis R n i))

private def finiteFreeCofanIsColimit (n : ℕ) : IsColimit (finiteFreeCofan.{u} R n) := by
  let b := finiteFreeBasis.{u} R n
  refine Cofan.IsColimit.mk _ (fun s ↦ ModuleCat.ofHom
    (b.constr ℕ (fun i ↦ (s.inj i).hom ⟨1⟩))) ?_ ?_
  · intro s i
    apply (rankOneHomEquiv R s.pt).injective
    change b.constr ℕ (fun j ↦ (s.inj j).hom ⟨1⟩)
      ((rankOneHomEquiv R (finiteFree R n)).toFun ((finiteFreeCofan R n).inj i)) = _
    exact (congrArg (b.constr ℕ (fun j ↦ (s.inj j).hom ⟨1⟩))
      ((rankOneHomEquiv R (finiteFree R n)).apply_symm_apply (b i))).trans (b.constr_basis ℕ _ _)
  · intro s f hf
    apply ModuleCat.hom_ext
    apply b.ext
    intro i
    have h := congrArg (rankOneHomEquiv R s.pt) (hf i)
    have hi : ((finiteFreeCofan R n).inj i).hom ⟨1⟩ = b i :=
      (rankOneHomEquiv R (finiteFree R n)).apply_symm_apply (b i)
    change f.hom (((finiteFreeCofan R n).inj i).hom ⟨1⟩) = (s.inj i).hom ⟨1⟩ at h
    rw [hi] at h
    change f.hom (b i) = b.constr ℕ (fun j ↦ (s.inj j).hom ⟨1⟩) (b i)
    exact h.trans (b.constr_basis ℕ (fun j ↦ (s.inj j).hom ⟨1⟩) i).symm

private theorem finiteFree_isFinitelyPresentable (n : ℕ) :
    IsFinitelyPresentable.{u} (finiteFree.{u} R n) := by
  let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have (i : Discrete (Fin n)) : IsCardinalPresentable.{u}
      ((Discrete.functor (fun _ : Fin n ↦ rankOne.{u} R)).obj i) Cardinal.aleph0.{u} :=
    rankOne_isFinitelyPresentable R
  exact isCardinalPresentable_of_isColimit (finiteFreeCofan R n) (finiteFreeCofanIsColimit R n)
    Cardinal.aleph0.{u} ((hasCardinalLT_aleph0_iff _).2 inferInstance)

private theorem isFinitelyPresentable_of_finitePresentation (M : ModuleCat.{u} R)
    [Module.FinitePresentation R M] : IsFinitelyPresentable.{u} M := by
  obtain ⟨n, m, f, g, hsurj, hex⟩ := Module.FinitePresentation.exists_fin' R M
  let e (k : ℕ) : finiteFree.{u} R k ≃ₗ[R] (Fin k → R) := ULift.moduleEquiv
  let F : finiteFree R n ⟶ M := ModuleCat.ofHom (f.comp (e n).toLinearMap)
  let G : finiteFree R m ⟶ finiteFree R n :=
    ModuleCat.ofHom ((e n).symm.toLinearMap.comp (g.comp (e m).toLinearMap))
  have hF : Function.Surjective F.hom := hsurj.comp (e n).surjective
  have hGF : Function.Exact G.hom F.hom := by
    intro z
    change f (e n z) = 0 ↔ ∃ y : finiteFree R m, (e n).symm (g (e m y)) = z
    rw [hex]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(e m).symm y, by simp [hy]⟩
    · rintro ⟨y, hy⟩
      exact ⟨e m y, by rw [← hy, (e n).apply_symm_apply]⟩
  let s := CokernelCofork.ofπ (f := G) F (by ext; exact hGF.apply_apply_eq_zero _)
  have hs : IsColimit s := ModuleCat.isColimitCokernelCofork G F hGF hF
  let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have (i : WalkingParallelPair) : IsCardinalPresentable.{u}
      ((parallelPair G (0 : finiteFree R m ⟶ finiteFree R n)).obj i) Cardinal.aleph0.{u} := by
    cases i
    · exact finiteFree_isFinitelyPresentable R m
    · exact finiteFree_isFinitelyPresentable R n
  exact isCardinalPresentable_of_isColimit s hs Cardinal.aleph0.{u}
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

/-- The restricted Yoneda functor takes a finitely generated module to its
actual representable presheaf. -/
def yonedaIsoRestricted :
    (yoneda : FGModuleCat.{u} R ⥤ _) ≅ inclusion R ⋙ restrictedYoneda (inclusion R) :=
  NatIso.ofComponents (fun A ↦ NatIso.ofComponents
    (fun B ↦ ((Functor.FullyFaithful.ofFullyFaithful (inclusion R)).homEquiv
      (X := B.unop) (Y := A)).toIso) (fun f ↦ by ext g; rfl))
    (fun f ↦ by ext B g; rfl)

variable [IsNoetherianRing R]

private theorem restrictedYoneda_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{u, u}
      (restrictedYoneda (inclusion R : FGModuleCat.{u} R ⥤ ModuleCat.{u} R)) where
  preserves_filtered_colimits J _ _ :=
    preservesColimitsOfShape_of_evaluation _ J (fun X ↦ by
      let M := (inclusion R).obj X.unop
      have : Module.Finite R M := X.unop.property
      have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
      have hM := (isFinitelyPresentable_iff_preservesFilteredColimits (X := M)).1
        (isFinitelyPresentable_of_finitePresentation R M)
      exact hM.preserves_filtered_colimits J)

private def restrictedYonedaMapIsColimit {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ ModuleCat.{u} R} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((restrictedYoneda (inclusion R)).mapCocone c) := by
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (restrictedYoneda (inclusion R : FGModuleCat.{u} R ⥤ ModuleCat.{u} R)) :=
    restrictedYoneda_preservesFilteredColimits R
  exact isColimitOfPreserves _ hc

private theorem restrictedYoneda_isIndObject (M : ModuleCat.{u} R) :
    IsIndObject ((restrictedYoneda (inclusion R)).obj M) := by
  let F := submoduleDiagram R M
  let e : F ⋙ yoneda ≅ (F ⋙ inclusion R) ⋙ restrictedYoneda (inclusion R) :=
    Functor.isoWhiskerLeft F (yonedaIsoRestricted R) ≪≫ (Functor.associator _ _ _).symm
  let c := (restrictedYoneda (inclusion R)).mapCocone (submoduleCocone R M)
  have hc : IsColimit c := restrictedYonedaMapIsColimit.{u} R (submoduleCoconeIsColimit R M)
  let P := (Cocone.precompose e.hom).obj c
  have hP : IsColimit P := (IsColimit.precomposeHomEquiv e c).2 hc
  exact IsIndObject.mk (IndObjectPresentation.ofCocone P hP)

private abbrev indPresheafProperty : ObjectProperty ((FGModuleCat.{u} R)ᵒᵖ ⥤ Type u) :=
  IsIndObject

private def restrictedYonedaInd : ModuleCat.{u} R ⥤ (indPresheafProperty R).FullSubcategory :=
  (indPresheafProperty R).lift (restrictedYoneda (inclusion R)) (restrictedYoneda_isIndObject R)

private instance restrictedYonedaInd_full : (restrictedYonedaInd.{u} R).Full := by
  have := inclusion_dense.{u} R
  unfold restrictedYonedaInd
  infer_instance

private instance restrictedYonedaInd_faithful : (restrictedYonedaInd.{u} R).Faithful := by
  have := inclusion_dense.{u} R
  unfold restrictedYonedaInd
  infer_instance

private instance restrictedYonedaInd_essSurj : (restrictedYonedaInd.{u} R).EssSurj where
  mem_essImage X := by
    let P := X.property.presentation
    let F := P.F ⋙ inclusion R
    let c := (restrictedYoneda (inclusion R)).mapCocone (colimit.cocone F)
    have hc : IsColimit c := restrictedYonedaMapIsColimit.{u} R (colimit.isColimit F)
    let e : P.F ⋙ yoneda ≅ F ⋙ restrictedYoneda (inclusion R) :=
      Functor.isoWhiskerLeft P.F (yonedaIsoRestricted R) ≪≫ (Functor.associator _ _ _).symm
    have h := (IsColimit.precomposeHomEquiv e c).2 hc
    exact ⟨colimit F, ⟨ObjectProperty.isoMk (indPresheafProperty R)
      (h.coconePointUniqueUpToIso P.coconeIsColimit)⟩⟩

private instance restrictedYonedaInd_isEquivalence : (restrictedYonedaInd.{u} R).IsEquivalence where

/-- A module over a Noetherian ring represents an ordinary Ind-object of the
finitely generated modules via restricted Yoneda. -/
def moduleIndEquivalence : ModuleCat.{u} R ≌ Ind (FGModuleCat.{u} R) :=
  (restrictedYonedaInd R).asEquivalence.trans (Ind.equivalence _).symm

/-- The resulting Ind-object is the actual restricted Yoneda presheaf. -/
def moduleIndCompInclusion :
    (moduleIndEquivalence R).functor ⋙ Ind.inclusion (FGModuleCat.{u} R) ≅
      restrictedYoneda (inclusion R) := by
  let E := Ind.equivalence (FGModuleCat.{u} R)
  let ι := (indPresheafProperty R).ι
  let F := restrictedYonedaInd R
  have h : (F ⋙ E.inverse) ⋙ (E.functor ⋙ ι) ≅ F ⋙ ι :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso ι ≪≫ Functor.leftUnitor ι)
  exact h ≪≫ (indPresheafProperty R).liftCompιIso _
    (restrictedYoneda_isIndObject R)

/-- On finitely generated modules the comparison agrees with the actual
Yoneda inclusion into the ordinary Ind-completion. -/
def moduleIndOnGenerators :
    (Ind.yoneda : FGModuleCat.{u} R ⥤ Ind _) ≅ inclusion R ⋙ (moduleIndEquivalence R).functor :=
  ((Ind.inclusion.fullyFaithful (C := FGModuleCat.{u} R)).whiskeringRight _).preimageIso
    (Ind.yonedaCompInclusion ≪≫ yonedaIsoRestricted R ≪≫
      Functor.isoWhiskerLeft (inclusion R) (moduleIndCompInclusion R).symm ≪≫
      (Functor.associator _ _ _).symm)

/-- The ordinary category of abelian groups is the ordinary Ind-completion
of finitely generated abelian groups. The functor is restricted Yoneda as
identified by `moduleIndCompInclusion`. -/
abbrev abelianGroupIndEquivalence :
    ModuleCat.{u} ℤ ≌ Ind (FGModuleCat.{u} ℤ) :=
  moduleIndEquivalence ℤ

/-- The same ordinary Ind-completion, with abelian groups as the target. -/
def indFinitelyGeneratedToAbelianGroups :
    Ind (FGModuleCat.{u} ℤ) ≌ AddCommGrpCat.{u} :=
  (abelianGroupIndEquivalence.{u}).symm.trans
    (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence

/-- Viewed in the category of abelian groups, a representable corresponds to the
original finitely generated abelian group and its original maps. -/
def indToAbelianGroupsOnGenerators :
    (Ind.yoneda : FGModuleCat.{u} ℤ ⥤ Ind _) ⋙ (indFinitelyGeneratedToAbelianGroups.{u}).functor ≅
      inclusion ℤ ⋙ forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u} := by
  let E := abelianGroupIndEquivalence.{u}
  let G := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  change Ind.yoneda ⋙ (E.inverse ⋙ G) ≅ inclusion ℤ ⋙ G
  exact Functor.isoWhiskerRight (moduleIndOnGenerators ℤ) (E.inverse ⋙ G) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (inclusion ℤ) E.unitIso.symm ≪≫ Functor.rightUnitor _) G

end

end HigherToposTheory.AbelianGroupIndCompletion
