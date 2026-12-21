module

public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization

import HigherToposTheory.Chapter1.FunctorSimplicialSets
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Local smallness of functor quasicategories

[HTT Example 5.4.1.8, April 2017, printed p. 423](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441).
The proof and the presheaf application give the corrected conclusion of local
smallness, as recorded in [Hub #3398](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3398)
and [Lysenko, §2.5.29](https://lysenko.perso.math.cnrs.fr/notes/comments_Gaitsgory_Lurie_Tamagawa.pdf#page=57).
We restrict along an actual categorical equivalence from a small domain.
The vertices of a small family of uncurried arrows then determine a full
subcategory of the target through which all those arrows factor.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem small_stdSimplex (n : SimplexCategory) :
    FunctorToTypes.Small.{v} (SSet.stdSimplex.{u}.obj n) := by
  intro d
  let : Finite ((SSet.stdSimplex.{u}.obj n).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

private theorem small_functorSimplicialSet {D C : SSet.{u}}
    (hD : FunctorToTypes.Small.{v} D) (hC : FunctorToTypes.Small.{v} C) :
    FunctorToTypes.Small.{v} ((ihom D).obj C) := by
  intro d
  let T := SSet.stdSimplex.{u}.obj d.unop
  let hT : FunctorToTypes.Small.{v} T := small_stdSimplex d.unop
  let (e : SimplexCategoryᵒᵖ) : Small.{v} ((D ⊗ T).obj e) :=
    haveI := hD e
    haveI := hT e
    inferInstanceAs (Small.{v} (D.obj e × T.obj e))
  let (e : SimplexCategoryᵒᵖ) : Small.{v} (C.obj e) := hC e
  let φ : ((ihom D).obj C).obj d → ((e : SimplexCategoryᵒᵖ) → (D ⊗ T).obj e → C.obj e) :=
    fun s e ↦ (functorSimplicialSetSimplexEquiv D C d.unop s).app e
  apply small_of_injective (f := φ)
  intro s t h
  apply (functorSimplicialSetSimplexEquiv D C d.unop).injective
  apply SSet.hom_ext
  intro e
  apply ConcreteCategory.hom_ext
  exact congrFun (congrFun h e)

private theorem locallySmall_of_degreewiseSmall {C : SSet.{u}} [C.Quasicategory]
    (hC : FunctorToTypes.Small.{v} C) :
    ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y) := by
  apply (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).2
  intro S _
  let F := fullSubcategory C (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ S)
  exact ⟨F.toSSet, fun d ↦ by
    let := hC d
    exact small_of_injective Subtype.val_injective, inferInstance, 𝟙 _,
    categoricalEquivalences.of_isIso _⟩

private theorem essentiallySmallSpace_of_geometricEquivalence {A B : SSet.{u}}
    {f : A ⟶ B} (hf : simplicialGeometricWeakEquivalences f) (hA : IsEssentiallySmallSpace.{v} A) :
    IsEssentiallySmallSpace.{v} B := by
  obtain ⟨K, hs, hk, g, hg⟩ := hA
  exact ⟨K, hs, hk, g ≫ f, simplicialGeometricWeakEquivalences.comp_mem _ _ hg hf⟩

private theorem locallySmall_of_categoricalEquivalence {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : categoricalEquivalences f)
    (hA : ∀ x y : A _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y)) :
    ∀ x y : B _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y) := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩
  intro x y
  let x' := g.app (op ⦋0⦌) x
  let y' := g.app (op ⦋0⦌) y
  have hMap := (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).1 hg
  obtain ⟨r, hr, hr'⟩ := hMap.2 x y
  let s := (rightMappingSpaceIso x' y').hom ≫ r ≫ (rightMappingSpaceIso x y).inv
  exact essentiallySmallSpace_of_geometricEquivalence
    (f := s) (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨_, hr', hr⟩)
        (simplicialGeometricWeakEquivalences.of_isIso _))) (hA x' y')

private theorem smallFunctor_essentiallySmall {D C : SSet.{u}} [C.Quasicategory]
    (hD : FunctorToTypes.Small.{v} D) (hC : IsEssentiallySmallQuasicategory.{v} C) :
    IsEssentiallySmallQuasicategory.{v} ((ihom D).obj C) := by
  obtain ⟨A, hA, hq, e, he⟩ := hC
  let : A.Quasicategory := hq
  exact ⟨_, small_functorSimplicialSet hD hA, inferInstance, _, SSet.categoricalEquivalences.ihom_map he D⟩

private theorem locallySmall_of_essentiallySmall {C : SSet.{u}} [C.Quasicategory]
    (hC : IsEssentiallySmallQuasicategory.{v} C) :
    ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y) := by
  obtain ⟨A, hA, hq, e, he⟩ := hC
  let : A.Quasicategory := hq
  exact locallySmall_of_categoricalEquivalence he (locallySmall_of_degreewiseSmall hA)

/-- Postcomposition with a full subcategory inclusion has full vertex image
and identifies its domain with that actual full subcategory. -/
theorem isIso_toFullVertexImage_ihom_fullSubcategory (D : SSet.{u}) {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) :
    IsIso (toFullVertexImage ((ihom D).map (fullSubcategory C P).ι)) := by
  let A := fullSubcategory C P
  let j := (ihom D).map A.ι
  have hRange : Subcomplex.range j = fullVertexImage j := by
    apply le_antisymm (range_le_fullSubcategory_of_vertices _ j fun z ↦ ⟨z, rfl⟩)
    intro d z hz
    let f := SSet.yonedaEquiv.symm z
    have h : Subcomplex.range (uncurry f) ≤ A := by
      apply range_le_fullSubcategory_of_vertices P
      intro p
      let t := SSet.stdSimplex.objEquiv p.2
      have hs := (mem_fullSubcategory_obj _ z).1 hz t
      obtain ⟨z', hz'⟩ := hs
      change j.app (op ⦋0⦌) z' = ((ihom D).obj C).map t.op z at hz'
      have he : (SSet.stdSimplex.map t) ≫ f = SSet.yonedaEquiv.symm z' ≫ j := by
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp]
        simpa only [Equiv.apply_symm_apply, f] using hz'.symm
      have he' := congrArg MonoidalClosed.uncurry he
      rw [uncurry_natural_left, uncurry_natural_right] at he'
      let q : (D ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ :=
        (p.1, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      have he'' := congrArg (fun k : D ⊗ (Δ[0] : SSet.{u}) ⟶ C ↦ k.app (op ⦋0⦌) q) he'
      have hp : (D ◁ SSet.stdSimplex.map t).app (op ⦋0⦌) q = p := by
        change (p.1, (SSet.stdSimplex.map t).app (op ⦋0⦌) q.2) = (p.1, p.2)
        refine Prod.ext rfl ?_
        apply SSet.stdSimplex.objEquiv.injective
        change 𝟙 ⦋0⦌ ≫ t = t
        exact Category.id_comp _
      change (uncurry f).app (op ⦋0⦌) ((D ◁ SSet.stdSimplex.map t).app (op ⦋0⦌) q) =
        ((uncurry (SSet.yonedaEquiv.symm z')).app (op ⦋0⦌) q).val at he''
      rw [hp] at he''
      rw [he'']
      exact (mem_fullSubcategory_obj_zero P _).1
        ((uncurry (SSet.yonedaEquiv.symm z')).app (op ⦋0⦌) q).property
    let g := curry (Subcomplex.lift (uncurry f) h)
    refine ⟨SSet.yonedaEquiv g, ?_⟩
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (g ≫ j) = z
    rw [← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]
    exact Equiv.apply_symm_apply _ _
  let e := asIso (Subcomplex.toRange j) ≪≫ Subcomplex.eqToIso hRange
  have he : e.hom = toFullVertexImage j := by
    apply (cancel_mono (fullVertexImage j).ι).1
    dsimp [e]
    rw [Category.assoc]
    rw [Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι,
      toFullVertexImage_ι]
  exact he ▸ inferInstance

/-- The image subcategory for a family of actual simplicial maps into a functor
category. Its objects are precisely the vertices hit by the uncurried maps. -/
abbrev functorFamilyVertexImage {I : Type w} {T D C : SSet.{u}}
    (a : I → (T ⟶ (ihom D).obj C)) : C.Subcomplex :=
  fullSubcategory C (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈
    Set.range (fun p : I × (D ⊗ T) _⦋0⦌ ↦ (uncurry (a p.1)).app (op ⦋0⦌) p.2))

/-- Each original family member is recovered by postcomposition with the
actual inclusion of the full subcategory on its family's vertex images. -/
def functorFamilyFactor {I : Type w} {T D C : SSet.{u}}
    (a : I → (T ⟶ (ihom D).obj C)) (i : I) :
    T ⟶ (ihom D).obj (functorFamilyVertexImage a).toSSet :=
  curry (Subcomplex.lift (uncurry (a i))
    (range_le_fullSubcategory_of_vertices _ _ fun p ↦ ⟨(i, p), rfl⟩))

@[reassoc (attr := simp)]
theorem functorFamilyFactor_comp {I : Type w} {T D C : SSet.{u}}
    (a : I → (T ⟶ (ihom D).obj C)) (i : I) :
    functorFamilyFactor a i ≫ (ihom D).map (functorFamilyVertexImage a).ι = a i := by
  rw [functorFamilyFactor, ← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]

/-- If the family and both vertex sets are small, its full target subcategory
has a small representative and so does the functor category into it. -/
theorem essentiallySmall_functorFamilyVertexImage {I : Type w} [Small.{v} I]
    {T D C : SSet.{u}} [C.Quasicategory] (hD : FunctorToTypes.Small.{v} D)
    (hT : Small.{v} (T _⦋0⦌))
    (hC : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y))
    (a : I → (T ⟶ (ihom D).obj C)) :
    IsEssentiallySmallQuasicategory.{v} (functorFamilyVertexImage a).toSSet ∧
      IsEssentiallySmallQuasicategory.{v} ((ihom D).obj (functorFamilyVertexImage a).toSSet) := by
  let : Small.{v} (D _⦋0⦌) := hD (op ⦋0⦌)
  let : Small.{v} (T _⦋0⦌) := hT
  let : Small.{v} ((D ⊗ T) _⦋0⦌) := inferInstanceAs (Small.{v} (D _⦋0⦌ × T _⦋0⦌))
  have ha : IsEssentiallySmallQuasicategory.{v} (functorFamilyVertexImage a).toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hC _ (small_range _)
  exact ⟨ha, smallFunctor_essentiallySmall hD ha⟩

/-- For a small family of natural transformations, actual restriction to a
small model of the domain preserves the functor category up to categorical
equivalence. In that model the family lands in the full subcategory on the
images of its uncurried arrows. -/
theorem exists_smallFunctorRestriction_arrowFamily {I : Type w} [Small.{v} I]
    {D C : SSet.{u}} [D.Quasicategory] [C.Quasicategory]
    (hD : IsEssentiallySmallQuasicategory.{v} D)
    (hC : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y))
    (a : I → ((Δ[1] : SSet.{u}) ⟶ (ihom D).obj C)) :
    ∃ (D₀ : SSet.{u}) (_ : FunctorToTypes.Small.{v} D₀) (_ : D₀.Quasicategory)
        (e : D₀ ⟶ D), categoricalEquivalences e ∧ categoricalEquivalences ((pre e).app C) ∧
      let b := fun i ↦ a i ≫ (pre e).app C
      IsEssentiallySmallQuasicategory.{v} (functorFamilyVertexImage b).toSSet ∧
      IsEssentiallySmallQuasicategory.{v} ((ihom D₀).obj (functorFamilyVertexImage b).toSSet) ∧
      IsIso (toFullVertexImage ((ihom D₀).map (functorFamilyVertexImage b).ι)) ∧
      ∀ i, functorFamilyFactor b i ≫ (ihom D₀).map (functorFamilyVertexImage b).ι = b i := by
  obtain ⟨D₀, hs, hq, e, he⟩ := hD
  let b := fun i ↦ a i ≫ (pre e).app C
  obtain ⟨hA, hF⟩ := essentiallySmall_functorFamilyVertexImage hs
    (small_stdSimplex ⦋1⦌ (op ⦋0⦌)) hC b
  exact ⟨D₀, hs, hq, e, he, (categoricalEquivalences_iff_pre e).1 he C, hA, hF,
    isIso_toFullVertexImage_ihom_fullSubcategory _ _, functorFamilyFactor_comp b⟩

private theorem locallySmall_functor_of_degreewiseSmall {D C : SSet.{u}} [C.Quasicategory]
    (hD : FunctorToTypes.Small.{v} D)
    (hC : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y)) :
    ∀ x y : ((ihom D).obj C) _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y) := by
  intro x y
  let a : Bool → ((Δ[0] : SSet.{u}) ⟶ (ihom D).obj C) :=
    fun b ↦ SSet.yonedaEquiv.symm (if b then x else y)
  let A := functorFamilyVertexImage a
  let j := (ihom D).map A.ι
  obtain ⟨_, hF⟩ := essentiallySmall_functorFamilyVertexImage hD
    (small_stdSimplex ⦋0⦌ (op ⦋0⦌)) hC a
  let x' := SSet.yonedaEquiv (functorFamilyFactor a true)
  let y' := SSet.yonedaEquiv (functorFamilyFactor a false)
  have hx : j.app (op ⦋0⦌) x' = x := by
    change j.app (op ⦋0⦌) (SSet.yonedaEquiv _) = x
    rw [← SSet.yonedaEquiv_comp, functorFamilyFactor_comp]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm _) = _
    exact Equiv.apply_symm_apply _ _
  have hy : j.app (op ⦋0⦌) y' = y := by
    change j.app (op ⦋0⦌) (SSet.yonedaEquiv _) = y
    rw [← SSet.yonedaEquiv_comp, functorFamilyFactor_comp]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm _) = _
    exact Equiv.apply_symm_apply _ _
  let t := toFullVertexImage j
  let : IsIso t := isIso_toFullVertexImage_ihom_fullSubcategory D _
  let tx := t.app (op ⦋0⦌) x'
  let ty := t.app (op ⦋0⦌) y'
  have ht : IsEssentiallySmallSpace.{v} (rightMappingSpace tx ty) :=
    locallySmall_of_categoricalEquivalence (categoricalEquivalences.of_isIso t)
      (locallySmall_of_essentiallySmall hF) tx ty
  let i := (fullVertexImage j).ι
  have hi : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap i tx ty) :=
    isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have hRight : IsEssentiallySmallSpace.{v}
      (rightMappingSpace (i.app (op ⦋0⦌) tx) (i.app (op ⦋0⦌) ty)) :=
    essentiallySmallSpace_of_geometricEquivalence
      (f := (rightMappingSpaceIso tx ty).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap i tx ty ≫
        (rightMappingSpaceIso _ _).inv) (simplicialGeometricWeakEquivalences.of_isIso _) ht
  have htx : i.app (op ⦋0⦌) tx = x := by
    change (t ≫ i).app (op ⦋0⦌) x' = x
    rw [toFullVertexImage_ι]
    exact hx
  have hty : i.app (op ⦋0⦌) ty = y := by
    change (t ≫ i).app (op ⦋0⦌) y' = y
    rw [toFullVertexImage_ι]
    exact hy
  rwa [htx, hty] at hRight

/-- Corrected HTT Example 5.4.1.8. The internal hom from an essentially small
quasicategory to a locally small quasicategory is locally small. -/
theorem locallySmall_functorQuasicategory {D C : SSet.{u}} [D.Quasicategory] [C.Quasicategory]
    (hD : IsEssentiallySmallQuasicategory.{v} D)
    (hC : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y)) :
    ∀ x y : ((ihom D).obj C) _⦋0⦌, IsEssentiallySmallSpace.{v} (rightMappingSpace x y) := by
  obtain ⟨D₀, hs, _, e, he⟩ := hD
  let r := (pre e).app C
  have hr := (categoricalEquivalences_iff_pre e).1 he C
  obtain ⟨r', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse r).1 hr
  exact locallySmall_of_categoricalEquivalence
    ((categoricalEquivalences_iff_exists_inverse r').2 ⟨r, h₂, h₁⟩)
    (locallySmall_functor_of_degreewiseSmall hs hC)

/-- The actual coherent nerve of small Kan complexes has essentially small
right mapping spaces in the Kan-complex universe. -/
theorem locallySmall_spaces (x y : spaces.{u} _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  rw [← spaces.ofKan_vertexEquiv x, ← spaces.ofKan_vertexEquiv y]
  let X := spaces.vertexEquiv x
  let Y := spaces.vertexEquiv y
  let H := (ihom X.obj).obj Y.obj
  let L := (SSet.uliftFunctor.{u + 1, u}).obj H
  let : H.KanComplex := KanCat.kanComplex_sHom X Y
  let : L.KanComplex := inferInstanceAs ((SSet.uliftFunctor.{u + 1, u}).obj H).KanComplex
  exact ⟨L, fun _ ↦ Small.mk' Equiv.ulift, inferInstance, spacesInternalHomToRightMapping X Y,
    simplicialGeometricWeakEquivalences_of_homotopyInverse (spacesInternalHomToRightMapping_homotopyInverse X Y)⟩

/-- The presheaf conclusion of HTT Example 5.4.1.8 for the original
space-valued presheaf quasicategory. -/
theorem locallySmall_printedPresheaves (A : SSet.{u}) (x y : (printedPresheaves A) _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace x y) :=
  locallySmall_functor_of_degreewiseSmall
    (D := (SSet.uliftFunctor.{u + 1, u}).obj A.op)
    (fun _ ↦ Small.mk' Equiv.ulift) locallySmall_spaces x y

end
end HigherToposTheory
