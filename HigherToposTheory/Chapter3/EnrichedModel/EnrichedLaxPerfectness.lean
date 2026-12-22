module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedSmallGeneration
import Mathlib.CategoryTheory.HomCongr

/-!
# Perfectness for a given lax monoidal model localization

This is the stability and perfectness criterion used by the right-lax
interpretation of [HTT A.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=875).
It applies to an actual localization with invertible comparison at the unit.
Its tests use the given enriched Hom maps. They only need cofibrancy of the
unit for the accessibility bound.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open CategoryTheory.Functor.LaxMonoidal
open HigherToposTheory

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  {H : Type*} [Category* H] [MonoidalCategory H]
  (L : V ⥤ H) [L.LaxMonoidal] [L.IsLocalization (weakEquivalences V)]

/-- The actual image of the unit is compared to the canonical ordinary model
localization. Naturality concerns postcomposition with each original map. -/
def LocalizedUnitComparison.ofLocalization [IsIso (ε L)] :
    LocalizedUnitComparison L := by
  let Q := (weakEquivalences V).Q
  let E := Localization.uniq Q L (weakEquivalences V)
  let α := Localization.compUniqFunctor Q L (weakEquivalences V)
  let i : 𝟙_ H ≅ E.functor.obj (Q.obj (𝟙_ V)) :=
    (asIso (ε L)).trans (α.app (𝟙_ V)).symm
  let e (X : V) : (𝟙_ H ⟶ L.obj X) ≃ smallLocalizedHom (𝟙_ V) X :=
    ((i.homCongr (α.app X).symm).trans E.fullyFaithfulFunctor.homEquiv.symm).trans
      (shrinkLocalizedHom (𝟙_ V) X)
  have he (X : V) (x : smallLocalizedHom (𝟙_ V) X) :
      (e X).symm x =
        i.hom ≫ E.functor.map ((shrinkLocalizedHom (𝟙_ V) X).symm x) ≫ (α.app X).hom := rfl
  have natural {X Y : V} (f : X ⟶ Y) (x : smallLocalizedHom (𝟙_ V) X) :
      (e Y).symm ((localizedPoints (𝟙_ V)).map f x) = (e X).symm x ≫ L.map f := by
    let x' := (shrinkLocalizedHom (𝟙_ V) X).symm x
    let y := shrinkLocalizedHom (𝟙_ V) Y (x' ≫ Q.map f)
    change (e Y).symm y = (e X).symm x ≫ L.map f
    rw [he Y y, he X x]
    have hy : (shrinkLocalizedHom (𝟙_ V) Y).symm y = x' ≫ Q.map f :=
      (shrinkLocalizedHom (𝟙_ V) Y).symm_apply_apply _
    rw [hy, E.functor.map_comp]
    simp only [Category.assoc]
    rw [show E.functor.map (Q.map f) ≫ (α.app Y).hom = (α.app X).hom ≫ L.map f
      from α.hom.naturality f]
  refine ⟨e, ?_⟩
  intro X Y f a
  apply (e Y).symm.injective
  rw [natural, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable [HasColimitsOfSize.{w,w} V]
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorRight X)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]

omit [L.IsLocalization (weakEquivalences V)] in
private theorem arrowColimit
    {J : Type w} [PartialOrder J] [IsFiltered J]
    {D : J ⥤ Arrow (EnrichedCat.{w,u,w} V)} {c : Cocone D}
    (hc : IsColimit c) (hD : ∀ j, enrichedWeakEquivalencesAlong L (D.obj j).hom) :
    enrichedWeakEquivalencesAlong L c.pt.hom := by
  let : HasColimitsOfShape J (EnrichedCat.{w,u,w} V) :=
    ⟨fun F ↦ ⟨_, FilteredEnrichedColimits.enrichedIsColimit F⟩⟩
  let η : D ⋙ Arrow.leftFunc ⟶ D ⋙ Arrow.rightFunc :=
    { app j := (D.obj j).hom
      naturality _ _ f := Arrow.w (D.map f) }
  exact enrichedWeakEquivalencesAlong_colimitComparison η L hD
    (isColimitOfPreserves Arrow.leftFunc hc) (isColimitOfPreserves Arrow.rightFunc hc)
    c.pt.hom (fun j ↦ Arrow.w (c.ι.app j))

/-- The original enriched weak equivalences are perfect if the enriching model
is combinatorial, with its small generating families exhibited by their
actual right lifting classes. Filtered-colimit stability of the same class
is `enrichedWeakEquivalencesAlong_stableUnderFilteredColimits`. -/
theorem enrichedWeakEquivalencesAlong_perfect [IsIso (ε L)]
    [IsLocallyPresentable.{w} V] [IsCofibrant (𝟙_ V)]
    (I J : MorphismProperty V) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations V) (hJ : J.rlp = fibrations V) :
    IsPerfectMorphismClass.{w} (enrichedWeakEquivalencesAlong L) := by
  let S := LocalizedUnitComparison.ofLocalization L
  obtain ⟨κ, _, hκ⟩ := enrichedWeakEquivalencesAlong_accessible S I J hI hJ
  have hTwo : (enrichedWeakEquivalencesAlong L).HasTwoOutOfThreeProperty :=
    { toIsStableUnderComposition := inferInstance
      of_postcomp f g := enrichedWeakEquivalenceAlong_cancel_g L f g
      of_precomp f g := enrichedWeakEquivalenceAlong_cancel_f L f g }
  refine ⟨enrichedWeakEquivalencesAlong_containsIsomorphisms L, hTwo,
    fun hc h ↦ arrowColimit L hc h, ?_⟩
  obtain ⟨P, hP, hW, hGen⟩ := ((isKappaAccessibleSubcategory_iff_posets _ _).1 hκ).2
  refine ⟨P, hP, hW, fun A hA ↦ ?_⟩
  obtain ⟨K, hK, hFiltered, hA⟩ := hGen A hA
  exact ⟨K, hK, isFiltered_of_isCardinalFiltered K κ, hA⟩

end

end HigherToposTheory.EnrichedModel
