module

public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.CorepresentedGenerators
public import HigherToposTheory.Chapter5.IndFinitePosetDiagrams
public import HigherToposTheory.Chapter5.IndFreeCocompletion
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndKanExtension
import all HigherToposTheory.Chapter5.PrintedYoneda

/-!
# Functors out of `Ind_κ(C)`: extension, full faithfulness, equivalences

[HTT Propositions 5.3.5.10 and
5.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=424), April 2017, printed
pp. 406–408.

Let `C` be a small `∞`-category, `κ` a regular cardinal and `D` an `∞`-category with small
`κ`-filtered colimits. Let `j : C ⟶ Ind_κ(C)` be the Yoneda embedding.

* `categoricalEquivalences_kappaContinuousFunctors_restriction` (Proposition 5.3.5.10): composition
  with `j` is an equivalence from the `κ`-continuous functors `Ind_κ(C) ⟶ D` to `Fun(C, D)`.
* `isFullyFaithful_of_indYonedaEmbedding_comp` (Proposition 5.3.5.11 (1)): let `F : Ind_κ(C) ⟶ D` be
  `κ`-continuous. If `j ≫ F` is fully faithful with `κ`-compact values, then `F` is fully faithful.
* `categoricalEquivalences_iff_indYonedaEmbedding_comp` (Proposition 5.3.5.11 (2)): `F` is an
  equivalence if and only if `j ≫ F` is fully faithful, factors through the full subcategory `D^κ`
  of `κ`-compact objects, and generates `D` under small `κ`-filtered colimits.

## Comparison with the source

* The source asks in (1) that the essential image of `j ≫ F` consists of `κ`-compact objects. This
  is the same as compactness of the values, see `forall_essImage_isKappaCompactObject_iff`. The
  factorization through `D^κ` in (2) is expressed by the existence of a map to the full subcategory
  `kappaCompactObjects D κ`, see `exists_comp_kappaCompactObjects_ι_iff`.
* "Generates" means that every full subcategory of `D` which contains the objects `F (j c)` and is
  stable under small `κ`-filtered colimits is all of `D` (`IsGeneratedUnderColimits`). As in HTT
  Remark 5.3.1.13, the shapes are the small simplicial sets which are categorically equivalent to a
  `κ`-filtered `∞`-category.
* `C` lies in `SSet.{u}`, and `Ind_κ(C)` and `D` lie in `SSet.{u + 1}`. So `D` need not be small or
  locally small. The regular cardinal lies in any universe.

## The argument

The objects of `Ind_κ(C)` are small `κ`-filtered colimits of values of `j`, and these values are
`κ`-compact (Proposition 5.3.5.5). So both parts of Proposition 5.3.5.11 are cases of the
recognition principle in `HigherToposTheory.Chapter5.CorepresentedGenerators`, which follows the
printed proof for arbitrary classes of shapes.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Functors with compact values -/

section CompactValues

variable {X D : SSet.{v}} {κ : Cardinal.{w}}

/-- A map factors through the full subcategory of `κ`-compact objects if and only if its values are
`κ`-compact. -/
theorem exists_comp_kappaCompactObjects_ι_iff (f : X ⟶ D) :
    (∃ g : X ⟶ (kappaCompactObjects.{v, w, u} D κ : SSet.{v}),
      g ≫ (kappaCompactObjects.{v, w, u} D κ).ι = f) ↔
        ∀ x : X _⦋0⦌, IsKappaCompactObject.{v, w, u} κ (f.app (op ⦋0⦌) x) := by
  constructor
  · rintro ⟨g, rfl⟩ x
    exact (mem_kappaCompactObjects_obj_zero _).1 (g.app (op ⦋0⦌) x).property
  · intro h
    exact ⟨Subcomplex.lift f (range_le_fullSubcategory_of_vertices _ _ fun x ↦ h x),
      Subcomplex.lift_ι _ _⟩

/-- The essential image of a functor consists of `κ`-compact objects if and only if its values are
`κ`-compact. -/
theorem forall_essImage_isKappaCompactObject_iff [D.Quasicategory] (f : X ⟶ D) :
    (∀ y : D _⦋0⦌, (mapHomotopyCategory f).essImage (HomotopyCategory.mk y) →
      IsKappaCompactObject.{v, w, u} κ y) ↔
        ∀ x : X _⦋0⦌, IsKappaCompactObject.{v, w, u} κ (f.app (op ⦋0⦌) x) := by
  refine ⟨fun h x ↦ h _ ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩, fun h y ⟨x, ⟨e⟩⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  exact (h x).of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

end CompactValues

/-! ### The universal property -/

/-- The `∞`-category of `κ`-continuous functors from `X` to `D`, a full subcategory of
`Fun(X, D)`. -/
def kappaContinuousFunctors (X D : SSet.{v}) (κ : Cardinal.{w}) : ((ihom X).obj D).Subcomplex :=
  fullSubcategory _ fun x ↦ IsSmallKappaContinuous.{v, w, u}
    ((functionSpaceVertexEquiv X D).symm (HomotopyCategory.objEquiv x)) κ

/-- The objects of `kappaContinuousFunctors` are the `κ`-continuous functors. -/
@[simp]
theorem functionSpaceVertexEquiv_mem_kappaContinuousFunctors {X D : SSet.{v}} {κ : Cardinal.{w}}
    (f : X ⟶ D) : functionSpaceVertexEquiv X D f ∈
      (kappaContinuousFunctors.{u} X D κ).obj (op ⦋0⦌) ↔ IsSmallKappaContinuous.{v, w, u} f κ := by
  rw [kappaContinuousFunctors, mem_fullSubcategory_obj_zero]
  exact iff_of_eq (congrArg (IsSmallKappaContinuous.{v, w, u} · κ) (Equiv.symm_apply_apply _ f))

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{w}} (hκ : κ.IsRegular) {D : SSet.{u + 1}}

/-- **HTT Proposition 5.3.5.10.** Let `C` be a small `∞`-category and let `D` have small
`κ`-filtered colimits. Composition with the Yoneda embedding `C ⟶ Ind_κ(C)` is an equivalence from
the `∞`-category of `κ`-continuous functors `Ind_κ(C) ⟶ D` to `Fun(C, D)`. -/
theorem categoricalEquivalences_kappaContinuousFunctors_restriction
    (hD : HasSmallKappaFilteredColimits.{u + 1, w, u} D κ) :
    categoricalEquivalences
      ((kappaContinuousFunctors.{u} (indObjects C κ : SSet.{u + 1}) D κ).ι ≫
        (pre (indYonedaEmbedding C κ hκ)).app D) := by
  have := hD.quasicategory
  have h : kappaContinuousFunctors.{u} (indObjects C κ : SSet.{u + 1}) D κ =
      functorsPreservingColimits (smallFilteredShapes.{u, u + 1, w} κ) _ D := by
    unfold kappaContinuousFunctors functorsPreservingColimits
    exact congrArg (fullSubcategory _) (funext fun x ↦ propext
      (preservesColimitsIndexedBy_smallFilteredShapes_iff
        (hasSmallKappaFilteredColimits_indObjects C hκ) _).symm)
  rw [h]
  exact categoricalEquivalences_kappaContinuous_restriction C hκ hD

/-! ### Recognition of `Ind_κ(C)` -/

/-- The shapes in the definition of a `κ`-compact object. -/
private def filteredCategories (κ : Cardinal.{w}) : ObjectProperty SSet.{u + 1} :=
  fun K ↦ FunctorToTypes.Small.{u} K ∧ IsKappaFiltered K κ

private theorem filteredCategories_le : filteredCategories.{u} κ ≤ smallFilteredShapes.{u} κ :=
  fun K hK ↦ ⟨hK.1, K, 𝟙 K,
    .of_categoricalEquivalences _ (categoricalEquivalences.of_isIso _), hK.2⟩

private theorem corepresentedPreservesColimits {x : D _⦋0⦌}
    (h : IsKappaCompactObject.{u + 1, w, u} κ x) :
    CorepresentedPreservesColimits (filteredCategories.{u} κ) x := fun K hK c hc ↦ by
  have := hK.1
  exact h.2 hK.2 c hc

private theorem isGenerated_indYonedaEmbedding :
    IsGeneratedUnderColimits (filteredCategories.{u} κ) (indYonedaEmbedding C κ hκ) := by
  intro T hT hcl x
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨K, hK, d, q, hKκ, hd, rfl, hq⟩ := isSmallFilteredColimitOf_indYonedaEmbedding hκ x
  refine hcl K ⟨hK, hKκ⟩ q hq fun k ↦ ?_
  rw [hd]
  exact hT (d.app _ k)

/-- The Yoneda embedding `C ⟶ Ind_κ(C)` has `κ`-compact values. This is HTT Proposition 5.3.5.5 for
the map `indYonedaEmbedding`. -/
theorem isKappaCompactObject_indYonedaEmbedding_app
    (x : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌) :
    IsKappaCompactObject.{u + 1, w, u} κ ((indYonedaEmbedding C κ hκ).app (op ⦋0⦌) x) := by
  have h : (indYonedaEmbedding C κ hκ).app (op ⦋0⦌) x = printedIndYonedaVertex hκ x.down :=
    Subtype.ext (printedIndYonedaVertex_ι hκ x.down).symm
  exact h ▸ isKappaCompactObject_printedIndYonedaVertex hκ x.down

variable {F : (indObjects C κ : SSet.{u + 1}) ⟶ D}

/-- **HTT Proposition 5.3.5.11 (1).** Let `C` be a small `∞`-category and let `F : Ind_κ(C) ⟶ D` be
`κ`-continuous. If the composite `f` of `F` with the Yoneda embedding is fully faithful and has
`κ`-compact values, then `F` is fully faithful. The hypothesis that `D` has small `κ`-filtered
colimits is part of the compactness of the values. -/
theorem isFullyFaithful_of_indYonedaEmbedding_comp (hF : IsSmallKappaContinuous.{u + 1, w, u} F κ)
    (hf : SimplicialMap.IsFullyFaithful (indYonedaEmbedding C κ hκ ≫ F))
    (hc : ∀ x, IsKappaCompactObject.{u + 1, w, u} κ
      ((indYonedaEmbedding C κ hκ ≫ F).app (op ⦋0⦌) x)) :
    SimplicialMap.IsFullyFaithful F := by
  have := hF.codomain
  have := hF.domain.quasicategory
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  refine isFullyFaithful_of_isGeneratedUnderColimits (isGenerated_indYonedaEmbedding hκ)
    (fun K hK q hq ↦ ?_) (indYonedaEmbedding_isFullyFaithful C κ hκ) hf
    (fun s ↦ corepresentedPreservesColimits (isKappaCompactObject_indYonedaEmbedding_app hκ s))
    fun s ↦ corepresentedPreservesColimits (hc s)
  have := hK.1
  exact hF.preserves_colimit hK.2 q hq

/-- **HTT Proposition 5.3.5.11 (2).** Let `C` be a small `∞`-category, let `D` have small
`κ`-filtered colimits, and let `F : Ind_κ(C) ⟶ D` be `κ`-continuous with composite `f` with the
Yoneda embedding. Then `F` is an equivalence if and only if

* (i) `f` is fully faithful,
* (ii) `f` factors through the full subcategory `D^κ` of `κ`-compact objects,
* (iii) the objects `f c` generate `D` under small `κ`-filtered colimits. -/
theorem categoricalEquivalences_iff_indYonedaEmbedding_comp
    (hD : HasSmallKappaFilteredColimits.{u + 1, w, u} D κ)
    (hF : IsSmallKappaContinuous.{u + 1, w, u} F κ) :
    categoricalEquivalences F ↔
      SimplicialMap.IsFullyFaithful (indYonedaEmbedding C κ hκ ≫ F) ∧
        (∃ g : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶
            (kappaCompactObjects.{u + 1, w, u} D κ : SSet.{u + 1}),
          g ≫ (kappaCompactObjects.{u + 1, w, u} D κ).ι = indYonedaEmbedding C κ hκ ≫ F) ∧
          IsGeneratedUnderColimits (smallFilteredShapes.{u, u + 1, w} κ)
            (indYonedaEmbedding C κ hκ ≫ F) := by
  have := hD.quasicategory
  have := hF.domain.quasicategory
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  rw [exists_comp_kappaCompactObjects_ι_iff]
  refine ⟨fun he ↦ ⟨?_, fun s ↦ ⟨hD, fun {K} _ hK c hc ↦ ?_⟩, ?_⟩, fun ⟨hf, hc, hg⟩ ↦ ?_⟩
  · exact (indYonedaEmbedding_isFullyFaithful C κ hκ).comp
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        F).2 ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).1 he).2)
  · exact (corepresentedPreservesColimits
      (isKappaCompactObject_indYonedaEmbedding_app hκ s)).map_categoricalEquivalence he
        (K := K) ⟨‹_›, hK⟩ c hc
  · have h := (isGenerated_indYonedaEmbedding (C := C) hκ).comp_categoricalEquivalence
      ⟨fun _ ↦ inferInstance, isKappaFiltered_point hκ⟩ he
    exact fun T hT hcl ↦ h T hT fun K hK ↦ hcl K (filteredCategories_le K hK)
  · exact categoricalEquivalences_of_isGeneratedUnderColimits
      (isFullyFaithful_of_indYonedaEmbedding_comp hκ hF hf hc)
      (admitsColimitsIndexedBy_indObjects C hκ)
      ((preservesColimitsIndexedBy_smallFilteredShapes_iff hF.domain F).2 hF) hg

end

end HigherToposTheory
