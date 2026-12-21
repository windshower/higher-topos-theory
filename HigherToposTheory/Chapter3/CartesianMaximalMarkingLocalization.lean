module

public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter3.MaximalMarkingQuillenEquivalence
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# The identity Quillen adjunction for maximal markings

[HTT Proposition 3.1.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=184)
(April 2017, printed pp. 166–167). The identity functors on the same marked
slice give a Quillen adjunction from the Cartesian model to the maximal-marking
model. The sharp mapping tests into right fibrations become ordinary section
spaces because the natural marking of a right fibration contains every edge.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

variable {S : SSet.{u}}

private abbrev sections (Y X : MarkedSSetOver S) :=
  sectionSpace Y.hom.hom X.hom.hom

private def sharpMapOverSectionsHomEquiv (X Y : MarkedSSetOver S)
    (hY : ∀ e : (Δ[1] : SSet.{u}) ⟶ Y.left.obj, e ∈ Y.left.marked) (K : SSet.{u}) :
    (K ⟶ (sharpMapOver X Y : SSet.{u})) ≃ (K ⟶ sections Y X) :=
  (sharpHomEquivMarkedCore K (markedMapOver X Y)).symm.trans
    ((markedMapOverEquiv X Y (sharp.obj K)).trans
      (({
        toFun := fun f ↦ ⟨f.val.hom, congrArg Hom.hom f.property⟩
        invFun := fun f ↦ ⟨⟨f.val, fun {_} _ ↦ hY _⟩, hom_ext f.property⟩
        left_inv := fun _ ↦ Subtype.ext (hom_ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
      } : {φ : X.left ⊗ sharp.obj K ⟶ Y.left // φ ≫ Y.hom = fst _ _ ≫ X.hom} ≃
          {φ : X.left.obj ⊗ K ⟶ Y.left.obj // φ ≫ Y.hom.hom = fst _ _ ≫ X.hom.hom}).trans
        (sectionSpaceHomEquiv Y.hom.hom X.hom.hom K).symm))

private theorem sharpMapOverSectionsHomEquiv_family (X Y : MarkedSSetOver S)
    (hY : ∀ e : (Δ[1] : SSet.{u}) ⟶ Y.left.obj, e ∈ Y.left.marked) {K : SSet.{u}}
    (g : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    (sectionSpaceHomEquiv Y.hom.hom X.hom.hom K
      (sharpMapOverSectionsHomEquiv X Y hY K g)).val =
      (markedMapOverEquiv X Y (sharp.obj K)
        ((sharpHomEquivMarkedCore K (markedMapOver X Y)).symm g)).val.hom := by
  unfold sharpMapOverSectionsHomEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk]
  rfl

private theorem sharpMapOverSectionsHomEquiv_comp (X Y : MarkedSSetOver S)
    (hY : ∀ e : (Δ[1] : SSet.{u}) ⟶ Y.left.obj, e ∈ Y.left.marked)
    {K L : SSet.{u}} (k : L ⟶ K) (g : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpMapOverSectionsHomEquiv X Y hY L (k ≫ g) =
      k ≫ sharpMapOverSectionsHomEquiv X Y hY K g := by
  apply (sectionSpaceHomEquiv Y.hom.hom X.hom.hom L).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter, sharpMapOverSectionsHomEquiv_family,
    sharpMapOverSectionsHomEquiv_family]
  have hw : (sharpHomEquivMarkedCore L (markedMapOver X Y)).symm (k ≫ g) =
      sharp.map k ≫ (sharpHomEquivMarkedCore K (markedMapOver X Y)).symm g :=
    hom_ext (Category.assoc _ _ _)
  rw [hw, markedMapOverEquiv_comp]
  rfl

/-- When every target edge is marked, the sharp mapping space is the section
space of the original underlying map over the original shape. -/
def sharpMapOverIsoSections (X Y : MarkedSSetOver S)
    (hY : ∀ e : (Δ[1] : SSet.{u}) ⟶ Y.left.obj, e ∈ Y.left.marked) :
    (sharpMapOver X Y : SSet.{u}) ≅ sectionSpace Y.hom.hom X.hom.hom where
  hom := sharpMapOverSectionsHomEquiv X Y hY _ (𝟙 _)
  inv := (sharpMapOverSectionsHomEquiv X Y hY _).symm (𝟙 _)
  hom_inv_id := by
    apply (sharpMapOverSectionsHomEquiv X Y hY _).injective
    rw [sharpMapOverSectionsHomEquiv_comp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← sharpMapOverSectionsHomEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]

/-- The section comparison carries the actual restriction on sharp maps to
restriction along the original map of underlying shapes. -/
theorem sharpMapOverIsoSections_naturality {X₀ X₁ : MarkedSSetOver S} (f : X₀ ⟶ X₁)
    (Y : MarkedSSetOver S)
    (hY : ∀ e : (Δ[1] : SSet.{u}) ⟶ Y.left.obj, e ∈ Y.left.marked) :
    sharpMapOverPrecomp f Y ≫ (sharpMapOverIsoSections X₀ Y hY).hom =
      (sharpMapOverIsoSections X₁ Y hY).hom ≫
        (sectionSpaceFunctor Y.hom.hom).map ((forgetOver S).map f).op := by
  apply (sectionSpaceHomEquiv Y.hom.hom X₀.hom.hom _).injective
  apply Subtype.ext
  change (sectionSpaceHomEquiv _ _ _
      (sharpMapOverPrecomp f Y ≫ sharpMapOverSectionsHomEquiv X₀ Y hY _ (𝟙 _))).val =
    (sectionSpaceHomEquiv _ _ _
      (sharpMapOverSectionsHomEquiv X₁ Y hY _ (𝟙 _) ≫
        (sectionSpaceFunctor Y.hom.hom).map ((forgetOver S).map f).op)).val
  rw [← sharpMapOverSectionsHomEquiv_comp, Category.comp_id]
  erw [sectionSpaceHomEquiv_comp_map]
  erw [sharpMapOverSectionsHomEquiv_family, sharpMapOverSectionsHomEquiv_family]
  have hw :
      (sharpHomEquivMarkedCore _ (markedMapOver X₀ Y)).symm (sharpMapOverPrecomp f Y) =
        (sharpHomEquivMarkedCore _ (markedMapOver X₁ Y)).symm (𝟙 _) ≫
          markedMapOverPrecomp f Y := by
    apply hom_ext
    change sharpMapOverPrecomp f Y ≫ (sharpMapOver X₀ Y).ι =
      ((𝟙 _) ≫ (sharpMapOver X₁ Y).ι) ≫ (markedMapOverPrecomp f Y).hom
    rw [Category.id_comp, sharpMapOverPrecomp_ι]
  rw [hw, markedMapOverEquiv_comp_precomp, comp_hom, whiskerRight_hom]
  rfl

/-- A Cartesian equivalence induces a Cartesian equivalence after maximally
marking both diagrams. The test on each right fibration uses the original
underlying map of diagrams. -/
theorem maximalMarkingEquivalences_of_isCartesianEquivalence
    {X₀ X₁ : MarkedSSetOver S} {f : X₀ ⟶ X₁} (hf : IsCartesianEquivalence f) :
    maximalMarkingEquivalences S f := by
  apply (maximalMarkingEquivalences_iff_rightFibrationSections f).2
  intro Z p hp
  obtain ⟨hCart, hEdge⟩ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp
  let Y := MarkedSSetOver.mk (natural p hCart) p
  have hY (e : (Δ[1] : SSet.{u}) ⟶ Z) : e ∈ Y.left.marked :=
    (mem_natural_marked_iff hCart e).2 (hEdge e)
  have hFibrant : markedAnodyne.rlp Y.hom := rlp_markedAnodyne_naturalHom hCart
  have hSharp₁ : (sharpMapOver X₁ Y : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver X₁ hFibrant).1
  have hSharp₀ : (sharpMapOver X₀ Y : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver X₀ hFibrant).1
  have hSections₁ : (sectionSpace p X₁.hom.hom).KanComplex :=
    kanComplex_sectionSpace_of_isRightFibration hp X₁.hom.hom
  have hSections₀ : (sectionSpace p X₀.hom.hom).KanComplex :=
    kanComplex_sectionSpace_of_isRightFibration hp X₀.hom.hom
  let e₁ := sharpMapOverIsoSections X₁ Y hY
  let e₀ := sharpMapOverIsoSections X₀ Y hY
  exact @hasSimplicialHomotopyInverse_of_iso_square _ _ _ _
    hSharp₁ hSharp₀ hSections₁ hSections₀
    (sharpMapOverPrecomp f Y) ((sectionSpaceFunctor p).map ((forgetOver S).map f).op)
    e₁.hom e₀.hom e₁.isIso_hom e₀.isIso_hom
    (sharpMapOverIsoSections_naturality f Y hY)
    ((isCartesianEquivalence_iff_sharpMapOverPrecomp f).1 hf p hCart)

/-- **HTT Proposition 3.1.5.4.** The actual identity adjunction is Quillen for
any two models with the Cartesian and maximal-marking classes, respectively. -/
theorem isQuillenAdjunction_cartesianMaximalMarking
    (M₁ M₂ : ModelCategory (MarkedSSetOver S))
    (hC₁ : letI := M₁; HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW₁ : letI := M₁; weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hC₂ : letI := M₂; HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW₂ : letI := M₂; weakEquivalences (MarkedSSetOver S) = maximalMarkingEquivalences S) :
    @IsQuillenAdjunction (MarkedSSetOver S) (MarkedSSetOver S) _ _ M₁ M₂ _ _ Adjunction.id := by
  refine @IsQuillenAdjunction.mk _ _ _ _ M₁ M₂ _ _ Adjunction.id ?_ ?_
  · intro X Y f hf
    exact hC₂.symm ▸ (hC₁ ▸ hf)
  · intro X Y f hf
    have h : cartesianEquivalences S f := hW₁ ▸ hf.2
    exact ⟨hC₂.symm ▸ (hC₁ ▸ hf.1),
      hW₂.symm ▸ maximalMarkingEquivalences_of_isCartesianEquivalence (f := f) h⟩

/-- The two original model structures on the same marked slice realize the
identity Quillen adjunction over every simplicial base. -/
theorem exists_cartesianMaximalMarkingQuillenAdjunction (S : SSet.{u}) :
    ∃ (M₁ M₂ : ModelCategory (MarkedSSetOver S)),
      (letI := M₁; HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S) ∧
      (letI := M₁; weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S) ∧
      (letI := M₂; HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S) ∧
      (letI := M₂; weakEquivalences (MarkedSSetOver S) = maximalMarkingEquivalences S) ∧
      @IsQuillenAdjunction (MarkedSSetOver S) (MarkedSSetOver S) _ _ M₁ M₂ _ _ Adjunction.id := by
  obtain ⟨M₁, _, hC₁, hW₁, _, _⟩ := exists_cartesianModelCategory S
  obtain ⟨M₂, _, hC₂, hW₂, _, _, _, _⟩ := exists_maximalMarkingQuillenEquivalence S
  exact ⟨M₁, M₂, hC₁, hW₁, hC₂, hW₂,
    isQuillenAdjunction_cartesianMaximalMarking M₁ M₂ hC₁ hW₁ hC₂ hW₂⟩

end
end HigherToposTheory.MarkedSSet
