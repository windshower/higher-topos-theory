module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
public import HigherToposTheory.Chapter7.SheafLimits

import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PosetConeCofinality

/-!
# Global sections on a coherent space commute with filtered colimits

[HTT Corollary 7.3.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798): if `X` is a
coherent topological space, then `Γ : Shv(X) ⟶ 𝒮`, `F ↦ F(X)`, commutes with filtered colimits.

A space is coherent if its compact open subsets form a basis and are closed under finite
intersections ([HTT, p. 683](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=701)). The empty
intersection is included, so `X` is compact. In Mathlib these conditions are `PrespectralSpace X`,
`QuasiSeparatedSpace X` and `CompactSpace X`. No separation axiom is assumed. Compactness is used
only for `Γ`: without it, the sections over each compact open subset still commute with filtered
colimits.

* `IsKappaFiltered.isCompactOpenSheaf_colimitConeApex`: the conditions of HTT Theorem 7.3.5.2 on a
  presheaf on the compact open subsets are closed under filtered colimits, because they concern a
  final object and pullback squares.
* `IsKappaFiltered.exists_colimitDiagram_sheavesOfSpace` and
  `IsKappaFiltered.isColimitDiagram_sheavesOfSpace_iff`: filtered colimits in `Shv(X)` exist and
  are computed on sections over compact open subsets.
* `isSmallKappaContinuous_sheafEvaluation`: evaluation at a compact open subset preserves small
  filtered colimits, in the sense of HTT Definition 5.3.4.5.
* `isSmallKappaContinuous_sheafGlobalSections` and its form
  `isSmallKappaContinuous_sheafGlobalSections_ulift` for `X : Type u` are HTT Corollary 7.3.5.4.

The book states the corollary without proof. The proof here follows that of HTT Corollary 7.3.4.12,
and does not use proper maps of ∞-topoi (HTT Corollary 7.3.5.3). Sheaves of spaces in
`spaces.{u}` form a simplicial set in the universe `u + 1`, so `X` lives in `Type (u + 1)` here and
its set of compact open subsets is assumed to be `u`-small.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Compact-open sheaves are closed under filtered colimits -/

section CompactOpenSheaves

variable {X : Type (u + 1)} [TopologicalSpace X] [QuasiSeparatedSpace X]
  {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

/-- **A filtered colimit of compact-open sheaves is a compact-open sheaf.** Let
`q : K▹ ⟶ Fun(N(U₀(X)ᵒᵖ), 𝒮)` be a colimit diagram of a filtered shape. If the functors in its base
satisfy conditions (1) and (2) of HTT Theorem 7.3.5.2, then so does the functor at the cone
point. Both conditions say that the values on a finite cone form a limit diagram. -/
theorem IsKappaFiltered.isCompactOpenSheaf_colimitConeApex {κ : Cardinal.{u}}
    (hK : IsKappaFiltered K κ)
    (q : simplicialRightCone K ⟶ (ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u})
    (hq : IsColimitDiagram q)
    (hs : ∀ k : K _⦋0⦌, IsCompactOpenSheaf ((functionSpaceVertexEquiv _ spaces.{u}).symm
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsCompactOpenSheaf ((functionSpaceVertexEquiv _ spaces.{u}).symm (colimitConeApex q)) := by
  have hpt := (isColimitDiagram_functorSpaces_iff q).1 hq
  have : IsEmpty (posetSubBelow (fun _ : CompactOpen X ↦ False) ⊥) := ⟨fun x ↦ x.2.2⟩
  have hN : IsEmpty (nerve (posetSubBelow (fun _ : CompactOpen X ↦ False) ⊥)ᵒᵖ).N :=
    ⟨fun x ↦ this.false (x.simplex.obj 0).unop⟩
  refine ⟨?_, fun U V ↦ hK.isPullbackSquare_comp_of_pointwise_colimitDiagram _ q hpt fun k ↦
    (hs k).isPullback_union U V⟩
  rw [isFinal_iff_isLimitDiagram_posetCone_empty (fun _ : CompactOpen X ↦ False)]
  exact hK.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (L := nerve (posetSubBelow (fun _ : CompactOpen X ↦ False) ⊥)ᵒᵖ)
    (hasCardinalLT_of_finite _ κ hK.2.1.aleph0_le) _ q (fun _ ↦ hpt _) fun k ↦
      (isFinal_iff_isLimitDiagram_posetCone_empty _ _ _).1 (hs k).isFinal_empty

end CompactOpenSheaves

/-! ### Filtered colimits of sheaves -/

section Sheaves

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- A small space has a small set of compact open subsets. -/
instance small_compactOpen [Small.{u} X] : Small.{u} (CompactOpen X) :=
  small_of_injective (f := fun U : CompactOpen X ↦ (U.1 : Set X)) fun _ _ h ↦
    Subtype.ext (Opens.ext h)

private theorem exists_compactOpenLimit [Small.{u} (CompactOpen X)]
    (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌)
    (d : rightCommaLink (compactOpenProperty X) y ⟶ spaces.{u}) :
    ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c := by
  obtain ⟨U, rfl⟩ := nerveVertex_surjective y
  let Q := fun W : Opens X ↦ IsCompact (W : Set X)
  let e := posetRightCommaIso Q U.unop
  have : Small.{u} (posetSubBelow Q U.unop) :=
    small_of_injective (f := fun W ↦ (⟨W.1, W.2.2⟩ : CompactOpen X)) fun _ _ h ↦
      Subtype.ext (congrArg (fun V : CompactOpen X ↦ V.1) h)
  have : FunctorToTypes.Small.{u} (nerve (posetSubBelow Q U.unop)ᵒᵖ) := small_nerve_op
  have : FunctorToTypes.Small.{u} (rightCommaLink (compactOpenProperty X) (nerveVertex U)) :=
    fun n ↦ small_of_injective (f := e.inv.app n) ((mono_iff_injective _).1 inferInstance)
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces d
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- The restriction of a sheaf of spaces to compact open subsets, as a presheaf. -/
private abbrev compactValues (X : Type (u + 1)) [TopologicalSpace X] :
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶
      (ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u} :=
  (sheavesOfSpace X spaces.{u}).ι ≫ (pre (compactOpensInclusion X)).app spaces.{u}

private theorem compactValues_evalAtVertex (U : CompactOpen X) :
    compactValues X ≫ evalAtVertex (posetOpVertex U) spaces.{u} =
      sheafEvaluation spaces.{u} U.1 := by
  have h : (compactOpensInclusion X).app (op ⦋0⦌) (posetOpVertex U) = posetOpVertex U.1 := by
    apply nerveEquiv.injective
    rfl
  rw [Category.assoc, evalAtVertex_pre, h, sheafEvaluation]

variable {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

private theorem isColimitDiagram_compactValues_iff
    (q : simplicialRightCone K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) :
    IsColimitDiagram (q ≫ compactValues X) ↔
      ∀ U : Opens X, IsCompact (U : Set X) →
        IsColimitDiagram (q ≫ sheafEvaluation spaces.{u} U) := by
  have h (U : CompactOpen X) : (q ≫ compactValues X) ≫ evalAtVertex (posetOpVertex U) spaces.{u} =
      q ≫ sheafEvaluation spaces.{u} U.1 := by
    rw [Category.assoc, compactValues_evalAtVertex]
  refine (isColimitDiagram_functorSpaces_iff _).trans ⟨fun hq U hU ↦ ?_, fun hq x ↦ ?_⟩
  · exact h ⟨U, hU⟩ ▸ hq _
  · obtain ⟨U, rfl⟩ := nerveVertex_surjective x
    exact (h U.unop).symm ▸ hq _ U.unop.2

variable [QuasiSeparatedSpace X] [PrespectralSpace X] [Small.{u} (CompactOpen X)]

/-- **Filtered colimits of sheaves of spaces exist.** On a space whose compact open subsets form a
basis closed under binary intersections, a small filtered diagram of sheaves has a colimit, and its
sections over each compact open subset form a colimit diagram. -/
theorem IsKappaFiltered.exists_colimitDiagram_sheavesOfSpace {κ : Cardinal.{u}}
    (hK : IsKappaFiltered K κ) (p : K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) :
    ∃ q : simplicialRightCone K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q ∧
        ∀ U : Opens X, IsCompact (U : Set X) →
          IsColimitDiagram (q ≫ sheafEvaluation spaces.{u} U) := by
  let S := spaces.{u}
  let r := coherentSheafRestriction X S
  let : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj S).Quasicategory :=
    functorSimplicialSet_quasicategory _ S
  have hr : r ≫ (compactOpenSheaves X S).ι = compactValues X := coherentSheafRestriction_ι X S
  obtain ⟨d, hd, hcolim⟩ : ∃ d : simplicialRightCone K ⟶ (ihom (nerve (CompactOpen X)ᵒᵖ)).obj S,
      simplicialRightConeDiagram.app K ≫ d = p ≫ compactValues X ∧ IsColimitDiagram d :=
    exists_colimitDiagram_functorSpaces (p ≫ compactValues X)
  have hbase (k : K _⦋0⦌) : compactOpenSheafObjects X S (SSet.HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ d).app (op ⦋0⦌) k)) := by
    have h : simplicialRightConeDiagram.app K ≫ d = (p ≫ r) ≫ (compactOpenSheaves X S).ι := by
      rw [hd, Category.assoc, hr]
    rw [h]
    exact (mem_fullSubcategory_obj_zero _ _).1 ((p ≫ r).app (op ⦋0⦌) k).property
  have hrange : Subcomplex.range d ≤ compactOpenSheaves X S := by
    apply simplicialJoin_range_le_fullSubcategory
    · exact range_le_fullSubcategory_of_vertices _ _ hbase
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact hK.isCompactOpenSheaf_colimitConeApex d hcolim hbase
  let d' : simplicialRightCone K ⟶ (compactOpenSheaves X S : SSet.{u + 1}) :=
    Subcomplex.lift d hrange
  have hd' : d' ≫ (compactOpenSheaves X S).ι = d := Subcomplex.lift_ι _ _
  have hcolim' : IsColimitDiagram d' :=
    isColimitDiagram_of_fullSubcategory _ d' (hd'.symm ▸ hcolim)
  -- The restriction to compact opens is a trivial Kan fibration, so `d'` lifts with base `p`.
  have hTriv := trivialKanFibrations_coherentSheafRestriction X S exists_compactOpenLimit
  have hsq : CommSq p (simplicialRightConeDiagram.app K) r d' := ⟨by
    apply (cancel_mono (compactOpenSheaves X S).ι).1
    rw [Category.assoc, Category.assoc, hd', hr]
    exact hd.symm⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  have : HasLiftingProperty (simplicialRightConeDiagram.app K) r :=
    hTriv _ (LeanFormalizations.Quasicategories.mono_rightConeInclusion K)
  have hval : hsq.lift ≫ compactValues X = d := by
    rw [← hr, ← Category.assoc, hsq.fac_right, hd']
  refine ⟨hsq.lift, hsq.fac_left, ?_, (isColimitDiagram_compactValues_iff _).1
    (hval.symm ▸ hcolim)⟩
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences_coherentSheafRestriction X S exists_compactOpenLimit) _).1
  exact hsq.fac_right.symm ▸ hcolim'

/-- **Filtered colimits of sheaves of spaces are computed on compact open subsets.** A cone of
sheaves on a small filtered diagram is a colimit diagram exactly when its sections over each compact
open subset form a colimit diagram. -/
theorem IsKappaFiltered.isColimitDiagram_sheavesOfSpace_iff {κ : Cardinal.{u}}
    (hK : IsKappaFiltered K κ)
    (q : simplicialRightCone K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) :
    IsColimitDiagram q ↔ ∀ U : Opens X, IsCompact (U : Set X) →
      IsColimitDiagram (q ≫ sheafEvaluation spaces.{u} U) := by
  let S := spaces.{u}
  let : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj S).Quasicategory :=
    functorSimplicialSet_quasicategory _ S
  obtain ⟨r, hr, hcolim, hval⟩ :=
    hK.exists_colimitDiagram_sheavesOfSpace (simplicialRightConeDiagram.app K ≫ q)
  refine ⟨fun hq U hU ↦ isColimitDiagram_comp_of_base_eq _ hr.symm hq hcolim (hval U hU),
    fun hq ↦ ?_⟩
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences_coherentSheafRestriction X S exists_compactOpenLimit) _).1
  apply isColimitDiagram_of_fullSubcategory
  have h : (q ≫ coherentSheafRestriction X S) ≫ (compactOpenSheaves X S).ι =
      q ≫ compactValues X := (Category.assoc _ _ _).trans (by rw [coherentSheafRestriction_ι])
  exact h.symm ▸ (isColimitDiagram_compactValues_iff q).2 hq

/-- Sections over a compact open subset commute with small filtered colimits of sheaves. The space
itself need not be compact. -/
theorem isSmallKappaContinuous_sheafEvaluation {U : Opens X} (hU : IsCompact (U : Set X)) :
    IsSmallKappaContinuous.{u + 1, v, u} (sheafEvaluation spaces.{u} U) Cardinal.aleph0 := by
  have hf {K : SSet.{u + 1}} (hK : IsKappaFiltered K Cardinal.aleph0.{v}) :
      IsKappaFiltered K Cardinal.aleph0.{u} := by
    have h := (isKappaFiltered_lift_iff.{u + 1, v, u} K Cardinal.aleph0).2 hK
    rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{v, u}] at h
    exact (isKappaFiltered_lift_iff.{u + 1, u, v} K Cardinal.aleph0).1 h
  exact
    { domain :=
        { quasicategory := inferInstance
          isRegular := Cardinal.isRegular_aleph0
          exists_colimit := fun hK p ↦
            let ⟨q, hq, hcolim, _⟩ := (hf hK).exists_colimitDiagram_sheavesOfSpace p
            ⟨q, hq, hcolim⟩ }
      codomain := inferInstance
      preserves_colimit := fun hK q hq ↦
        ((hf hK).isColimitDiagram_sheavesOfSpace_iff q).1 hq U hU }

end Sheaves

/-! ### Global sections -/

/-- The global sections functor `Γ : Shv(X; C) ⟶ C`, `F ↦ F(X)`. -/
@[expose] def sheafGlobalSections (X : Type u) [TopologicalSpace X] (C : SSet.{u}) :
    (sheavesOfSpace X C : SSet.{u}) ⟶ C :=
  sheafEvaluation C ⊤

/-- On objects, `Γ` is the value of a sheaf at the whole space. -/
theorem sheafGlobalSections_app_vertex {X : Type u} [TopologicalSpace X] {C : SSet.{u}}
    (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) :
    (sheafGlobalSections X C).app (op ⦋0⦌) F = sheafValue F ⊤ :=
  sheafEvaluation_app_vertex F ⊤

/-- **HTT Corollary 7.3.5.4.** Let `X` be a coherent space with a small set of compact open subsets,
for example a small coherent space. Then `Shv(X)` has small filtered colimits and
`Γ : Shv(X) ⟶ 𝒮` preserves them. -/
theorem isSmallKappaContinuous_sheafGlobalSections (X : Type (u + 1)) [TopologicalSpace X]
    [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X] [Small.{u} (CompactOpen X)] :
    IsSmallKappaContinuous.{u + 1, v, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0 :=
  isSmallKappaContinuous_sheafEvaluation isCompact_univ

/-- **HTT Corollary 7.3.5.4** for a coherent space `X` in the universe of the spaces of sections. As
elsewhere in the Book, `Shv(X)` is formed on the copy of `X` in the next universe. -/
theorem isSmallKappaContinuous_sheafGlobalSections_ulift (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X] :
    IsSmallKappaContinuous.{u + 1, v, u}
      (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) Cardinal.aleph0 := by
  have h := (Homeomorph.ulift.{u + 1, u} (X := X)).isOpenEmbedding
  have := h.quasiSeparatedSpace
  have := h.prespectralSpace
  exact isSmallKappaContinuous_sheafGlobalSections _

end

end HigherToposTheory
