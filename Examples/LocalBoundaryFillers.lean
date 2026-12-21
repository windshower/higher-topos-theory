module

import HigherToposTheory.Chapter7.LocalBoundaryFillers
import HigherToposTheory.Chapter7.StrictSheafGlobalSections
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import Mathlib.Topology.Instances.Nat

/-!
# Connective and non-connective sheaves of spaces

1. The skyscraper sheaf at a point `x` with two different values `a` and `b` has global sections,
   but its map to the final sheaf is not `n`-connective for any `n ≥ 1`. The pair of sections `a`,
   `b` is a map from `∂Δ[1]` which does not extend to `Δ[1]` on any neighborhood of `x`.
2. A strict presheaf with contractible values is a sheaf, and it satisfies the connectivity
   hypothesis for every `n`. So it is locally `n`-connective, and the hypotheses of the theorem on
   global sections can be met.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LocalBoundaryFillers

noncomputable section

/-! ### Skyscraper sheaves -/

/-- Two vertices of `Y` form a map from `∂Δ[1]`. If its image in `Z` extends to `Δ[1]`, then the
images of the vertices lie in one path component. -/
private theorem exists_pair {Y : SSet.{u}} (s r : Y _⦋0⦌) :
    ∃ g : (∂Δ[1] : SSet.{u}) ⟶ Y, ∀ {Z : SSet.{u}} (p : Y ⟶ Z),
      (∃ h : (Δ[1] : SSet.{u}) ⟶ Z, (SSet.boundary 1).ι ≫ h = g ≫ p) →
        mapπ₀ p (π₀.mk s) = mapπ₀ p (π₀.mk r) := by
  let g := isPushout_boundaryOne.desc (SSet.yonedaEquiv.symm s) (SSet.yonedaEquiv.symm r)
    (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨g, fun {Z} p ⟨h, hh⟩ ↦ ?_⟩
  have h₁ : stdSimplex.δ 1 ≫ h = SSet.yonedaEquiv.symm (p.app _ s) := by
    rw [← boundaryOneInl_ι, Category.assoc, hh, isPushout_boundaryOne.inl_desc_assoc,
      SSet.yonedaEquiv_symm_comp]
  have h₀ : stdSimplex.δ 0 ≫ h = SSet.yonedaEquiv.symm (p.app _ r) := by
    rw [← boundaryOneInr_ι, Category.assoc, hh, isPushout_boundaryOne.inr_desc_assoc,
      SSet.yonedaEquiv_symm_comp]
  rw [mapπ₀_mk, mapπ₀_mk]
  exact π₀.sound (Edge.mk (SSet.yonedaEquiv h)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]))

section Skyscraper

variable {X : Type (u + 1)} [TopologicalSpace X] (x : X) {A : Type u}

/-- The skyscraper sheaf has a global section for each value. -/
theorem nonempty_edge_skyscraperSheaf (a : A)
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    Nonempty (Edge t (skyscraperSheaf x A)) := by
  obtain ⟨s, -⟩ := π₀.mk_surjective ((skyscraperSectionsEquiv x A ⊤).symm fun _ ↦ a)
  exact (nonempty_edge_iff_nonempty_sheafSections_top ht _).2 ⟨s⟩

/-- If `A` has two different elements, then the skyscraper sheaf with values `A` is not
`n`-connective for `n ≥ 1`. -/
theorem not_isNConnective_skyscraperSheaf {a b : A} (hab : a ≠ b)
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : Edge (skyscraperSheaf x A) t) {n : WithBot (WithTop ℕ)} (hn : 1 ≤ n) :
    ¬ IsNConnective n f := by
  intro hf
  obtain ⟨s, hs⟩ := π₀.mk_surjective ((skyscraperSectionsEquiv x A ⊤).symm fun _ ↦ a)
  obtain ⟨r, hr⟩ := π₀.mk_surjective ((skyscraperSectionsEquiv x A ⊤).symm fun _ ↦ b)
  obtain ⟨g, hg⟩ := exists_pair s r
  obtain ⟨W, hW, hxW, h⟩ := hf.exists_local_boundary_filler ht (k := 1) hn g (Opens.mem_top x)
  have key := congrArg (fun c ↦ skyscraperSectionsEquiv x A W c ⟨hxW⟩) (hg _ h)
  rw [skyscraperSectionsEquiv_restriction, skyscraperSectionsEquiv_restriction, hs, hr,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
  exact hab key

end Skyscraper

/-! ### Contractible values -/

/-- A final object is `n`-connective for every `n`. -/
theorem isNConnective_id_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) (n : WithBot (WithTop ℕ)) : IsNConnective n (Edge.id t) := by
  cases n with
  | bot => trivial
  | coe n =>
    refine ⟨isEffectiveEpimorphism_id t, fun k _ ↦ ?_⟩
    let := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
    refine (hasTrivialHomotopyGroup_iff_of_trivialKanFibration
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht)
        (overcategoryVertex (Edge.id t)) k).2 ?_
    rw [simplicialOvercategoryProjection_overcategoryVertex]
    -- The constant cone is the cotensor, and its evaluation is an identity.
    have hfin : IsTruncatedObject (-2) (overcategoryVertex (Edge.id t)) :=
      (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) (Edge.id t)).1
        ((isTruncatedMorphism_neg_two_iff_isIso _).2 (by
          rw [HomotopyCategory.homMk_id]
          infer_instance))
    refine ⟨SSet.const t, SSet.comp_const _ _, isLimitDiagram_of_forall_isFinal _ fun z ↦ ?_,
      t, Edge.id t, ?_, _, hfin, Edge.id _, ?_⟩
    · exact (const_app_vertex t z).symm ▸ ht
    · rw [SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) t,
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    · refine (isLocalizationMorphism_iff_isIso_precompose_edge _ _).2
        ⟨hfin.mono (by norm_num), fun z _ ↦ ?_⟩
      have : IsIso (eEdge (Edge.id (overcategoryVertex (Edge.id t)))) :=
        (isIso_eEdge_iff _).2 (by rw [HomotopyCategory.homMk_id]; infer_instance)
      exact isIso_preHom (eEdge (Edge.id (overcategoryVertex (Edge.id t)))) (eVertex _ z)

section Strict

variable {X : Type u} [TopologicalSpace X] {F : (Opens X)ᵒᵖ ⥤ SSet.{u}}
  {hF : ∀ V, (F.obj V).KanComplex}
  (hfin : ∀ V, IsFinal spaces.{u} (spaces.ofKan ((strictKanDiagram F hF).obj V)))
include hfin

/-- A strict presheaf with contractible values is a sheaf. -/
theorem isSheaf_of_contractible : IsSheaf (strictPresheafDiagramOfSpace F hF) :=
  isSheaf_of_isFinal_of_isEmpty (W := ⊤)
    (fun V _ ↦ (strictPresheafDiagram_vertex _ F hF V).symm ▸ hfin _) fun _ h ↦ (h le_top).elim

/-- It is a final object of `Shv(X)`. -/
theorem isFinal_of_contractible :
    IsFinal _ (sheafOfDiagram _ (isSheaf_of_contractible hfin)) := by
  refine (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ _).2 fun V ↦ ?_
  have h : (functionSpaceVertexEquiv _ _).symm
      (sheafOfDiagram _ (isSheaf_of_contractible hfin)).val = strictPresheafDiagramOfSpace F hF :=
    Equiv.symm_apply_apply _ _
  rw [sheafEvaluation_app_vertex, h, strictPresheafDiagram_vertex]
  exact hfin _

/-- A strict presheaf with contractible values is locally `n`-connective for every `n`. -/
theorem isLocallyConnective_of_contractible (n : ℕ) : IsLocallyConnective id F n :=
  (isNConnective_id_of_isFinal (isFinal_of_contractible hfin) _).isLocallyConnective
    (isFinal_of_contractible hfin)

end Strict

/-- The hypotheses of the theorem on global sections hold for the constant presheaf with value the
one-point space on the discrete space of natural numbers, which has covering dimension zero. -/
example : Nonempty ((((Functor.const (Opens ℕ)ᵒᵖ).obj onePointSpace.{0}.obj).obj (op ⊤)) _⦋0⦌) := by
  let F : (Opens ℕ)ᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj onePointSpace.{0}.obj
  have hfin (V) : IsFinal spaces.{0}
      (spaces.ofKan ((strictKanDiagram F fun _ ↦ onePointSpace.property).obj V)) :=
    isFinal_onePointSpace
  exact (isNConnective_id_of_isFinal (isFinal_of_contractible hfin)
    _).nonempty_obj_top_of_hasCoveringDimLE (hasCoveringDimLE_zero_of_discrete ℕ)
      (isFinal_of_contractible hfin)

end

end HigherToposTheory.Examples.LocalBoundaryFillers
