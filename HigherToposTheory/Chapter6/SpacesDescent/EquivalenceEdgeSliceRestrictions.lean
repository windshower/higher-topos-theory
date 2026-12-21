module

import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

open CategoryTheory MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem sliceRestriction_comp {A B D X : SSet.{u}}
    (i : A ⟶ B) (j : B ⟶ D) (p : D ⟶ X) {r : A ⟶ X}
    (h : i ≫ (j ≫ p) = r) :
    simplicialOvercategoryRestrict j (p := p) rfl ≫
      simplicialOvercategoryRestrict i (p := j ≫ p) h =
    simplicialOvercategoryRestrict (i ≫ j) (p := p) ((Category.assoc _ _ _).trans h) := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict j (p := p) rfl),
    simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict (i ≫ j) (p := p) ((Category.assoc _ _ _).trans h)),
    simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← Functor.map_comp, prod_comp,
    Category.id_comp]

/-- The target restriction is a categorical equivalence when the supplied
coherent edge is itself an equivalence. -/
theorem categoricalEquivalences_overEdgeToTarget_of_invStruct {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    categoricalEquivalences (overEdgeToTarget e) := by
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  obtain ⟨p, hp⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension e).1 he
  change j ≫ p = e at hp
  subst e
  let r := simplicialOvercategoryRestrict j (p := p) rfl
  have trivial (i : Fin 2) (hl : leftAnodyneExtensions (stdSimplex.δ i ≫ j))
      (v : (Δ[0] : SSet.{u}) ⟶ X) (hv : stdSimplex.δ i ≫ (j ≫ p) = v) :
      categoricalEquivalences (r ≫ simplicialOvercategoryRestrict (stdSimplex.δ i) hv) := by
    rw [sliceRestriction_comp]
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    let h := (Category.assoc (stdSimplex.δ i) j p).trans hv
    have hh {w : (Δ[0] : SSet.{u}) ⟶ X} (hw : (stdSimplex.δ i ≫ j) ≫ p = w) :
        trivialKanFibrations (simplicialOvercategoryRestrict (stdSimplex.δ i ≫ j) (p := p) hw) := by
      subst w
      exact Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _ hl _
    exact hh h
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ j = SSet.const coherentIso.x₀ := by
    dsimp only [j]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ j = SSet.const coherentIso.x₁ := by
    dsimp only [j]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
  have hs : categoricalEquivalences (r ≫ overEdgeToSource (j ≫ p)) :=
    trivial 1 (h₀.symm ▸ (coherentIso.sourceInclusion_eq_const ▸ leftAnodyneExtensions_coherentSource))
      _ (edgeVertex_δ_one (j ≫ p))
  have hr := categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_overEdgeToSource (j ≫ p)) hs
  exact categoricalEquivalences.of_precomp _ _ hr
    (trivial 0 (h₁.symm ▸ leftAnodyneExtensions_coherentTarget) _ (edgeVertex_δ_zero (j ≫ p)))

end
end HigherToposTheory
