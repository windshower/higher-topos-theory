module

import HigherToposTheory.Chapter7.SieveDescentSections

/-!
Import and exposure check for `HigherToposTheory.Chapter7.SieveDescentSections`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.RelativeNerve Opposite

universe u

example : List Lean.Name := [
  ``simplicialPresheafMappingPrecomp_comp,
  ``simplicialPresheafMappingPrecomp_id,
  ``weakEquivalence_mappingPrecomp,
  ``weakEquivalence_mappingPrecomp_comp_iff,
  ``isLocalAtCoveringSieve_iff_of_cofibrant,
  ``isCofibrant_leftAdjointFunctor_obj,
  ``mono_nerveOfSetMap,
  ``weakEquivalence_freeDiagramToSieve,
  ``isCofibrant_representableSimplicialPresheaf,
  ``isLocalAtCoveringSieve_iff_sectionSpaceRestriction,
  ``isSimplicialPresheafSheaf_iff_sectionSpaceRestriction]

-- Locality at a sieve makes sense over a preorder without meets.
example {B : Type u} [Preorder B] (F : Bᵒᵖ ⥤ SSet.{u}) {U : B} {S : Set B} (hS : IsLowerSet S)
    (hU : ∀ V ∈ S, V ≤ U) : Prop :=
  IsLocalAtCoveringSieve F hS hU

-- Simplices of `nerveOfSet S` are chains in `Sᵒᵖ`, and its structure map forgets membership.
example {B : Type u} [Preorder B] (S : Set B) (σ : ComposableArrows (S : Type u)ᵒᵖ 1)
    (i : Fin 2) :
    (show ComposableArrows Bᵒᵖ 1 from (nerveOfSet S).hom.app (op (SimplexCategory.mk 1)) σ).obj i =
      op (σ.obj i).unop.1 :=
  rfl
