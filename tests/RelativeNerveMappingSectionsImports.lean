module

import HigherToposTheory.Chapter7.RelativeNerveMappingSections

/-!
Import and exposure check for `HigherToposTheory.Chapter7.RelativeNerveMappingSections`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.RelativeNerve Opposite
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceFunctor sectionSpaceRestriction)

universe u

example : List Lean.Name := [
  ``simplicialPresheafMappingPostcomp,
  ``simplicialPresheafMappingVertexEquiv,
  ``simplicialPresheafMappingVertexEquiv_apply,
  ``leftAdjointTensorIso,
  ``tensorHomEquivSections,
  ``sectionSpaceHomEquiv_tensorHomEquivSections,
  ``tensorHomEquivSections_parameter,
  ``leftAdjointMappingSpaceIso_vertex,
  ``leftAdjointMappingSpaceIso_postcomp,
  ``simplicialGeometricWeakEquivalences_sectionSpaceFunctor_map_iff,
  ``simplicialGeometricWeakEquivalences_sectionSpaceRestriction_iff]

-- The free diagram may be written with `leftAdjointObj`.
noncomputable example {C : Type u} [SmallCategory C] (X : Over (nerve C)) (F : C ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace (leftAdjointObj X) F ≅
      sectionSpace (relativeNerveProjection F) X.hom :=
  leftAdjointMappingSpaceIso X F

-- On presheaves over a preorder the mapping complex is the one of the sheaf condition, and
-- restriction of sections is computed by precomposition there.
example {B : Type u} [Preorder B] {X Y : Over (nerve Bᵒᵖ)} (f : X ⟶ Y) (F : Bᵒᵖ ⥤ SSet.{u}) :
    (sectionSpaceFunctor (relativeNerveProjection F)).map f.op =
      (leftAdjointMappingSpaceIso Y F).inv ≫
        simplicialPresheafMappingPrecomp F (leftAdjointFunctor.map f) ≫
          (leftAdjointMappingSpaceIso X F).hom :=
  (Iso.eq_inv_comp _).2 (leftAdjointMappingSpaceIso_precomp f F).symm

example {B : Type u} [Preorder B] (P F : Bᵒᵖ ⥤ SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (simplicialPresheafMappingSpace P F).obj n =
      (presheafTensor P (SSet.stdSimplex.obj n.unop) ⟶ F) :=
  rfl
