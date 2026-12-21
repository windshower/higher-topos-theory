module

import HigherToposTheory.Chapter7.DegreewiseSheafCounterexamples

/-!
Import and exposure check for `HigherToposTheory.Chapter7.ConstantSimplicialPresheaves` and
`HigherToposTheory.Chapter7.DegreewiseSheafCounterexamples`.
-/

open CategoryTheory HigherToposTheory Opposite

universe u

example : List Lean.Name := [
  ``bijective_precomp_constantSimplicialPresheaf,
  ``weakEquivalence_mappingPrecomp_constantSimplicialPresheaf_iff,
  ``isLocalAtCoveringSieve_constant_iff_isSheafFor,
  ``isSimplicialPresheafSheaf_constant_iff_isSheafFor,
  ``isSimplicialPresheafSheaf_constant_iff_isSheaf,
  ``isSheaf_iff_isSheafFor_openSieveCovers,
  ``isSimplicialPresheafSheaf_iff_degreewise_isSheafFor_of_constantValues,
  ``isSimplicialPresheafSheaf_iff_degreewise_isSheaf_of_constantValues,
  ``isLocalAtCoveringSieve_iff_of_weakEquivalence,
  ``isSimplicialPresheafSheaf_iff_of_weakEquivalence,
  ``isSimplicialPresheafSheaf_tuplePresheaf_iff,
  ``isSheaf_simplicialPresheafDegree_tuplePresheaf,
  ``exists_degreewise_isSheaf_not_isSimplicialPresheafSheaf,
  ``exists_isSimplicialPresheafSheaf_not_degreewise_isSheaf]

-- Every degree of a constant simplicial presheaf is the presheaf of sets.
example {C : Type u} [Category.{u} C] (P : C ⥤ Type u) (n : ℕ) :
    simplicialPresheafDegree (constantSimplicialPresheaf P) n = P :=
  rfl

-- The `n`-simplices of the presheaf of tuples are the tuples of length `n + 1`.
example {B : Type u} [Preorder B] (A : Bᵒᵖ ⥤ Type u) (n : ℕ) (V : Bᵒᵖ) :
    (simplicialPresheafDegree (tuplePresheaf A) n).obj V = (Fin (n + 1) → A.obj V) :=
  rfl
