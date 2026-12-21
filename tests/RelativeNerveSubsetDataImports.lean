module

import HigherToposTheory.Chapter3.RelativeNerveSubsetData

open CategoryTheory
open HigherToposTheory HigherToposTheory.RelativeNerve

universe u

example : List Lean.Name := [
  ``prefixOrderIso,
  ``prefixFaceIso,
  ``prefixFaceIso_hom_ι,
  ``faceImageMap,
  ``faceImageMap_ι,
  ``SubsetSimplex,
  ``SubsetSimplex.compatible,
  ``Simplex.subsetValue,
  ``Simplex.subsetValue_compatible,
  ``Simplex.toSubsetSimplex,
  ``SubsetSimplex.prefixValue,
  ``SubsetSimplex.prefixValue_compatible,
  ``SubsetSimplex.toSimplex,
  ``toSimplex_toSubsetSimplex,
  ``toSubsetSimplex_toSimplex,
  ``subsetSimplexEquiv,
  ``SubsetSimplex.restrict,
  ``toSubsetSimplex_restrict,
  ``SubsetSimplex.restrict_id,
  ``SubsetSimplex.restrict_comp,
  ``subsetRelativeNerve,
  ``subsetRelativeNerveProjection,
  ``relativeNerveSubsetIso,
  ``relativeNerveSubsetIso_hom_projection]

-- The module import exposes the simplices of the subset-data nerve and the
-- components of the comparison.
example {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) (n : ℕ) :
    (subsetRelativeNerve F).obj (Opposite.op (SimplexCategory.mk n)) = SubsetSimplex F n := rfl

example {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) (n : ℕ) (x : Simplex F n) :
    (subsetSimplexEquiv F n x).base = x.base := rfl
