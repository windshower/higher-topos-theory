module

import HigherToposTheory.Chapter7.OpenRestriction

/-!
The module on restriction to open subspaces alone gives its public names. The image of open subsets
unfolds, so the sections of a restriction are found without further imports, for sheaves with values
in an arbitrary quasicategory.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace Topology
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``isQuasicategoryLeftAdjoint_fullSubcategoryPre,
    ``isQuasicategoryLeftAdjoint_fullSubcategoryPre_of_le, ``imageOpens_preimageOpens_of_le,
    ``IsSheaf.comp_imageOpens, ``sheafOpenRestriction_ι_assoc,
    ``sheafDirectImage_sheafOpenRestriction_assoc,
    ``sheafDirectImage_sheafOpenRestriction_baseChange,
    ``isLeftAdjointableSquare_sheafDirectImage_open,
    ``isLeftAdjointableSquare_sheafDirectImage_open_subset]

variable {V Y : Type u} [TopologicalSpace V] [TopologicalSpace Y] {j : C(V, Y)}
  (hj : IsOpenEmbedding j) {C : SSet.{u}} [C.Quasicategory]

-- The sections of a restriction over `O` are the sections over `j(O)`.
example (O : Opens V) : sheafOpenRestriction hj C ≫ sheafEvaluation C O =
    sheafEvaluation C ⟨j '' O, hj.isOpenMap _ O.isOpen⟩ :=
  sheafOpenRestriction_sheafEvaluation hj C O

-- The sections of `j_* j^* F` over `U` are the sections of `F` over `U ∩ j(V)`.
example (U : Opens Y) :
    (sheafOpenRestriction hj C ≫ sheafDirectImage j C) ≫ sheafEvaluation C U =
      sheafEvaluation C (U ⊓ ⟨Set.range j, hj.isOpen_range⟩) := by
  rw [Category.assoc, sheafDirectImage_sheafEvaluation, sheafOpenRestriction_sheafEvaluation]
  exact congrArg (sheafEvaluation C) (Opens.ext Set.image_preimage_eq_inter_range)
