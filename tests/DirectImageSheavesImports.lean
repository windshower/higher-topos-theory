module

import HigherToposTheory.Chapter7.DirectImageSheaves

/-!
The module on direct images of sheaves alone gives its public names. The preimage of open subsets
unfolds, and the values of a direct image of sheaves with values in an arbitrary quasicategory are
found without further imports.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``fullSubcategoryPre_vertex, ``fullSubcategoryPre_evalAtVertex_assoc,
    ``isSheaf_comp_preimageOpens, ``sheafDirectImage_ι_assoc, ``sheafDirectImage_id,
    ``isCofinal_preimageNeighborhoods, ``exists_isColimitDiagram_preimageNeighborhoods]

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (p : C(X, Y)) (q : C(Y, Z)) (C : SSet.{u}) [C.Quasicategory]

-- The value of an iterated direct image at `W` is the value at the iterated preimage.
example (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) (W : Opens Z) :
    sheafValue ((sheafDirectImage p C ≫ sheafDirectImage q C).app (op ⦋0⦌) F) W =
      sheafValue F ⟨p ⁻¹' (q ⁻¹' W), (W.2.preimage q.continuous).preimage p.continuous⟩ := by
  rw [← sheafDirectImage_comp, sheafValue_sheafDirectImage]
  rfl
