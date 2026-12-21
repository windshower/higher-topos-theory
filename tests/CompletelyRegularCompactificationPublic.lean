module

import HigherToposTheory

open HigherToposTheory.CompletelyRegularCompactification

universe u

example : List Lean.Name :=
  [``IsCompletelyRegular, ``isCompletelyRegular_iff_t35Space,
    ``isCompletelyRegular_iff_homeomorphic_to_compactHausdorff_subspace,
    ``stoneCechRangeHomeomorph_apply_coe]

example {X : Type u} [TopologicalSpace X] [T35Space X] (x : X) :
    (stoneCechRangeHomeomorph x : StoneCech X) = stoneCechUnit x :=
  stoneCechRangeHomeomorph_apply_coe x
