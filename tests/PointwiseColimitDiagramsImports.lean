module

import HigherToposTheory.Chapter5.PointwiseColimitDiagrams

/-!
The module on pointwise colimits alone gives its public names, and its main theorem applies to
diagrams of any shape, for example the empty one.
-/

open CategoryTheory HigherToposTheory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``isColimitDiagram_productRightCones, ``isColimitDiagram_comp_of_base_eq]

variable {A K C : SSet.{u}} [C.Quasicategory]

-- The initial functor preserves all colimits: it is the pointwise colimit of the empty diagram.
example [∀ n, IsEmpty (K.obj n)] (q : simplicialRightCone K ⟶ (ihom A).obj C)
    (hq : ∀ x, IsColimitDiagram (q ≫ evalAtVertex x C)) {L : SSet.{u}}
    (c : simplicialRightCone L ⟶ A) :
    IsColimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm (colimitConeApex q)) :=
  isColimitDiagram_comp_of_pointwise c q (fun _ ↦ hq _) fun k ↦ isEmptyElim k
