module

import HigherToposTheory

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

example : List Lean.Name :=
  [``IsQuasicategoryLeftAdjoint.areHomotopic_rightAdjoint, ``leftAdjointPoint,
    ``leftAdjointPoint_functor, ``RightAdjointSpace, ``RightAdjointSpace.rightProjection,
    ``RightAdjointSpace.functor,
    ``RightAdjointSpace.isQuasicategoryLeftAdjoint_functor,
    ``RightAdjointSpace.exists_functor_eq_iff, ``trivialKanFibrations_rightAdjointSpace,
    ``kanComplex_rightAdjointSpace, ``isWeaklyContractible_rightAdjointSpace]

universe u

variable {C D : SSet.{u}} [C.Quasicategory] {f : C ⟶ D}
  (hf : ∃ g, IsQuasicategoryLeftAdjoint f g)

/-- Through the root import, the space of right adjoints is the fibre of the
left endpoint projection over the vertex of `f`. -/
example : RightAdjointSpace f hf = pullback (leftEndpoint C D) (leftAdjointPoint hf) := rfl

/-- Each vertex of the space is a paired family whose unit is universal. -/
example (v : (RightAdjointSpace f hf) _⦋0⦌) :
    ((pullback.fst (leftEndpoint C D) (leftAdjointPoint hf)).app _ v).val.IsPointwiseUnit :=
  ((pullback.fst (leftEndpoint C D) (leftAdjointPoint hf)).app _ v).property
