module

public import HigherToposTheory

/-! The marked straightening notation of HTT §3.2.1 is available from the Book root. The
identity-base functors and their adjunction unfold to the general marked constructions, and
the translated-edge marking of a straightened value unfolds through the root import. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

public section

universe u

noncomputable section

variable (S : SSet.{u})

example :
    markedStraightening S = coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S)) :=
  rfl

example : markedUnstraightening S =
    coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S)) :=
  rfl

example : markedStraighteningAdjunction S =
    coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj S)) :=
  rfl

example (M : MarkedSSetOver S) (x : coherentRealization.obj S) (e : (Δ[1] : SSet.{u}) ⟶
    (coherentStraighteningPresheaf M.hom.hom (𝟙 (coherentRealization.obj S))).value x)
    (he : e ∈ straighteningTranslatedEdges M.left M.hom.hom (𝟙 (coherentRealization.obj S)) x) :
    e ∈ ((markedStraightening S).obj M).marked x :=
  he

example : List Lean.Name :=
  [``SimplicialPresheaf.yonedaEquiv_translateSimplex, ``straighteningEdgeTargetLabel,
    ``straighteningEdgeMorphism, ``straighteningEdgeMorphism_eq,
    ``straighteningEdgeMorphism_source_label, ``straighteningEdgeMorphism_target_label,
    ``straighteningJoinedEdge_obj_middle, ``straighteningJoinedTriangle_first,
    ``straighteningJoinedTriangle_second, ``straighteningJoinedTriangle_direct,
    ``straighteningJoinedEdge_source_eq_joinedVertex, ``straighteningJoinedEdge_target_eq_translate,
    ``coherentMarkedStraightening_diagram,
    ``coherentMarkedStraightening_marked, ``straighteningTranslatedEdges_isLeast]
