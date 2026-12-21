module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.GlobalFilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.GlobalFilteredConeCoend
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedSmallUniverse
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
public import Mathlib.Logic.Small.Set

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {P : Type (u + 1)} [PartialOrder P] [Small.{u} P]

private instance smallPoint : Small.{u} (Point P) :=
  small_of_injective (f := Point.val) fun _ _ h ↦ congrArg Point.mk h

private instance smallWithTop : Small.{u} (WithTop P) :=
  small_of_injective (WithTop.map_injective (equivShrink.{u} P).injective)

private instance smallFlagSupport : Small.{u} (Finset P) :=
  small_of_injective (Finset.map_injective (equivShrink.{u} P).toEmbedding)

private instance smallEndpointChain (a b : P) : Small.{u} (EndpointChain a b) :=
  small_of_injective (f := fun s : EndpointChain a b ↦ s.chain.finset) fun _ _ h ↦
    EndpointChain.ext fun x ↦ Iff.of_eq (congrArg (x ∈ ·) h)

private instance smallFlagSimplex (a b : P) (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((nerve (EndpointChain a b)).obj n) :=
  small_of_injective
    (f := fun s : (nerve (EndpointChain a b)).obj n ↦ s.obj)
    (fun _ _ h ↦ nerve.ext_of_isThin h)

private instance smallOppositeFlags : Small.{u} (oppositeFlags P) :=
  small_of_injective (f := fun x : oppositeFlags P ↦ x.unop) Opposite.unop_injective

open SimplicialPresheafDiagram in
/-- The actual marked coend at the added tip is degreewise small if the
index and all its original marked values are degreewise small. -/
theorem small_globalMarkedConeCoend
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P))
    (hF : ∀ x, FunctorToTypes.Small.{u} (F.value x).obj) :
    FunctorToTypes.Small.{u} (globalMarkedConeCoend P F).obj := by
  intro n
  let : ∀ x : oppositeFlags P,
      Small.{u} (H (coneTip P) ((coneFlagInclusion P).obj x) n × (F.value x).obj.obj n) :=
    fun x ↦ by
      let : Small.{u} ((F.value x).obj.obj n) := hF x n
      have : Small.{u} (H (coneTip P) ((coneFlagInclusion P).obj x) n) := by
        change Small.{u} ((nerve (EndpointChain (↑x.unop.val : WithTop P) ⊤)).obj n)
        infer_instance
      exact inferInstance
  change Small.{u} (Coend (coneFlagInclusion P) F.diagram.presheaf (coneTip P) n)
  let : Small.{u} (Generator (coneFlagInclusion P) F.diagram.presheaf (coneTip P) n) := by
    change Small.{u} (Σ x : oppositeFlags P,
      H (coneTip P) ((coneFlagInclusion P).obj x) n × (F.value x).obj.obj n)
    exact inferInstance
  exact small_quot _

end

end HigherToposTheory.EndpointChain
