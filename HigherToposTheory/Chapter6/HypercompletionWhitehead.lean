module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.SliceConnectivity

import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# The Whitehead characterization of hypercompleteness

[HTT §6.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=687), printed p. 669,
immediately before Remark 6.5.2.11. The full subcategory of local objects equals the
ambient quasicategory exactly when its original ∞-connective edges are equivalences.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open LocalEquivalences

/-- The ∞-connectivity test on the edge represented by the supplied simplex. -/
def infinityConnectiveEdges (C : SSet.{u}) : Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  {f | IsNConnective (⊤ : WithBot (WithTop ℕ)) (Edge.mk' (SSet.yonedaEquiv f))}

/-- The full subcomplex specified by the source definition of hypercompletion. -/
def hypercompletion (C : SSet.{u}) : C.Subcomplex :=
  fullSubcategory C (fun x => IsLocal (infinityConnectiveEdges C) (HomotopyCategory.objEquiv x))

/-- The inclusion of the source full subcomplex. -/
abbrev hypercompletionInclusion (C : SSet.{u}) : (hypercompletion C).toSSet ⟶ C :=
  (hypercompletion C).ι

@[simp] theorem mem_hypercompletion_vertex_iff {C : SSet.{u}} (x : C _⦋0⦌) :
    x ∈ (hypercompletion C).obj (op ⦋0⦌) ↔ IsLocal (infinityConnectiveEdges C) x :=
  mem_fullSubcategory_obj_zero _ x

/-- Each original mapping-space test in the hypercompletion uses reverse transport
along exactly the given ∞-connective edge. -/
theorem mem_hypercompletion_vertex_iff_nativePrecomposition {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    x ∈ (hypercompletion C).obj (op ⦋0⦌) ↔
      ∀ f ∈ infinityConnectiveEdges C, IsIso (nativePrecomposition x f) :=
  (mem_hypercompletion_vertex_iff x).trans (isLocal_iff_nativePrecomposition _ x)

private theorem isEquivalenceEdge_representedEdge_of_isEquivalenceEdge {C : SSet.{u}}
    [C.Quasicategory] (z : C _⦋0⦌) {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge (representedEdge z f) := by
  let : C.op.Quasicategory := quasicategory_op
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  let e := uliftStdMapEquiv.{u, u + 1} ⦋1⦌ C.op (edgeOp f)
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have ho := isEquivalenceEdge_op_iff.2 hf
  have hc := (edge_mem_equivalenceCore_iff_isIso_homMk _).2 ho
  have hu : (ULift.up (SSet.yonedaEquiv (edgeOp f)) : (L.obj C.op) _⦋1⦌) ∈
      (equivalenceCore (L.obj C.op)).obj (op ⦋1⦌) :=
    (mem_equivalenceCore_uliftFunctor_iff _).2 hc
  let : IsIso (HomotopyCategory.homMk a) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk a).1 hu
  change IsEquivalenceEdge (e ≫ representedBy z)
  let b := Edge.mk' (SSet.yonedaEquiv (e ≫ representedBy z))
  have he : (a.map (representedBy z)).edge = b.edge := by
    exact (SSet.yonedaEquiv_comp e (representedBy z)).symm
  apply isIso_homMk_of_edge_eq (a.map (representedBy z)) b he
  rw [← SSet.mapHomotopyCategory_map_homMk]
  exact (SSet.mapHomotopyCategory (representedBy z)).map_isIso (HomotopyCategory.homMk a)

/-- The actual hypercompletion is all of `C` exactly when Whitehead's criterion
holds for every original ∞-connective morphism. -/
theorem hypercompletion_eq_top_iff {C : SSet.{u}} [C.Quasicategory] :
    hypercompletion C = ⊤ ↔ ∀ f ∈ infinityConnectiveEdges C, IsEquivalenceEdge f := by
  constructor
  · intro h f hf
    apply isEquivalenceEdge_of_isLocalEquivalence_empty
    unfold IsLocalEquivalence
    intro z _
    have hz : z ∈ (hypercompletion C).obj (op ⦋0⦌) := h.symm ▸ Set.mem_univ _
    exact (mem_hypercompletion_vertex_iff z).1 hz f hf
  · intro h
    apply le_antisymm le_top
    intro d x _ v
    unfold IsLocal
    intro f hf
    exact isEquivalenceEdge_representedEdge_of_isEquivalenceEdge _ (h f hf)

/-- Whitehead's criterion also characterizes invertibility of the actual
hypercompletion inclusion. -/
theorem isIso_hypercompletionInclusion_iff {C : SSet.{u}} [C.Quasicategory] :
    IsIso (hypercompletionInclusion C) ↔
      ∀ f ∈ infinityConnectiveEdges C, IsEquivalenceEdge f := by
  rw [← hypercompletion_eq_top_iff]
  constructor
  · intro h
    have hr := SSet.Subcomplex.range_eq_top (hypercompletionInclusion C)
    exact (Subfunctor.range_ι (hypercompletion C)).symm.trans hr
  · intro h
    change IsIso (SSet.Subcomplex.ι (hypercompletion C))
    rw [h]
    exact inferInstanceAs (IsIso (SSet.Subcomplex.topIso C).hom)

end HigherToposTheory
