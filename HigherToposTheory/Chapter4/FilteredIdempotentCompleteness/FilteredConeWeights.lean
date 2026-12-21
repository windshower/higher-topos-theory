module

public import HigherToposTheory.Chapter1.CoherentPosetHom
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Order.WithBot
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {P : Type u} [PartialOrder P]

/-- Collapse the extra tip of a bounded poset to its existing upper bound. -/
@[expose] def collapseBoundedTip (p : P) : WithTop (Set.Iic p) →o Set.Iic p where
  toFun := fun t ↦ t.untopD ⟨p, le_rfl⟩
  monotone' := by
    intro s t h
    cases s <;> cases t <;> simp_all [WithTop.untopD]
    rename_i a
    exact a.property

@[expose] def boundedTipIncl (p : P) : Set.Iic p →o WithTop (Set.Iic p) :=
  ⟨fun x ↦ ↑x, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩

/-- The underlying cone weight action at the maximum appends the terminal
edge from the bound to the new tip. -/
@[expose] def appendBoundedTip {p : P} (a : Set.Iic p) :
    EndpointChain a ⟨p, le_rfl⟩ →o EndpointChain (↑a : WithTop (Set.Iic p)) ⊤ where
  toFun := fun s ↦ (s.map (boundedTipIncl p)).comp (edge le_top)
  monotone' := fun _ _ h ↦ comp_mono (map_mono _ h) le_rfl

private theorem appendCollapse_le {p : P} (a : Set.Iic p)
    (s : EndpointChain (↑a : WithTop (Set.Iic p)) ⊤) :
    s ≤ appendBoundedTip a (s.map (collapseBoundedTip p)) := by
  apply (le_iff _ _).2
  intro x hx
  change x ∈ (((s.map (collapseBoundedTip p)).map (boundedTipIncl p)).comp (edge le_top)).chain.finset
  rw [mem_comp, mem_edge]
  cases x with
  | top => exact Or.inr (Or.inr rfl)
  | coe x =>
    exact Or.inl ((mem_map _ _ _).2 ⟨x, (mem_map _ _ _).2 ⟨↑x, hx, rfl⟩, rfl⟩)

/-- The identity and insertion of the bound on the bounded cone weight
are related by an order-natural transformation. -/
def boundedTipInsertion {p : P} (a : Set.Iic p) :
    (OrderHom.id : EndpointChain (↑a : WithTop (Set.Iic p)) ⊤ →o _).monotone.functor ⟶
      ((appendBoundedTip a).comp
        (mapOrderHom (collapseBoundedTip p) (↑a) ⊤)).monotone.functor where
  app s := homOfLE (appendCollapse_le a s)
  naturality _ _ _ := Subsingleton.elim _ _

/-- The contraction commutes with the right cone-weight action by union. -/
theorem boundedTipInsertion_comp {p : P} (a b : Set.Iic p)
    (s : EndpointChain (↑a : WithTop (Set.Iic p)) (↑b : WithTop (Set.Iic p)))
    (t : EndpointChain (↑b : WithTop (Set.Iic p)) ⊤) :
    appendBoundedTip a ((s.comp t).map (collapseBoundedTip p)) =
      s.comp (appendBoundedTip b (t.map (collapseBoundedTip p))) := by
  have h : (s.map (collapseBoundedTip p)).map (boundedTipIncl p) = s := by
    rw [map_map]
    ext z
    rw [mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      cases x with
      | top => exact ((by simpa using (s.bounds hx).2) : False).elim
      | coe x => exact hx
    · intro hz
      refine ⟨z, hz, ?_⟩
      cases z with
      | top => exact ((by simpa using (s.bounds hz).2) : False).elim
      | coe z => rfl
  change (((s.comp t).map (collapseBoundedTip p)).map (boundedTipIncl p)).comp
      (edge le_top) =
    s.comp ((((t.map (collapseBoundedTip p)).map (boundedTipIncl p))).comp (edge le_top))
  rw [map_comp, map_comp, h]
  exact comp_assoc s _ _

set_option backward.isDefEq.respectTransparency false in
/-- An order-preserving map sends flags to their direct images. -/
@[expose] def flagMap {Q : Type u} [PartialOrder Q] (f : P →o Q) :
    flagCategory P ⟶ flagCategory Q where
  obj a := ⟨f a.val⟩
  map a b := nerveMap (mapOrderHom f a.val b.val).monotone.functor
  map_id a := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    apply nerve.ext_of_isThin
    funext k
    exact map_single f a.val
  map_comp a b c := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro uv
    apply nerve.ext_of_isThin
    funext k
    exact map_comp f (uv.1.obj k) (uv.2.obj k)

/-- In the opposite flag category, marked presheaves encode forward
transport along the original order. -/
abbrev oppositeFlags (P : Type u) [PartialOrder P] : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (Point P)ᵒᵖ

/-- Map opposite flags by taking direct images in the unreversed chains. -/
def oppositeFlagMap {Q : Type u} [PartialOrder Q] (f : P →o Q) :
    oppositeFlags P ⟶ oppositeFlags Q :=
  HigherToposTheory.enrichedOppositeFunctor (flagMap f)

/-- Add the tip to the flag index. -/
def coneFlagInclusion (P : Type u) [PartialOrder P] :
    oppositeFlags P ⟶ oppositeFlags (WithTop P) :=
  oppositeFlagMap (⟨fun x ↦ ↑x, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩ : P →o WithTop P)

variable [CategoryTheory.IsFiltered P]

/-- A finite family of flags to the extra tip is supported below a common
stage. The extra tip itself is omitted when bounding the support. -/
theorem exists_bound_for_coneFlags {I : Type u} [Finite I] {n : ℕ}
    (a : I → P) (s : ∀ i, nerve (EndpointChain (↑(a i) : WithTop P) ⊤) _⦋n⦌) :
    ∃ p : P, ∀ i (k : Fin (n + 1)) (x : P),
      (x : WithTop P) ∈ ((s i).obj k).chain.finset → x ≤ p := by
  classical
  let := Fintype.ofFinite I
  let T : Finset (WithTop P) := Finset.univ.biUnion fun i : I ↦ Finset.univ.biUnion
    fun k : Fin (n + 1) ↦ ((s i).obj k).chain.finset
  let O : Finset P := (T.erase ⊤).image (fun x ↦ x.untopD (IsFiltered.nonempty.some : P))
  let H : Finset (Σ' (X Y : P) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) := ∅
  refine ⟨IsFiltered.sup O H, fun i k x hx ↦ leOfHom (IsFiltered.toSup O H ?_)⟩
  apply Finset.mem_image.2
  refine ⟨↑x, Finset.mem_erase.2 ⟨WithTop.coe_ne_top, ?_⟩, rfl⟩
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2
    ⟨k, Finset.mem_univ _, hx⟩⟩

end

end HigherToposTheory.EndpointChain
