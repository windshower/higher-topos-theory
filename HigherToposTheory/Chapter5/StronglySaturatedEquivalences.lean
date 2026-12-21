module

public import HigherToposTheory.Chapter5.StronglySaturatedUndercategories

import HigherToposTheory.Chapter4.RelativeColimits
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import HigherToposTheory.Chapter4.StrongRetractionColimit
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Equivalences, homotopies and retracts in a strongly saturated class

[HTT Remark 5.5.4.6 and Example 5.5.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=495).

The empty colimit puts the identity of an initial object in the class, and pushouts give all
other identities. An equivalence `f : x → y` is then the apex of a cone on the single arrow
`𝟙 x`, whose two components are equivalences.

A retract is the colimit of an idempotent diagram on the larger arrow, as in HTT Proposition
4.4.5.12. Homotopic arrows are isomorphic, hence retracts of each other, in the homotopy
category of the arrow quasicategory. These two clauses need no colimits in `C`.

The equivalences themselves are the arrows that every representable inverts, so they form the
smallest strongly saturated class.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u w

/-- An ∞-category that admits small colimits has an initial object. -/
theorem hasInitialObject_of_admitsSmallColimits {C : SSet.{u}}
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) : HasInitialObject C := by
  let : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) := LocalEquivalences.smallInitial
  obtain ⟨r, _, hr⟩ := hC (initial.to C)
  exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) r).1 hr⟩

/-- An equivalence exhibits its target as the colimit of the one-vertex diagram on its source. -/
theorem isColimitDiagram_pointCone_of_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    IsColimitDiagram ((simplicialJoinStdIso 0 0).hom ≫ f) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  apply (isRelativeColimitDiagram_terminal_iff _).1
  apply (isRelativeColimitDiagram_pointCone_iff_isCocartesianEdge (terminal.from C) _).2
  rw [Iso.inv_hom_id_assoc]
  let F := SSet.opFunctor.map (terminal.from C)
  have hF : Limits.IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u})) :=
    (terminalIsTerminal (C := SSet.{u})).isTerminalObj SSet.opEquivalence.functor
  have h := (isCartesianEdge_iff_isIso_homMk_of_isTerminal F hF _).2
    ((isEquivalenceEdge_op_iff (f := f)).2 hf)
  rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at h

/-- The square with top and left sides constant at `x` and the other two sides `f : x → y`,
read as an edge of the arrow quasicategory from the identity of `x` to `f`. -/
private theorem exists_square_from_identity {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    ∃ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      edgeOfArrowVertex (edgeSource α) = SSet.const (edgeSource f) ∧
      edgeOfArrowVertex (edgeTarget α) = f ∧
      α ≫ arrowEndpoint C 0 = SSet.const (edgeSource f) ∧ α ≫ arrowEndpoint C 1 = f := by
  let τ := stdSimplex.σ (0 : Fin 2) ≫ f
  have hτ := degeneracy_zero_edges f
  refine ⟨curry (SimplicialSquareGluing.glue τ τ rfl), ?_, ?_, ?_, ?_⟩
  · exact (LocalEquivalences.edgeAt_curry _ _).trans
      ((SimplicialSquareGluing.horizontal0_glue τ τ rfl).trans hτ.1)
  · exact (LocalEquivalences.edgeAt_curry _ _).trans
      ((SimplicialSquareGluing.horizontal1_glue τ τ rfl).trans hτ.2)
  · rw [curry_arrowEndpoint]
    exact (SimplicialSquareGluing.vertical0_glue τ τ rfl).trans hτ.1
  · rw [curry_arrowEndpoint]
    exact (SimplicialSquareGluing.vertical1_glue τ τ rfl).trans hτ.2

private theorem smallIdem : FunctorToTypes.Small.{w} Idem.{u} := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    refine small_of_injective.{w} (β := Fin (n + 1) → Fin (n + 1) → Option WalkingIdempotentEnd)
      (f := fun x : ComposableArrows WalkingIdempotent.{u} n ↦ fun i j ↦
        if h : i ≤ j then some (x.map (homOfLE h) : ULift.{u} WalkingIdempotentEnd).down
          else none) ?_
    intro x y h
    refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) fun i j k ↦ heq_of_eq ?_
    have h' := congrFun (congrFun h i) j
    simp only [dite_eq_left (leOfHom k)] at h'
    exact ULift.ext (Option.some_injective _ h')

namespace LocalEquivalences

/-- A strongly saturated class contains every equivalence as soon as the ∞-category has an
initial object. -/
theorem IsStronglySaturated.mem_of_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u, w} S)
    (hC : HasInitialObject C) {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    f ∈ S := by
  obtain ⟨α, hs, ht, h₀, h₁⟩ := exists_square_from_identity f
  let e := simplicialJoinStdIso.{u} 0 0
  let q : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := e.hom ≫ α
  have hq : IsColimitDiagram q := by
    apply colimit_of_arrowEndpoints
    intro i
    change IsColimitDiagram ((e.hom ≫ α) ≫ arrowEndpoint C i)
    rw [Category.assoc]
    apply isColimitDiagram_pointCone_of_isEquivalenceEdge
    fin_cases i
    · exact h₀ ▸ isEquivalenceEdge_const _
    · exact h₁ ▸ hf
  have hBase : simplicialRightConeDiagram.app (Δ[0] : SSet.{u}) ≫ q =
      SSet.const (edgeSource α) := by
    change simplicialJoinInl Δ[0] Δ[0] ≫ e.hom ≫ α = _
    rw [← Category.assoc, simplicialJoinInl_joinStdIso00]
    exact delta_one_comp_eq_const_edgeSource α
  have hApex : simplicialRightConePoint.app (Δ[0] : SSet.{u}) ≫ q =
      SSet.const (edgeTarget α) := by
    change simplicialJoinInr Δ[0] Δ[0] ≫ e.hom ≫ α = _
    rw [← Category.assoc, simplicialJoinInr_joinStdIso00]
    exact delta_zero_comp_eq_const_edgeTarget α
  have h := hS.colimit (smallStdSimplex 0) hq (fun x ↦ by
    rw [hBase]
    change edgeOfArrowVertex (edgeSource α) ∈ S
    rw [hs]
    exact identity_mem hS hC _)
  rwa [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp, hApex, SSet.yonedaEquiv_const, ht] at h

/-- A strongly saturated class is closed under retracts in the homotopy category of the arrow
quasicategory. Only closure under small colimits is used. -/
theorem IsStronglySaturated.mem_of_isEdgeRetract {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u, w} S)
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (h : IsEdgeRetract f g) (hg : g ∈ S) : f ∈ S := by
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  let : A.Quasicategory := quasicategory_ihom _ C
  obtain ⟨R⟩ := h
  obtain ⟨r, hy, hx, -, -⟩ := exists_weakRetractionDiagram_of_retract R
  obtain ⟨s, hs⟩ := exists_strongRetractionDiagram_extending r
  have hr (v : WalkingRetract) (hv : nerveVertex v ∈ Ret.{u}.obj (op ⦋0⦌)) :
      s.app (op ⦋0⦌) (nerveVertex v) = r.app (op ⦋0⦌) ⟨nerveVertex v, hv⟩ := by
    rw [← hs]
    rfl
  have hBase (z : Idem.{u} _⦋0⦌) :
      (simplicialRightConeDiagram.app Idem ≫ strongRetractionCone ≫ s).app (op ⦋0⦌) z =
        arrowVertex g := by
    obtain rfl : z = nerveVertex (SingleObj.star (ULift.{u} WalkingIdempotentEnd)) :=
      ComposableArrows.ext₀ (Subsingleton.elim _ _)
    change (simplicialJoinInl Idem Δ[0] ≫
      strongRetractionCone ≫ s).app (op ⦋0⦌) _ = _
    rw [strongRetractionCone_inl_assoc]
    exact (hr _ nerveVertex_X_mem_ret).trans hx
  have hApex : simplicialRightConePoint.app Idem ≫ strongRetractionCone ≫ s =
      SSet.const (arrowVertex f) := by
    change simplicialJoinInr Idem Δ[0] ≫
      strongRetractionCone ≫ s = _
    rw [strongRetractionCone_inr_assoc, SSet.const_comp]
    exact congrArg SSet.const ((hr _ nerveVertex_Y_mem_ret).trans hy)
  have h := hS.colimit (K := Idem) (q := strongRetractionCone ≫ s) smallIdem
    (isColimitDiagram_strongRetractionCone s) (fun z ↦ by
      rwa [hBase, edgeOfArrowVertex_arrowVertex])
  rwa [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp, hApex, SSet.yonedaEquiv_const,
    edgeOfArrowVertex_arrowVertex] at h

/-- Two homotopic arrows with the same endpoints belong to a strongly saturated class together.
They are isomorphic in the homotopy category of the arrow quasicategory. -/
theorem IsStronglySaturated.mem_iff_of_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u, w} S)
    {x y : C _⦋0⦌} {f g : SSet.Edge x y} (h : HomotopyCategory.homMk f = HomotopyCategory.homMk g) :
    SSet.yonedaEquiv.symm f.edge ∈ S ↔ SSet.yonedaEquiv.symm g.edge ∈ S := by
  have hv (e : SSet.Edge x y) :
      arrowVertexOfEdge e = arrowVertex (SSet.yonedaEquiv.symm e.edge) := by
    rw [arrowVertexOfEdge_eq]
    rfl
  obtain ⟨j, -, -⟩ := (homMk_eq_iff_exists_arrowIso_over_id f g).1 h
  rw [hv f, hv g] at j
  exact ⟨hS.mem_of_isEdgeRetract ⟨Retract.ofIso j.symm⟩, hS.mem_of_isEdgeRetract ⟨Retract.ofIso j⟩⟩

/-- **HTT Example 5.5.4.9.** In an ∞-category with small colimits, the equivalences form the
smallest strongly saturated class. -/
theorem isLeast_isStronglySaturated_equivalences {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) :
    IsLeast {S | IsStronglySaturated.{u, w} (C := C) S}
      {f | IsEquivalenceEdge f} := by
  have hInit := hasInitialObject_of_admitsSmallColimits hC
  have h : IsStronglySaturated.{u, w} {f | IsLocalEquivalence (C := C) ∅ f} :=
    isStronglySaturated_isLocalEquivalence (fun K hK p ↦ let := hK; hC p) ∅
  have he : {f | IsLocalEquivalence (C := C) ∅ f} = {f | IsEquivalenceEdge f} :=
    Set.Subset.antisymm (fun _ hf ↦ isEquivalenceEdge_of_isLocalEquivalence_empty hf)
      (fun _ hf ↦ h.mem_of_isEquivalenceEdge hInit hf)
  exact ⟨he ▸ h, fun _ hS _ hf ↦ hS.mem_of_isEquivalenceEdge hInit hf⟩

end LocalEquivalences

end HigherToposTheory
