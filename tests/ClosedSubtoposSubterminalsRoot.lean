module

import HigherToposTheory

/-!
The nerve of the powerset of `Bool` gives a finite-limit fixture. We close
off the singleton `{false}` and follow the strict comparison from that
singleton to the whole set through the public order isomorphism.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.ClosedComplementLocality
open scoped Simplicial

noncomputable section

private abbrev C := nerve (Set Bool)

private def vertex (s : Set Bool) : C _⦋0⦌ := nerveEquiv.symm s

private theorem subterminal (s : Set Bool) : IsTruncatedObject (-1) (vertex s) := by
  intro Z
  let := rightMappingSpace_kanComplex Z (vertex s)
  apply (isHomotopyTruncated_iff_exists_simplex_extension (-1)).2
  intro m hm
  exact (isNCategory_zero_nerve (Set Bool)).rightMappingSpace_boundary_surjective _ _ m (by omega)

private theorem finiteLimits : AdmitsFiniteColimits C.op := by
  apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
  intro K _ p
  let s := sInf (Set.range (posetNerveEval p))
  let a : (Δ[0] : SSet) ⟶ C := SSet.const (vertex s)
  let legs : { legs : ((Δ[0] : SSet) ⟶ C) × (K ⟶ C) //
      ∀ x y, posetNerveEval legs.1 x ≤ posetNerveEval legs.2 y } :=
    ⟨(a, p), fun _ y ↦ show s ≤ posetNerveEval p y from sInf_le ⟨y, rfl⟩⟩
  let q := (nervePosetJoinHomEquiv Δ[0] K (Set Bool)).symm legs
  have hbase : simplicialJoinInr Δ[0] K ≫ q = p := nervePosetJoinHomEquiv_symm_inr legs
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hbase⟩
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  rw [hc, isLimitDiagram_nerve_iff, hbase]
  have ha : leftConeApex q = s := by
    change posetNerveEval (simplicialJoinInl Δ[0] K ≫ q) (stdSimplex.obj₀Equiv.symm 0) = s
    rw [nervePosetJoinHomEquiv_symm_inl legs]
    exact nerveEquiv.apply_symm_apply s
  rw [ha]
  exact isGLB_sInf _

private def supported (s : Set Bool) : SubterminalVertices C := ⟨vertex s, subterminal s⟩

private def cut : SubterminalVertices C := supported {false}

private theorem arrows_iff (s t : Set Bool) :
    Nonempty (HomotopyCategory.mk (vertex s) ⟶ HomotopyCategory.mk (vertex t)) ↔ s ⊆ t := by
  rw [nonempty_homotopyHom_iff_nonempty_edge]
  constructor
  · rintro ⟨e⟩
    have h := leOfHom (nerve.homEquiv e)
    simpa only [vertex, Equiv.apply_symm_apply] using h
  · intro h
    exact ⟨nerve.edgeMk (homOfLE h)⟩

private def above (s : Set Bool) (hs : {false} ⊆ s) :
    SubterminalVertices (closedComplement cut.val : SSet) :=
  let localVertex : (closedComplement cut.val : SSet) _⦋0⦌ :=
    ⟨vertex s, (mem_closedComplement_iff _ _).2
      ((isTrivialOn_iff_of_subterminal (subterminal s)).2 ((arrows_iff {false} s).2 hs))⟩
  ⟨localVertex, (isSubterminal_closedComplement_iff _ finiteLimits localVertex).2 (subterminal s)⟩

private def low := above {false} (by intro x hx; exact hx)
private def high := above Set.univ (Set.subset_univ _)

example :
    (closedComplementSubterminalOrderIso cut finiteLimits (subterminalClass low)).val =
      subterminalClass cut ∧
    (closedComplementSubterminalOrderIso cut finiteLimits (subterminalClass high)).val =
      subterminalClass (supported Set.univ) ∧
    subterminalClass low < subterminalClass high := by
  constructor
  · exact closedComplementSubterminalOrderIso_apply cut finiteLimits low
  constructor
  · exact closedComplementSubterminalOrderIso_apply cut finiteLimits high
  · apply (closedComplementSubterminalOrderIso cut finiteLimits).lt_iff_lt.1
    change (closedComplementSubterminalOrderIso cut finiteLimits (subterminalClass low)).val <
      (closedComplementSubterminalOrderIso cut finiteLimits (subterminalClass high)).val
    rw [closedComplementSubterminalOrderIso_apply, closedComplementSubterminalOrderIso_apply]
    change subterminalClass cut < subterminalClass (supported Set.univ)
    rw [lt_iff_le_not_ge, subterminalClass_le_iff, subterminalClass_le_iff]
    exact ⟨(arrows_iff _ _).2 (Set.subset_univ _),
      fun h ↦ by simpa using (arrows_iff _ _).1 h (show true ∈ (Set.univ : Set Bool) from trivial)⟩

example : ¬ IsTrivialOn cut.val (vertex ∅) := by
  intro h
  have hm := (isTrivialOn_iff_of_subterminal (subterminal ∅)).1 h
  exact (arrows_iff _ _).1 hm (show false ∈ ({false} : Set Bool) from rfl)

private def movingLeg : C.Edge cut.val (vertex Set.univ) :=
  nerve.edgeMk (homOfLE (Set.subset_univ ({false} : Set Bool)))

/-- The actual edge from the cutoff to the full set is the second leg of
the product cone supplied by locality. -/
example : IsLimitDiagram (originalProductCone movingLeg) ∧
    pairLeg true ≫ originalProductCone movingLeg = SSet.yonedaEquiv.symm movingLeg.edge := by
  have h := (mem_closedComplement_iff cut.val _).1 high.val.property
  obtain ⟨g, hg⟩ := isTrivialOn_iff_exists_originalProductCone.1 h
  have he : g = movingLeg := nerve.homEquiv.injective (Subsingleton.elim _ _)
  exact ⟨he ▸ hg, originalProductCone_leg1 movingLeg⟩
