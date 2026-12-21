module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter7.ClosedComplementLocality
public import Mathlib.Order.Antisymmetrization
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Subterminal objects of a closed complement

[HTT Proposition 7.3.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=778).
The closed complement of `U` is the full subcategory on objects `V` for
which every source admitting a map to `U` has contractible mapping space
into `V`. The inclusion sends subterminal classes to the upper interval
above `U` and induces an order isomorphism onto that interval.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (IsFinal IsInitial)

universe u w

namespace HigherToposTheory

/-- The original edge and left mapping-space criterion of HTT Lemma 7.3.2.4(2). -/
def IsTrivialOn {C : SSet.{u}} (U V : C _⦋0⦌) : Prop :=
  ∀ Z : C _⦋0⦌, Nonempty (C.Edge Z U) →
    IsWeaklyContractible (LeanFormalizations.Quasicategories.leftMappingSpace Z V)

/-- The literal full subcategory on objects trivial on `U`. -/
@[expose] def closedComplement {C : SSet.{u}} (U : C _⦋0⦌) : C.Subcomplex :=
  fullSubcategory C fun V ↦ IsTrivialOn U (HomotopyCategory.objEquiv V)

theorem mem_closedComplement_iff {C : SSet.{u}} (U V : C _⦋0⦌) :
    V ∈ (closedComplement U).obj (Opposite.op ⦋0⦌) ↔ IsTrivialOn U V :=
  mem_fullSubcategory_obj_zero _ V

/-- The full subcategory used in 7.3.2.7 consists of the objects local for
the original strongly saturated class away from `U`. -/
theorem mem_closedComplement_iff_isLocal_awayClass {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → ∀ (p : K ⟶ C),
      ∃ q : simplicialRightCone K ⟶ C,
        simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    {i : C _⦋0⦌} (hi : IsInitial C i) (U V : C _⦋0⦌) :
    V ∈ (closedComplement U).obj (Opposite.op ⦋0⦌) ↔
      LocalEquivalences.IsLocal (ClosedComplementLocality.awayClass.{u,w} i U) V :=
  (mem_closedComplement_iff U V).trans
    (ClosedComplementLocality.isLocal_awayClass_iff_contractible hC hi U V).symm

instance {C : SSet.{u}} [C.Quasicategory] (U : C _⦋0⦌) :
    (closedComplement U : SSet.{u}).Quasicategory := by
  unfold closedComplement
  infer_instance

noncomputable section

private theorem subterminalHom_subsingleton {C : SSet.{u}} [C.Quasicategory]
    {V : C _⦋0⦌} (hV : IsTruncatedObject (-1) V) (Z : C _⦋0⦌) :
    Subsingleton (HomotopyCategory.mk Z ⟶ HomotopyCategory.mk V) := by
  open LeanFormalizations.Quasicategories in
  have h := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-1) Z V).1 (hV Z)
  have h₀ := h.1 (by decide)
  open LeanFormalizations.Quasicategories in
  exact ((cylinderMappingFiberComponentsEquiv Z V).symm.trans
    (realizationComponentEquiv (cylinderMappingFiber Z V))).subsingleton_congr.mpr h₀

/-- Existence of a morphism can be tested in the homotopy category or on
actual edges of the original quasicategory. -/
theorem nonempty_homotopyHom_iff_nonempty_edge {C : SSet.{u}} [C.Quasicategory]
    (Z V : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk Z ⟶ HomotopyCategory.mk V) ↔ Nonempty (SSet.Edge Z V) := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨p, _⟩ := π₀.mk_surjective
      ((LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv Z V).symm f)
    exact ⟨LeanFormalizations.Quasicategories.cylinderMappingFiberVertexEquiv Z V p⟩
  · rintro ⟨e⟩
    exact ⟨HomotopyCategory.homMk e⟩

private theorem isTrivialOn_iff_rightMappingSpace {C : SSet.{u}} [C.Quasicategory]
    (U V : C _⦋0⦌) :
    IsTrivialOn U V ↔
      ∀ Z : C _⦋0⦌, Nonempty (HomotopyCategory.mk Z ⟶ HomotopyCategory.mk U) →
        IsHomotopyTruncated (-2) (rightMappingSpace Z V) := by
  apply forall_congr'
  intro Z
  exact imp_congr (nonempty_homotopyHom_iff_nonempty_edge Z U).symm
    ((ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace Z V).trans
      (isWeaklyContractible_iff_of_iso (rightMappingSpaceIso Z V)).symm)

/-- Triviality on `U` is equivalent to the existence of the original product cone
with apex `U` and legs the identity and an edge from `U` to `V`. -/
theorem isTrivialOn_iff_exists_originalProductCone {C : SSet.{u}} [C.Quasicategory]
    {U V : C _⦋0⦌} :
    IsTrivialOn U V ↔ ∃ g : C.Edge U V,
      IsLimitDiagram (ClosedComplementLocality.originalProductCone g) := by
  constructor
  · intro h
    have hMap := (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace
      U V).1 (h U ⟨SSet.Edge.id U⟩)
    obtain ⟨p⟩ := hMap.nonempty
    let g := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv U V p
    exact ⟨g, (ClosedComplementLocality.isLimitDiagram_originalProductCone_iff g).2 h⟩
  · rintro ⟨g, hg⟩
    exact (ClosedComplementLocality.isLimitDiagram_originalProductCone_iff g).1 hg

theorem isTrivialOn_iff_of_subterminal {C : SSet.{u}} [C.Quasicategory]
    {U V : C _⦋0⦌} (hV : IsTruncatedObject (-1) V) :
    IsTrivialOn U V ↔ Nonempty (HomotopyCategory.mk U ⟶ HomotopyCategory.mk V) := by
  constructor
  · intro h
    obtain ⟨g, _⟩ := isTrivialOn_iff_exists_originalProductCone.1 h
    exact ⟨HomotopyCategory.homMk g⟩
  · rintro ⟨f⟩
    apply (isTrivialOn_iff_rightMappingSpace U V).2
    rintro Z ⟨g⟩
    obtain ⟨e⟩ := (nonempty_homotopyHom_iff_nonempty_edge Z V).1 ⟨g ≫ f⟩
    let p := (rightMappingSpaceIso Z V).inv.app _
      ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv Z V).symm e)
    let : _ := rightMappingSpace_kanComplex Z V
    apply isHomotopyTruncated_neg_two_iff.2
    rcases isHomotopyTruncated_neg_one_iff.1 (hV Z) with h | h
    · exact ((nonempty_isInitial_iff_isEmpty.1 h).false p).elim
    · exact h

private theorem liftClosedLimitCone {K C : SSet.{u}} [C.Quasicategory]
    (U : C _⦋0⦌) (p : K ⟶ (closedComplement U : SSet.{u}))
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hbase : simplicialJoinInr Δ[0] K ≫ q = p ≫ (closedComplement U).ι)
    (hq : IsLimitDiagram q) :
    ∃ q' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (closedComplement U : SSet.{u}),
      q' ≫ (closedComplement U).ι = q ∧ simplicialJoinInr Δ[0] K ≫ q' = p := by
  let P : ObjectProperty C.HomotopyCategory := fun V ↦ IsTrivialOn U (HomotopyCategory.objEquiv V)
  have hApex : IsTrivialOn U (SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ q)) := by
    apply (isTrivialOn_iff_rightMappingSpace U _).2
    intro Z hZ
    apply hq.isHomotopyTruncated_rightMappingSpace
    rw [hbase]
    intro v
    exact (isTrivialOn_iff_rightMappingSpace U _).1
      ((mem_closedComplement_iff U _).1 (p.app _ v).property) Z hZ
  have hr : Subcomplex.range q ≤ closedComplement U := by
    apply simplicialJoin_range_le_fullSubcategory P q
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst v
      have hv₀ : stdSimplex.obj₀Equiv.symm (0 : Fin 1) =
          SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
        apply stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [hv₀, ← SSet.yonedaEquiv_comp, Category.id_comp]
      exact hApex
    · rw [hbase]
      apply range_le_fullSubcategory_of_vertices
      intro v
      exact (mem_closedComplement_iff U _).1 (p.app _ v).property
  refine ⟨Subcomplex.lift q hr, Subcomplex.lift_ι _ _, ?_⟩
  apply (cancel_mono (closedComplement U).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hbase]

private theorem postcompCone {K C D : SSet.{u}} (p : K ⟶ C) (i : C ⟶ D)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (p ≫ i)
      ((simplicialOvercategoryPostcomp p i).app _ c)).val =
    (simplicialOvercategoryVertexEquiv p c).val ≫ i := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val]

private theorem closedComplement_limits {C : SSet.{u}} [C.Quasicategory] (U : C _⦋0⦌)
    (hC : AdmitsFiniteColimits C.op) (K : SSet.{u}) [K.Finite]
    (p : K ⟶ (closedComplement U : SSet.{u})) :
    ∃ c : (simplicialOvercategory p) _⦋0⦌, IsInfinityLimit p c ∧
      IsInfinityLimit (p ≫ (closedComplement U).ι)
        ((simplicialOvercategoryPostcomp p (closedComplement U).ι).app _ c) := by
  let i := (closedComplement U).ι
  obtain ⟨d, hd⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K (p ≫ i)
  let q := simplicialOvercategoryVertexEquiv (p ≫ i) d
  have hq := (isInfinityLimit_iff_isLimitDiagram (p ≫ i) d).1 hd
  obtain ⟨q', hcomp, hbase⟩ := liftClosedLimitCone U p q.val q.property hq
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q', hbase⟩
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q' :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  have himage : IsLimitDiagram (q' ≫ i) := hcomp.symm ▸ hq
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 ?_,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  · rw [hc]
    exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q' himage
  · rwa [postcompCone, hc]

private theorem finalIso {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (ha : IsFinal C a) (hb : IsFinal C b) :
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  have terminal (x : C _⦋0⦌) (hx : IsFinal C x) :
      Nonempty (IsTerminal (HomotopyCategory.mk x)) :=
    ((isTruncatedObject_neg_two_iff_isHFinal x).1
      ((isTruncatedObject_neg_two_iff_isFinal x).2 hx)).isTerminal_homotopyCategory
  obtain ⟨ta⟩ := terminal a ha
  obtain ⟨tb⟩ := terminal b hb
  exact ⟨ta.uniqueUpToIso tb⟩

private theorem closedComplement_leftExact {C : SSet.{u}} [C.Quasicategory]
    (U : C _⦋0⦌) (hC : AdmitsFiniteColimits C.op) :
    IsLeftExact (closedComplement U).ι := by
  let i := (closedComplement U).ι
  have hSource : AdmitsFiniteColimits (closedComplement U : SSet.{u}).op :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
      (fun K _ p ↦ let ⟨c, hc, _⟩ := closedComplement_limits U hC K p; ⟨c, hc⟩)
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hSource i).2
  intro K _ q hq
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  have hLim : IsInfinityLimit p c := (isInfinityLimit_iff_isLimitDiagram p c).2 (hc.symm ▸ hq)
  obtain ⟨d, hd, hdi⟩ := closedComplement_limits U hC K p
  let j := simplicialOvercategoryPostcomp p i
  let : _ := quasicategory_simplicialOvercategory p
  let : _ := quasicategory_simplicialOvercategory (p ≫ i)
  obtain ⟨e⟩ := finalIso hd hLim
  have hi : IsInfinityLimit (p ≫ i) (j.app _ c) := by
    apply (isTruncatedObject_neg_two_iff_isFinal _).1
    have ej : HomotopyCategory.mk (j.app _ d) ≅ HomotopyCategory.mk (j.app _ c) :=
      (SSet.mapHomotopyCategory j).mapIso e
    exact (isTruncatedObject_iff_of_iso ej (-2)).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hdi)
  have hh := (isInfinityLimit_iff_isLimitDiagram (p ≫ i) (j.app _ c)).1 hi
  rwa [postcompCone, hc] at hh

theorem isSubterminal_closedComplement_iff {C : SSet.{u}} [C.Quasicategory]
    (U : C _⦋0⦌) (hC : AdmitsFiniteColimits C.op)
    (V : (closedComplement U : SSet.{u}) _⦋0⦌) :
    IsTruncatedObject (-1) V ↔ IsTruncatedObject (-1) V.val := by
  constructor
  · intro h
    exact (closedComplement_leftExact U hC).isTruncatedObject_map
      (fun {_} _ p ↦ let ⟨c, hc, _⟩ := closedComplement_limits U hC _ p; ⟨c, hc⟩)
      (-1) h
  · intro h Z
    let P : ObjectProperty C.HomotopyCategory := fun V ↦ IsTrivialOn U (HomotopyCategory.objEquiv V)
    have : _ := isIso_rightMappingSpaceMap_fullSubcategory_ι P Z V
    apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso Z V).hom) (-1)).2
    apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory C P).ι Z V)) (-1)).2
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso Z.val V.val).hom) (-1)).1
      (h Z.val)

/-- Representatives of subterminal classes, ordered by existence of a morphism. -/
@[expose] def SubterminalVertices (C : SSet.{u}) :=
  { V : C _⦋0⦌ // IsTruncatedObject (-1) V }

instance {C : SSet.{u}} : Preorder (SubterminalVertices C) where
  le V W := Nonempty (HomotopyCategory.mk V.val ⟶ HomotopyCategory.mk W.val)
  le_refl _ := ⟨𝟙 _⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩

/-- The source poset `Sub(1)`, presented by subterminal vertices and their
mutual morphism relation. -/
abbrev SubterminalClasses (C : SSet.{u}) :=
  Antisymmetrization (SubterminalVertices C) (· ≤ ·)

/-- The class of a given subterminal vertex. -/
def subterminalClass {C : SSet.{u}} (V : SubterminalVertices C) : SubterminalClasses C :=
  toAntisymmetrization (· ≤ ·) V

theorem subterminalClass_le_iff {C : SSet.{u}} (V W : SubterminalVertices C) :
    subterminalClass V ≤ subterminalClass W ↔
      Nonempty (HomotopyCategory.mk V.val ⟶ HomotopyCategory.mk W.val) :=
  toAntisymmetrization_le_toAntisymmetrization_iff

/-- The quotient relation is exactly equivalence in the original quasicategory. -/
theorem subterminalClass_eq_iff {C : SSet.{u}} [C.Quasicategory]
    (V W : SubterminalVertices C) :
    subterminalClass V = subterminalClass W ↔
      Nonempty (HomotopyCategory.mk V.val ≅ HomotopyCategory.mk W.val) := by
  rw [subterminalClass, subterminalClass, toAntisymmetrization_eq]
  constructor
  · rintro ⟨⟨f⟩, ⟨g⟩⟩
    have := subterminalHom_subsingleton V.property V.val
    have := subterminalHom_subsingleton W.property W.val
    exact ⟨⟨f, g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.hom⟩, ⟨e.inv⟩⟩

private def closedInclusionVertices {C : SSet.{u}} [C.Quasicategory] (U : C _⦋0⦌)
    (hC : AdmitsFiniteColimits C.op) :
    SubterminalVertices (closedComplement U : SSet.{u}) →o SubterminalVertices C where
  toFun V := ⟨V.val.val, (isSubterminal_closedComplement_iff U hC V.val).1 V.property⟩
  monotone' _ _ := fun ⟨f⟩ ↦ ⟨(SSet.mapHomotopyCategory (closedComplement U).ι).map f⟩

private theorem closedInclusionVertices_le_iff {C : SSet.{u}} [C.Quasicategory]
    (U : C _⦋0⦌) (hC : AdmitsFiniteColimits C.op)
    (V W : SubterminalVertices (closedComplement U : SSet.{u})) :
    closedInclusionVertices U hC V ≤ closedInclusionVertices U hC W ↔ V ≤ W := by
  refine ⟨?_, fun h ↦ (closedInclusionVertices U hC).monotone' h⟩
  rintro ⟨f⟩
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
    (fun T ↦ IsTrivialOn U (HomotopyCategory.objEquiv T))).ordinary
  exact ⟨ff.preimage f⟩

private def closedInclusionIntoInterval {C : SSet.{u}} [C.Quasicategory]
    (U : SubterminalVertices C) (hC : AdmitsFiniteColimits C.op)
    (V : SubterminalClasses (closedComplement U.val : SSet.{u})) :
    Set.Ici (subterminalClass U) :=
  ⟨(closedInclusionVertices U.val hC).antisymmetrization V, by
    induction V using Antisymmetrization.ind with
    | _ V =>
      change subterminalClass U ≤ subterminalClass (closedInclusionVertices U.val hC V)
      apply (subterminalClass_le_iff _ _).2
      exact (isTrivialOn_iff_of_subterminal
        (closedInclusionVertices U.val hC V).property).1
        ((mem_closedComplement_iff U.val V.val.val).1 V.val.property)⟩

/-- **HTT Proposition 7.3.2.7.** The actual inclusion of the closed
complement induces an order isomorphism on subterminals onto the upper
interval of the class of `U`. The only ambient limit assumption needed
by the proof is finite limits, which every ∞-topos admits. -/
def closedComplementSubterminalOrderIso {C : SSet.{u}} [C.Quasicategory]
    (U : SubterminalVertices C) (hC : AdmitsFiniteColimits C.op) :
    SubterminalClasses (closedComplement U.val : SSet.{u}) ≃o Set.Ici (subterminalClass U) := by
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (closedInclusionIntoInterval U hC) ?_) ?_
  · intro V W
    induction V using Antisymmetrization.ind with
    | _ V =>
      induction W using Antisymmetrization.ind with
      | _ W =>
        change subterminalClass (closedInclusionVertices U.val hC V) ≤
          subterminalClass (closedInclusionVertices U.val hC W) ↔
          subterminalClass V ≤ subterminalClass W
        exact (subterminalClass_le_iff _ _).trans
          ((closedInclusionVertices_le_iff U.val hC V W).trans (subterminalClass_le_iff _ _).symm)
  · rintro ⟨W, hW⟩
    induction W using Antisymmetrization.ind with
    | _ W =>
      have hLocal := (isTrivialOn_iff_of_subterminal W.property).2
        ((subterminalClass_le_iff U W).1 hW)
      let V : (closedComplement U.val : SSet.{u}) _⦋0⦌ :=
        ⟨W.val, (mem_closedComplement_iff U.val W.val).2 hLocal⟩
      exact ⟨subterminalClass ⟨V, (isSubterminal_closedComplement_iff U.val hC V).2 W.property⟩, rfl⟩

/-- On representatives the forward map applies the literal full-subcategory
inclusion. -/
theorem closedComplementSubterminalOrderIso_apply {C : SSet.{u}} [C.Quasicategory]
    (U : SubterminalVertices C) (hC : AdmitsFiniteColimits C.op)
    (V : SubterminalVertices (closedComplement U.val : SSet.{u})) :
    (closedComplementSubterminalOrderIso U hC (subterminalClass V)).val =
      subterminalClass ⟨(closedComplement U.val).ι.app _ V.val,
        (isSubterminal_closedComplement_iff U.val hC V.val).1 V.property⟩ := by
  change (closedInclusionVertices U.val hC).antisymmetrization
    (toAntisymmetrization (· ≤ ·) V) = _
  rw [OrderHom.antisymmetrization_apply_mk]
  rfl

end

end HigherToposTheory
