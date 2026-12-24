module

public import HigherToposTheory.Chapter5.IndEquivalenceRecognition
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter5.IndIdempotentCompletionEquivalence
import HigherToposTheory.Chapter5.PosetNerveCompactObjects
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.ZeroToposClassification
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Extensions of an identity functor to Ind-objects

Let `P` be a small poset such that `N(P)` has small `κ`-filtered colimits. By HTT Proposition
5.3.5.10 the identity of `N(P)` extends to a `κ`-continuous functor `F : Ind_κ(N(P)) ⟶ N(P)`, which
sends an Ind-object to its colimit. We apply HTT Proposition 5.3.5.11 to `F`.

* `categoricalEquivalences_of_card_lt`: if `P` has fewer than `κ` elements, then `F` is an
  equivalence.
* `exists_not_isFullyFaithful_extension`: let `P` be the poset `0 < 1 < 2 < ⋯ < ∞` and `κ = ω`. The
  identity of `N(P)` is fully faithful and its values generate `N(P)`. But the object `∞` is not
  compact, and `F` is not fully faithful. So the compactness of the values cannot be dropped in
  either part of Proposition 5.3.5.11. The Ind-object given by the sequence `0 < 1 < 2 < ⋯` and the
  value of the Yoneda embedding at `∞` have the same image under `F`.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u w

namespace IndEquivalenceRecognitionExamples

noncomputable section

/-- Homotopic maps to the nerve of a poset are equal. -/
theorem eq_of_areHomotopic_nerve {X : SSet.{u}} {A : Type u} [PartialOrder A] {f g : X ⟶ nerve A}
    (h : AreHomotopic f g) : f = g := by
  refine nerve_poset_hom_ext fun x ↦ ?_
  obtain ⟨e⟩ := h.nonempty_vertex_iso x
  obtain ⟨a, _⟩ := exists_edge_of_homotopyCategory_hom e.hom
  obtain ⟨b, _⟩ := exists_edge_of_homotopyCategory_hom e.inv
  exact nerveEquiv.injective
    (le_antisymm (leOfHom (nerve.homEquiv a)) (leOfHom (nerve.homEquiv b)))

/-- The nerve of a small poset in the universe of Ind-objects. -/
abbrev liftedNerve (P : Type u) [PartialOrder P] : SSet.{u + 1} := nerve (ULift.{u + 1} P)

/-- The identity of `N(P)`, as a map to the nerve in the larger universe. -/
abbrev identityLift (P : Type u) [PartialOrder P] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve P) ⟶ liftedNerve P :=
  (EndpointChain.posetNerveULiftIso P).hom

variable {P : Type u} [PartialOrder P]

private theorem exists_identityLift_app (y : (liftedNerve P) _⦋0⦌) :
    ∃ x, (identityLift P).app (op ⦋0⦌) x = y :=
  ⟨(EndpointChain.posetNerveULiftIso P).inv.app _ y,
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (EndpointChain.posetNerveULiftIso P).inv_hom_id (op ⦋0⦌)) y⟩

private theorem isFullyFaithful_identityLift : SimplicialMap.IsFullyFaithful (identityLift P) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    _).2 ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1
      (categoricalEquivalences.of_isIso _)).2

private theorem isGenerated_identityLift (𝒦 : ObjectProperty SSet.{u + 1}) :
    IsGeneratedUnderColimits 𝒦 (identityLift P) := by
  intro T hT _ x
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨x, rfl⟩ := exists_identityLift_app y
  exact hT x

/-- Let `P` be a poset with fewer than `κ` elements. The `κ`-continuous extension
`Ind_κ(N(P)) ⟶ N(P)` of the identity is an equivalence. -/
theorem categoricalEquivalences_of_card_lt {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hP : HasCardinalLT P κ) {F : (indObjects (nerve P) κ : SSet.{u + 1}) ⟶ liftedNerve P}
    (hF : IsSmallKappaContinuous.{u + 1, w, u} F κ)
    (h : AreHomotopic (indYonedaEmbedding (nerve P) κ hκ ≫ F) (identityLift P)) :
    categoricalEquivalences F := by
  have hP' : HasCardinalLT (ULift.{u + 1} P) κ :=
    hP.of_injective ULift.down ULift.down_injective
  have hD := hasKappaFilteredColimits_nerve hκ hP'
  rw [categoricalEquivalences_iff_indYonedaEmbedding_comp hκ hD.of_indexSize hF,
    exists_comp_kappaCompactObjects_ι_iff, eq_of_areHomotopic_nerve h]
  exact ⟨isFullyFaithful_identityLift, fun x ↦ isKappaCompactObject_of_smallPoset hP' hD
    (categoricalEquivalences.of_isIso (𝟙 _)) _, isGenerated_identityLift _⟩

/-- The object `∞` of the poset `0 < 1 < 2 < ⋯ < ∞` is not compact. -/
theorem not_isKappaCompactObject_top : ¬ IsKappaCompactObject.{1, 0, 0}
    (C := liftedNerve (WithTop ℕ)) Cardinal.aleph0.{0} (nerveEquiv.symm ⟨⊤⟩) := by
  intro h
  let F : ULift.{1} ℕ →o ULift.{1} (WithTop ℕ) :=
    ⟨fun n ↦ ⟨(n.down : WithTop ℕ)⟩, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩
  have hb : IsLUB (Set.range F) ⟨⊤⟩ := by
    refine ⟨fun _ _ ↦ le_top (a := (_ : WithTop ℕ)), fun ⟨b⟩ hb ↦ ?_⟩
    induction b with
    | top => exact le_rfl
    | coe m =>
      have h : ((m + 1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) := hb ⟨⟨m + 1⟩, rfl⟩
      exact absurd (WithTop.coe_le_coe.1 h) (Nat.not_succ_le_self m)
  obtain ⟨n, hn⟩ := h.exists_le_of_isLUB (J := ULift.{1} ℕ) (fun S hS ↦ by
    have hS : S.Finite := by
      simp only [HasCardinalLT, Cardinal.lift_aleph0, Cardinal.lift_id'] at hS
      exact Cardinal.lt_aleph0_iff_set_finite.1 hS
    exact hS.bddAbove) F hb (by simp)
  rw [Equiv.apply_symm_apply] at hn
  exact absurd (show (⊤ : WithTop ℕ) ≤ (n.down : WithTop ℕ) from hn) (by simp)

/-- Let `P` be the poset `0 < 1 < 2 < ⋯ < ∞`. The `ω`-continuous extension `F` of the identity
to `Ind(N(P))` is not fully faithful, although its composite with the Yoneda embedding is fully
faithful and generates `N(P)` under filtered colimits. -/
theorem exists_not_isFullyFaithful_extension :
    ∃ F : (indObjects (nerve (WithTop ℕ)) Cardinal.aleph0.{0} : SSet.{1}) ⟶
        liftedNerve (WithTop ℕ),
      let f := indYonedaEmbedding (nerve (WithTop ℕ)) _ Cardinal.isRegular_aleph0 ≫ F
      IsSmallKappaContinuous.{1, 0, 0} F Cardinal.aleph0.{0} ∧ f = identityLift (WithTop ℕ) ∧
        SimplicialMap.IsFullyFaithful f ∧
        IsGeneratedUnderColimits (smallFilteredShapes.{0, 1, 0} Cardinal.aleph0) f ∧
        ¬ SimplicialMap.IsFullyFaithful F := by
  have hD : HasSmallKappaFilteredColimits.{1, 0, 0} (liftedNerve (WithTop ℕ))
      Cardinal.aleph0.{0} :=
    { quasicategory := inferInstance
      isRegular := Cardinal.isRegular_aleph0
      exists_colimit := fun {K} _ _ d ↦
        (hasSmallColimits_nerve_iff.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩) K d }
  obtain ⟨F, hF, h⟩ := exists_isSmallKappaContinuous_of_indYoneda (nerve (WithTop ℕ))
    Cardinal.isRegular_aleph0 hD (identityLift (WithTop ℕ))
  have hf := eq_of_areHomotopic_nerve h
  refine ⟨F, hF, hf, ?_, ?_, fun hff ↦ ?_⟩
  · rw [hf]
    exact isFullyFaithful_identityLift
  · rw [hf]
    exact isGenerated_identityLift _
  · have := hF.domain.quasicategory
    have he : categoricalEquivalences F := categoricalEquivalences_of_isGeneratedUnderColimits hff
      (admitsColimitsIndexedBy_indObjects _ Cardinal.isRegular_aleph0)
      ((preservesColimitsIndexedBy_smallFilteredShapes_iff hF.domain F).2 hF)
      (hf ▸ isGenerated_identityLift _)
    have hc := (exists_comp_kappaCompactObjects_ι_iff _).1
      ((categoricalEquivalences_iff_indYonedaEmbedding_comp Cardinal.isRegular_aleph0 hD hF).1
        he).2.1
    obtain ⟨x, hx⟩ := exists_identityLift_app (P := WithTop ℕ) (nerveEquiv.symm ⟨⊤⟩)
    have := hc x
    rw [hf, hx] at this
    exact not_isKappaCompactObject_top this

end

end IndEquivalenceRecognitionExamples
