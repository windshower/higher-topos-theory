module

import HigherToposTheory

/-!
The Kan model on simplicial sets admits a localization in which every map is
weak and the fibrations are the original trivial Kan fibrations. Compare
standard boundary generators with the same boundaries plus a selected endpoint.
The boundary of the point passes the localized test and fails the original one.
-/

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits MorphismProperty
open MonoidalClosed Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private abbrev boundaries := SSet.modelCategoryQuillen.I.{0}

private def extendedBoundaries (k : Fin 2) : MorphismProperty SSet.{0} :=
  MorphismProperty.ofHoms (ι := Option ℕ)
    (X := fun i ↦ i.elim Δ[0] (fun n ↦ ∂Δ[n]))
    (Y := fun i ↦ i.elim Δ[1] (fun n ↦ Δ[n]))
    (fun i ↦ match i with
      | none => stdSimplex.δ k
      | some n => (boundary n).ι)

private theorem extendedBoundaries_rlp (k : Fin 2) :
    (extendedBoundaries k).rlp = trivialKanFibrations := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  apply le_antisymm
  · rw [SSet.rlp_monomorphisms]
    apply antitone_rlp
    rintro _ _ _ ⟨n⟩
    exact ⟨some n⟩
  · apply antitone_rlp
    rintro _ _ _ ⟨i⟩
    cases i with
    | none =>
      change Mono (stdSimplex.δ k)
      infer_instance
    | some n =>
      change Mono (boundary n).ι
      infer_instance

private theorem allWeakWfs :
    IsWeakFactorizationSystem (monomorphisms SSet.{0}) trivialKanFibrations :=
  .mk' _ _ (fun i p hi hp ↦ (show (monomorphisms SSet.{0}).rlp p by
    simpa only [← trivialKanFibrations_eq_rlp_monomorphisms] using hp) i hi)

@[instance_reducible] private def allWeakModel : ModelCategory SSet.{0} := by
  letI : CategoryWithCofibrations SSet.{0} := ⟨monomorphisms _⟩
  letI : CategoryWithFibrations SSet.{0} := ⟨trivialKanFibrations⟩
  letI : CategoryWithWeakEquivalences SSet.{0} := ⟨⊤⟩
  let : (weakEquivalences SSet.{0}).HasTwoOutOfThreeProperty :=
    inferInstanceAs ((⊤ : MorphismProperty SSet.{0}).HasTwoOutOfThreeProperty)
  let := allWeakWfs
  let : IsWeakFactorizationSystem (cofibrations SSet.{0}) (trivialFibrations SSet.{0}) := by
    change IsWeakFactorizationSystem (monomorphisms SSet.{0})
      (trivialKanFibrations ⊓ ⊤)
    rw [inf_top_eq]
    infer_instance
  let : IsWeakFactorizationSystem (trivialCofibrations SSet.{0}) (fibrations SSet.{0}) := by
    change IsWeakFactorizationSystem (monomorphisms SSet.{0} ⊓ ⊤) trivialKanFibrations
    rw [inf_top_eq]
    infer_instance
  exact ModelCategory.mk' SSet.{0}

private theorem allWeak_localizes : IsBousfieldLocalization kanQuillenModelCategory allWeakModel :=
  ⟨show monomorphisms SSet.{0} = cofibrations SSet.{0} from
    SSet.modelCategoryQuillen.cofibrations_eq.symm, le_top⟩

private theorem leftProperKan : IsLeftProper SSet.{0} :=
  isLeftProper_of_all_cofibrant _ (fun X ↦
    (isCofibrant_iff X).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance))

private theorem boundaries_rlp : boundaries.rlp = trivialKanFibrations := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, SSet.rlp_monomorphisms]

private theorem noVertexInBoundaryZero (g : (Δ[0] : SSet.{0}) ⟶ ∂Δ[0]) : False := by
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := (SSet.yonedaEquiv g).val
  have hx : x ∈ (boundary 0).obj (op ⦋0⦌) := (SSet.yonedaEquiv g).property
  have hEmpty := congrArg (fun (K : (Δ[0] : SSet.{0}).Subcomplex) ↦ K.obj (op ⦋0⦌))
    SSet.boundary_zero
  rw [hEmpty] at hx
  exact hx

private theorem boundaryZero_not_weak : ¬WeakEquivalence (boundary.{0} 0).ι := by
  intro h
  let := h
  let : IsCofibrant (Δ[0] : SSet.{0}) :=
    (isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  let : IsFibrant (∂Δ[0] : SSet.{0}) := (isFibrant_iff _).2 (by
    apply (kanComplex_iff_hornFilling _).2
    intro n i f
    obtain ⟨j, hj⟩ := exists_ne i
    let x := (Λ[n + 1, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
      (SSet.horn.face i j hj)
    exact (noVertexInBoundaryZero (SSet.yonedaEquiv.symm (f.app _ x))).elim)
  let Q := (weakEquivalences SSet.{0}).Q
  have : IsIso (Q.map (boundary.{0} 0).ι) := (weakEquivalence_iff_localization_isIso _).1 h
  obtain ⟨g, _⟩ := map_surjective_of_isLocalization Q (Δ[0] : SSet.{0}) (∂Δ[0] : SSet.{0})
    (inv (Q.map (boundary.{0} 0).ι))
  exact noVertexInBoundaryZero g

example (T : SimplicialTensorCotensor (C := SSet.{0})) (hT : T.IsModelCompatible) (k : Fin 2) :
    bousfieldWeakEquivalences T hT (extendedBoundaries k) (boundary.{0} 0).ι ∧
      ¬WeakEquivalence (boundary.{0} 0).ι ∧
      bousfieldLocalObjects T hT boundaries = bousfieldLocalObjects T hT (extendedBoundaries k) := by
  have hgen : ∃ J : MorphismProperty SSet.{0}, IsSmall.{0} J ∧
      J.rlp = @fibrations SSet.{0} _ allWeakModel.categoryWithFibrations :=
    ⟨boundaries, isSmall_ofHoms _, boundaries_rlp⟩
  obtain ⟨J, _, _, hJ, _⟩ := exists_small_bousfieldGenerators T hT leftProperKan allWeak_localizes hgen
  have hBoundaries := bousfieldWeakEquivalences_eq_of_generatingTrivialCofibrations
    T hT leftProperKan allWeak_localizes boundaries_rlp
  have hK := bousfieldWeakEquivalences_eq_of_generatingTrivialCofibrations
    T hT leftProperKan allWeak_localizes (extendedBoundaries_rlp k)
  have hSame := (bousfieldModelClasses_eq_iff T hT allWeak_localizes allWeak_localizes
    J (extendedBoundaries k) hJ hK).1 ⟨rfl, rfl, rfl⟩
  refine ⟨?_, boundaryZero_not_weak, ?_⟩
  · have hw := (bousfieldWeakEquivalences_eq_iff T hT J (extendedBoundaries k)).2
      (fun Z _ ↦ by simp only [← bousfieldLocalObjects_obj_iff, hSame])
    rw [← hw, hJ]
    trivial
  · exact (bousfieldModelClasses_eq_iff T hT allWeak_localizes allWeak_localizes
      boundaries (extendedBoundaries k) hBoundaries hK).1 ⟨rfl, rfl, rfl⟩
