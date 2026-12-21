module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

example : List Lean.Name :=
  [``isZeroTopos_iff_exists_locale, ``SieveReflection.adjunction,
   ``SieveReflection.preservesFiniteLimitDiagram,
   ``presheaves.subterminalSupportMap_categoricalEquivalence,
   ``exists_ranked_sieveReflection_iff_exists_locale, ``SieveReflection.presheafReflector_isLeftExact,
   ``SieveReflection.presheafReflector_isLocalizationFunctor,
   ``isLiteralZeroTopos_iff_exists_locale, ``presheaves.leftExactLocalization_fixedSieves,
   ``localePresheafLocalization_at_rank, ``presheaves.subterminalPresheaves_isKappaAccessible]

/- The two proper principal sieves do not contain the top of the locale.
Their union still reflects to the top, since the two generators cover it. -/
example :
    let R := localeSieveReflection (Set Bool)
    let a : Set Bool := {false}
    let b : Set Bool := {true}
    let x := (nerveSieveSupportOrderIso (Set Bool)).symm Set.univ
    x ∉ R.inclusion a ⊔ R.inclusion b ∧
      R.reflect (R.inclusion a ⊔ R.inclusion b) = Set.univ := by
  dsimp only
  let R := localeSieveReflection (Set Bool)
  let a : Set Bool := {false}
  let b : Set Bool := {true}
  let e := nerveSieveSupportOrderIso (Set Bool)
  change e.symm Set.univ ∉ R.inclusion a ⊔ R.inclusion b ∧
     R.reflect (R.inclusion a ⊔ R.inclusion b) = Set.univ
  constructor
  · change ¬ (e (e.symm Set.univ) ≤ a ∨ e (e.symm Set.univ) ≤ b)
    rw [e.apply_symm_apply]
    exact fun h ↦ h.elim (fun ha ↦ Bool.noConfusion (ha (Set.mem_univ true)))
      (fun hb ↦ Bool.noConfusion (hb (Set.mem_univ false)))
  · rw [R.adj.l_sup, R.counit, R.counit]
    ext x
    cases x <;> simp [a, b]

open Opposite
open scoped Simplicial

/- A moving filtered diagram runs from the empty set to the proper singleton
{false}. Its colimit is attained at the last vertex and the principal-sieve
inclusion preserves the very same cocone. -/
example :
    let R := localeSieveReflection (Set Bool)
    let f : Fin 2 →o Set Bool :=
      ⟨fun j ↦ if j = 0 then ∅ else {false}, by
        intro a b hab
        by_cases ha : a = 0
        · simp [ha]
        have hb : b ≠ 0 := fun h ↦ ha (le_antisymm (h ▸ hab) (Fin.zero_le a))
        simp [ha, hb]⟩
    let p := nerveMap f.monotone.functor
    ∃ c : simplicialRightCone (nerve (Fin 2)) ⟶ nerve (Set Bool),
      simplicialRightConeDiagram.app _ ≫ c = p ∧
      rightConeApex c = {false} ∧
      IsColimitDiagram (c ≫ nerveMap R.adj.monotone_u.functor) ∧
      rightConeApex (c ≫ nerveMap R.adj.monotone_u.functor) = R.inclusion {false} := by
  intro R f p
  have hκ := Cardinal.isRegular_aleph0
  have hK : IsKappaFiltered (nerve (Fin 2)) Cardinal.aleph0.{0} :=
    (isKappaFiltered_nerve_iff hκ).2 fun _ _ ↦ ⟨1, fun x _ ↦ by fin_cases x <;> decide⟩
  have hP : HasCardinalLT (Set Bool) Cardinal.aleph0.{0} :=
    (hasCardinalLT_aleph0_iff _).2 inferInstance
  have hI := isKappaContinuous_nerveMap hκ hP
    (⟨R.inclusion, R.adj.monotone_u⟩ : Set Bool →o _)
  obtain ⟨c, hBase, hc⟩ := hI.domain.exists_colimit hK p
  have hGreatest := isGreatest_rightConeApex_of_isKappaFiltered hK hP c hc
  rw [hBase] at hGreatest
  have hLast : posetNerveEval p (nerveEquiv.symm 1) = {false} := by
    change f 1 = {false}
    change (if (1 : Fin 2) = 0 then ∅ else {false}) = ({false} : Set Bool)
    simp [show (1 : Fin 2) ≠ 0 by decide]
  have hApex : rightConeApex c = {false} := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := hGreatest.1
      rw [← hx]
      have hEval : posetNerveEval p x = f (nerveEquiv x) := rfl
      rw [hEval]
      change (if nerveEquiv x = 0 then ∅ else {false}) ⊆ ({false} : Set Bool)
      split
      · exact Set.empty_subset _
      · rfl
    · rw [← hLast]
      exact hGreatest.2 (Set.mem_range_self _)
  refine ⟨c, hBase, hApex, hI.preserves_colimit hK c hc, ?_⟩
  exact congrArg R.inclusion hApex


/- The literal principal-sieve inclusion preserves the moving cocone in the
ambient universe. At the same rank, the original covariant Yoneda functor
corepresented by the proper principal sieve preserves that cocone. -/
example :
    let P := Set Bool
    let R := localeSieveReflection P
    let C := nerve P
    let J := nerve (ULift.{1} (Fin 2))
    let a : ULift.{1} P := ⟨{false}⟩
    ∃ (κ : Cardinal.{0}) (i : nerve (ULift.{1} P) ⟶ (SubterminalPresheaves C).toSSet)
      (c : simplicialRightCone J ⟶ nerve (ULift.{1} P)),
      IsKappaAccessibleQuasicategory.{1, 0, 0} (SubterminalPresheaves C).toSSet κ ∧
      i ≫ presheaves.subterminalSupportMap C = nerveMap R.liftedInclusion.monotone.functor ∧
      posetNerveEval (simplicialRightConeDiagram.app J ≫ c) (nerveEquiv.symm ⟨0⟩) = ⟨∅⟩ ∧
      posetNerveEval (simplicialRightConeDiagram.app J ≫ c) (nerveEquiv.symm ⟨1⟩) = a ∧
      rightConeApex c = a ∧
      IsColimitDiagram (c ≫ i) ∧
      IsColimitDiagram (compactTestCone (i.app (op ⦋0⦌) (nerveEquiv.symm a)) (c ≫ i)) := by
  intro P R C J a
  obtain ⟨κ, hκ, hSize⟩ := HasCardinalLT.exists_regular_cardinal.{0} (InfinitySieve C ⊕ P)
  have hS : HasCardinalLT (InfinitySieve C) κ := hSize.of_injective _ Sum.inl_injective
  have hP : HasCardinalLT P κ := hSize.of_injective _ Sum.inr_injective
  have hLift : HasCardinalLT (ULift.{1} P) κ := hP.of_injective ULift.down ULift.down_injective
  obtain ⟨i, hi, _, _, _, hAcc, hI, hL, _⟩ := localePresheafLocalization_at_rank P hκ hS hP
  let base : Fin 2 →o P := ⟨fun j ↦ if j = 0 then ∅ else {false}, by
    intro x y h
    by_cases hx : x = 0
    · simp [hx]
      exact Set.empty_subset _
    · have hy : y ≠ 0 := fun hy ↦ hx (le_antisymm (hy ▸ h) (Fin.zero_le x))
      simp [hx, hy]⟩
  let f : ULift.{1} (Fin 2) →o ULift.{1} P := base.uliftMap
  let p := nerveMap f.monotone.functor
  have hJ : IsKappaFiltered J κ :=
    (isKappaFiltered_nerve_iff hκ).2 fun _ _ ↦ ⟨⟨1⟩, fun x _ ↦ by
      rcases x with ⟨x⟩
      change x ≤ (1 : Fin 2)
      fin_cases x <;> decide⟩
  obtain ⟨c, hBase, hc⟩ := (hasKappaFilteredColimits_nerve hκ hLift).exists_colimit hJ p
  have hFirst : posetNerveEval p (nerveEquiv.symm ⟨0⟩) = ⟨∅⟩ := rfl
  have hLast : posetNerveEval p (nerveEquiv.symm ⟨1⟩) = a := rfl
  have hGreatest := isGreatest_rightConeApex_of_isKappaFiltered hJ hLift c hc
  rw [hBase] at hGreatest
  have hApex : rightConeApex c = a := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := hGreatest.1
      rw [← hx]
      change (if (nerveEquiv x).down = 0 then ∅ else {false}) ⊆ ({false} : Set Bool)
      split
      · exact Set.empty_subset _
      · rfl
    · rw [← hLast]
      exact hGreatest.2 (Set.mem_range_self _)
  have hcI := hI.preserves_colimit hJ c hc
  have hCompact := isKappaCompactObject_of_smallPoset.{1, 0, 0}
    (hS.of_injective ULift.down ULift.down_injective) hL.domain
    (presheaves.subterminalSupportMap_categoricalEquivalence C)
    (i.app (op ⦋0⦌) (nerveEquiv.symm a))
  let : FunctorToTypes.Small.{0} J := small_nerve_liftedPoset (Fin 2)
  exact ⟨κ, i, c, hAcc, hi, (by rw [hBase]; exact hFirst), (by rw [hBase]; exact hLast), hApex, hcI,
    hCompact.2 hJ _ hcI⟩
