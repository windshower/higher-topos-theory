module

import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter3.CartesianSliceBaseChangeQuillenEquivalence

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits MonoidalCategory SSet
open HigherToposTheory.MarkedSSet
open scoped Simplicial

noncomputable section

private abbrev K : SSet.{0} := Λ[2, 1]
private abbrev T : SSet.{0} := Δ[2]
private abbrev I : SSet.{0} := Δ[1]
private abbrev i : K ⟶ T := Λ[2, 1].ι
private abbrev p : I ⊗ T ⟶ T := snd I T

private theorem cartesianProjection : IsCartesianFibration p := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  have h : IsBifibration (𝟙 (I ⊗ T)) :=
    ⟨⟨MorphismProperty.of_isIso _ _⟩, fun _ _ _ _ _ ↦ inferInstance,
      fun _ _ _ _ _ ↦ inferInstance⟩
  simpa only [Category.id_comp] using h.isCartesianFibration_snd

-- The two lifted edges move along the two different edges of the horn.
-- The original counit is evaluated on their marked pullback, and its two
-- images project to the corresponding edges in the target simplex.
example :
    let X := MarkedSSetOver.mk (natural p cartesianProjection) p
    let R := Over.pullback (sharp.map i)
    let adj := Over.mapPullbackAdj (sharp.map i)
    IsCartesianEquivalence (adj.counit.app X) ∧
      ∃ a b : I ⟶ (R.obj X).left.obj,
        a ≫ (R.obj X).hom.hom = horn₂₁.ι₀₁ ∧
        b ≫ (R.obj X).hom.hom = horn₂₁.ι₁₂ ∧
        a ≫ (adj.counit.app X).left.hom ≫ p = horn₂₁.ι₀₁ ≫ i ∧
        b ≫ (adj.counit.app X).left.hom ≫ p = horn₂₁.ι₁₂ ≫ i ∧
        a ≫ (adj.counit.app X).left.hom ≠ b ≫ (adj.counit.app X).left.hom := by
  dsimp only
  let X := MarkedSSetOver.mk (natural p cartesianProjection) p
  let R := Over.pullback (sharp.map i)
  let adj := Over.mapPullbackAdj (sharp.map i)
  obtain ⟨MS, MT, _, _, _, hWT, _, hFT, _, _⟩ :=
    exists_cartesianSliceBaseChangeQuillenEquivalence i
      SimplicialMap.isCategoricalEquivalence_horn_two_one
  let : HomotopicalAlgebra.ModelCategory (MarkedSSetOver T) := MT
  have hX : HomotopicalAlgebra.IsFibrant X :=
    (isFibrant_iff_cartesianFibrant hFT X).2 (isCartesianFibrant_natural p cartesianProjection)
  have hc := cartesianBaseChange_counit hWT hFT
    SimplicialMap.isCategoricalEquivalence_horn_two_one X
  have hc' := (HomotopicalAlgebra.weakEquivalence_iff _).1 hc
  rw [hWT] at hc'
  refine ⟨hc', ?_⟩
  let x : (R.obj X).left.obj ⟶ K := (R.obj X).hom.hom
  let c : (R.obj X).left.obj ⟶ I ⊗ T := (adj.counit.app X).left.hom
  have hpb : IsPullback c x p i :=
    (IsPullback.of_hasPullback X.hom (sharp.map i)).map MarkedSSet.forget
  let liftEdge (k : I ⟶ K) : I ⟶ (R.obj X).left.obj :=
    hpb.lift (lift (𝟙 I) (k ≫ i)) k (lift_snd _ _)
  have hs (k : I ⟶ K) : liftEdge k ≫ x = k := hpb.lift_snd _ _ _
  have ht (k : I ⟶ K) : liftEdge k ≫ c ≫ p = k ≫ i := by
    rw [← Category.assoc, show liftEdge k ≫ c = lift (𝟙 I) (k ≫ i)
      from hpb.lift_fst _ _ _, lift_snd]
  refine ⟨liftEdge _, liftEdge _, hs _, hs _, ht _, ht _, ?_⟩
  intro h
  have h' : (liftEdge horn₂₁.ι₀₁ ≫ c) ≫ p = (liftEdge horn₂₁.ι₁₂ ≫ c) ≫ p :=
    congrArg (fun f : I ⟶ I ⊗ T ↦ f ≫ p) h
  rw [Category.assoc, Category.assoc, ht, ht] at h'
  rw [show horn₂₁.ι₀₁ ≫ i = stdSimplex.δ (2 : Fin 3) from horn.ι_ι ..,
    show horn₂₁.ι₁₂ ≫ i = stdSimplex.δ (0 : Fin 3) from horn.ι_ι ..] at h'
  exact (by decide : (2 : Fin 3) ≠ 0)
    (SimplexCategory.δ_injective (stdSimplex.map_injective h'))
