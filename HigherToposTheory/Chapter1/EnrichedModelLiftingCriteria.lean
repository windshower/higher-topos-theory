module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Lifting criteria for enriched model categories

[HTT Remark A.3.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=869).
Two parameterized adjunctions transpose the same tensor pushout-product
to the original enriched-hom and cotensor pullback comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [ModelCategory A] [ModelCategory B] [ModelCategory D]

/-- The pushout-product axiom on any chosen pushout of the original tensor maps. -/
def PushoutProductModelAxiom (F : A ⥤ B ⥤ D) : Prop :=
  ∀ ⦃X Y : A⦄ ⦃K L : B⦄ (i : X ⟶ Y) (j : K ⟶ L) (P : F.PushoutObjObj i j),
    Cofibration i → Cofibration j →
    Cofibration P.ι ∧
      ((WeakEquivalence i ∨ WeakEquivalence j) → trivialCofibrations D P.ι)

/-- The fibration test for any chosen pullback of the original comparison maps. -/
def PullbackComparisonModelAxiom (G : Aᵒᵖ ⥤ D ⥤ B) : Prop :=
  ∀ ⦃X Y : A⦄ ⦃U V : D⦄ (i : X ⟶ Y) (p : U ⟶ V) (P : G.PullbackObjObj i p),
    Cofibration i → Fibration p →
    Fibration P.π ∧
      ((WeakEquivalence i ∨ WeakEquivalence p) → trivialFibrations B P.π)

/-- A left Quillen bifunctor preserves colimits separately and satisfies the
pushout-product axiom of HTT Definition A.3.1.1. -/
def IsLeftQuillenBifunctor (F : A ⥤ B ⥤ D) : Prop :=
  (∀ X : A, PreservesColimits (F.obj X)) ∧
    (∀ K : B, PreservesColimits (F.flip.obj K)) ∧ PushoutProductModelAxiom F

variable {F : A ⥤ B ⥤ D} {G : Aᵒᵖ ⥤ D ⥤ B}

/-- The two model conditions for a parameterized adjunction are equivalent. -/
theorem pushoutProductModelAxiom_iff_pullbackComparison (a : F ⊣₂ G) :
    PushoutProductModelAxiom F ↔ PullbackComparisonModelAxiom G := by
  constructor
  · intro h X Y U V i p P hi hp
    refine ⟨(fibration_iff _).2 ?_, fun ht ↦ ?_⟩
    · rw [← trivialCofibrations_rlp]
      intro K L j hj
      let Q := Functor.PushoutObjObj.ofHasPushout F i j
      apply (a.hasLiftingProperty_iff Q P).1
      obtain ⟨hjc, hjw⟩ := (mem_trivialCofibrations_iff j).1 hj
      have hpp := (h i j Q hi hjc).2 (Or.inr hjw)
      have hpf := (fibration_iff p).1 hp
      rw [← trivialCofibrations_rlp] at hpf
      exact hpf _ hpp
    · rw [← cofibrations_rlp]
      intro K L j hj
      let Q := Functor.PushoutObjObj.ofHasPushout F i j
      apply (a.hasLiftingProperty_iff Q P).1
      obtain ⟨hpc, hpt⟩ := h i j Q hi ((cofibration_iff j).2 hj)
      rcases ht with hiw | hpw
      · have hpf := (fibration_iff p).1 hp
        rw [← trivialCofibrations_rlp] at hpf
        exact hpf _ (hpt (Or.inl hiw))
      · have hpf := (mem_trivialFibrations_iff p).2 ⟨hp, hpw⟩
        rw [← cofibrations_rlp] at hpf
        exact hpf _ ((cofibration_iff _).1 hpc)
  · intro h X Y K L i j P hi hj
    have hpc : Cofibration P.ι := (cofibration_iff _).2 (by
      rw [← trivialFibrations_llp]
      intro U V p hp
      let Q := Functor.PullbackObjObj.ofHasPullback G i p
      apply (a.hasLiftingProperty_iff P Q).2
      obtain ⟨hpf, hpw⟩ := (mem_trivialFibrations_iff p).1 hp
      have hqt := (h i p Q hi hpf).2 (Or.inr hpw)
      rw [← cofibrations_rlp] at hqt
      exact hqt _ ((cofibration_iff j).1 hj))
    refine ⟨hpc, fun ht ↦ ?_⟩
    rw [← fibrations_llp]
    intro U V p hp
    let Q := Functor.PullbackObjObj.ofHasPullback G i p
    apply (a.hasLiftingProperty_iff P Q).2
    obtain ⟨hqf, hqt⟩ := h i p Q hi ((fibration_iff p).2 hp)
    rcases ht with hiw | hjw
    · have hqp := hqt (Or.inl hiw)
      rw [← cofibrations_rlp] at hqp
      exact hqp _ ((cofibration_iff j).1 hj)
    · have hqp := (fibration_iff _).1 hqf
      rw [← trivialCofibrations_rlp] at hqp
      exact hqp _ ((mem_trivialCofibrations_iff j).2 ⟨hj, hjw⟩)

/-- Flipping the chosen pushout exchanges its two legs and retains its comparison map. -/
theorem pushoutProductModelAxiom_flip :
    PushoutProductModelAxiom F.flip ↔ PushoutProductModelAxiom F := by
  constructor
  · intro h X Y K L i j P hi hj
    obtain ⟨hc, ht⟩ := h j i P.flip hj hi
    exact ⟨hc, fun hf ↦ ht hf.symm⟩
  · intro h K L X Y j i P hj hi
    obtain ⟨hc, ht⟩ := h i j P.flip hi hj
    exact ⟨hc, fun hf ↦ ht hf.symm⟩

variable {H : Bᵒᵖ ⥤ D ⥤ A}

/-- With both right adjoints supplied, each pullback test characterizes the same
left Quillen bifunctor condition, including separate colimit preservation. -/
theorem leftQuillenBifunctor_iff_pullbackComparisons (a : F ⊣₂ G) (b : F.flip ⊣₂ H) :
    (IsLeftQuillenBifunctor F ↔ PullbackComparisonModelAxiom G) ∧
      (IsLeftQuillenBifunctor F ↔ PullbackComparisonModelAxiom H) := by
  have h : IsLeftQuillenBifunctor F ↔ PushoutProductModelAxiom F :=
    ⟨fun q ↦ q.2.2, fun q ↦
      ⟨fun X ↦ (a.adj X).leftAdjoint_preservesColimits,
        fun K ↦ (b.adj K).leftAdjoint_preservesColimits, q⟩⟩
  exact ⟨h.trans (pushoutProductModelAxiom_iff_pullbackComparison a),
    h.trans (pushoutProductModelAxiom_flip.symm.trans
      (pushoutProductModelAxiom_iff_pullbackComparison b))⟩

variable [MonoidalCategory B] [EnrichedOrdinaryCategory B A]
  {tensor : A ⥤ B ⥤ A} {cotensor : Bᵒᵖ ⥤ A ⥤ A}

/-- HTT A.3.1.6. The original tensor pushout-product axiom can be tested
on either the enriched-hom or the cotensor comparison map. -/
theorem enrichedModelLiftingCriteria (a : tensor ⊣₂ eHomFunctor B A)
    (b : tensor.flip ⊣₂ cotensor) :
    (IsLeftQuillenBifunctor tensor ↔ PullbackComparisonModelAxiom (eHomFunctor B A)) ∧
      (IsLeftQuillenBifunctor tensor ↔ PullbackComparisonModelAxiom cotensor) :=
  leftQuillenBifunctor_iff_pullbackComparisons a b

end HigherToposTheory
