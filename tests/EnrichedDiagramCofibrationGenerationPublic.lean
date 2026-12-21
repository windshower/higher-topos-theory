module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra MorphismProperty
open HigherToposTheory (EnrichedTensors EnrichedCotensors EnrichedFunctorCategory weakSaturation)
open HigherToposTheory.EnrichedFunctorCategory

universe u v w a h

/-- Use the actual model structures of A.3.3.2 and the full enriched
free family on the original coefficient maps. -/
example {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    {C : Type w} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
    [EnrichedOrdinaryCategory V A] [ModelCategory A] [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    ∃ P : ModelCategory (EnrichedFunctorCategory V C A),
      (letI := P; cofibrations (EnrichedFunctorCategory V C A)) =
        weakSaturation.{w} (evaluationGenerators (fun x : C ↦ T.freeEvaluation x) (cofibrations A)) ∧
      projectiveCofibrations (V := V) (C := C) (A := A) ≤ injectiveCofibrations ∧
      injectiveFibrations (V := V) (C := C) (A := A) ≤ projectiveFibrations := by
  obtain ⟨P, _, _, _, _, _, _, hP, _⟩ := exists_enrichedDiagramModelStructures (C := C) T S hV hT I J hI hJ
  exact ⟨P, enrichedDiagramCofibrationGeneration T S hV hT P hP.1 I hI⟩
