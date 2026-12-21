module

import HigherToposTheory.Chapter1.ProjectiveCofibrantSpans
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices

/-! The two vertices give different cofibration legs. Collapsing the 1-simplex
fails either leg test, even though the apex and the other leg are cofibrant. -/

open CategoryTheory Limits HomotopicalAlgebra SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.ProjectiveCofibrantSpans

private abbrev edge₀ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ 0
private abbrev edge₁ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ 1
private abbrev collapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private theorem distinctEndpoints : edge₀ ≠ edge₁ := by
  intro h
  have h' := stdSimplex.{0}.map_injective h
  have h'' := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) h'
  exact absurd h'' (by decide)

private theorem not_mono_collapse : ¬ Mono collapse := by
  intro _
  exact distinctEndpoints ((cancel_mono collapse).mp (stdSimplex.isTerminalObj₀.hom_ext _ _))

example :
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory WalkingSpan
    IsCofibrant (span edge₀ edge₁) ∧ edge₀ ≠ edge₁ ∧
      ¬ IsCofibrant (span collapse (𝟙 Δ[1])) ∧
      ¬ IsCofibrant (span (𝟙 Δ[1]) collapse) := by
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory WalkingSpan
  have hProjective := projectiveKanQuillenModelCategory_cofibrations WalkingSpan
  have hCofibration : ∀ {A B : SSet.{0}} (p : A ⟶ B), Cofibration p ↔ Mono p :=
    fun p ↦ SSet.modelCategoryQuillen.cofibration_iff p
  have hApex : IsCofibrant (Δ[0] : SSet.{0}) := (hCofibration _).mpr inferInstance
  refine ⟨(isProjectivelyCofibrant_span_iff hProjective _ _).mpr
    ⟨hApex, (hCofibration _).mpr inferInstance, (hCofibration _).mpr inferInstance⟩,
    distinctEndpoints, ?_, ?_⟩
  · intro h
    exact not_mono_collapse ((hCofibration _).mp
      ((isProjectivelyCofibrant_span_iff hProjective _ _).mp h).2.1)
  · intro h
    exact not_mono_collapse ((hCofibration _).mp
      ((isProjectivelyCofibrant_span_iff hProjective _ _).mp h).2.2)

private abbrev pointId := 𝟙 (Δ[0] : SSet.{0})

private def pointToEndpointSpan : span pointId pointId ⟶ span edge₀ edge₁ :=
  spanHomMk pointId edge₀ edge₁ (by simp [pointId]) (by simp [pointId])

-- Resolve the two endpoint simplices by two genuinely different maps from points.
-- Their colimit comparison is the pushout comparison of the original legs.
example :
    letI := kanQuillenModelCategory.{0}
    WeakEquivalence (colimit.desc (span pointId pointId)
      ((Cocone.precompose pointToEndpointSpan).obj
        (PushoutCocone.mk (pushout.inl edge₀ edge₁) (pushout.inr edge₀ edge₁)
          (pushout.condition (f := edge₀) (g := edge₁))))) := by
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory WalkingSpan
  have hProjective := projectiveKanQuillenModelCategory_cofibrations WalkingSpan
  have hCofibration : ∀ {A B : SSet.{0}} (p : A ⟶ B), Cofibration p ↔ Mono p :=
    fun p ↦ SSet.modelCategoryQuillen.cofibration_iff p
  have hApex : IsCofibrant (Δ[0] : SSet.{0}) := (hCofibration _).mpr inferInstance
  have hLeft : IsCofibrant (Δ[1] : SSet.{0}) := (hCofibration _).mpr inferInstance
  have hRight : Cofibration edge₁ := (hCofibration _).mpr inferInstance
  let sq := IsPushout.of_hasPushout edge₀ edge₁
  have h := isHomotopyPushout_of_isPushout sq (Or.inl ⟨hApex, hLeft⟩)
  apply (isHomotopyPushout_iff_projectiveColimit hProjective sq.toCommSq).mp h
    (span pointId pointId) pointToEndpointSpan
  · exact (isProjectivelyCofibrant_span_iff hProjective _ _).mpr
      ⟨hApex, inferInstance, inferInstance⟩
  · apply (diagramWeakEquivalences_iff _).mpr
    rintro (_ | _ | _)
    · exact inferInstanceAs (WeakEquivalence pointId)
    · exact (weakEquivalence_iff edge₀).mpr (simplicialGeometricWeakEquivalences_stdSimplex _)
    · exact (weakEquivalence_iff edge₁).mpr (simplicialGeometricWeakEquivalences_stdSimplex _)

end HigherToposTheory.Examples.ProjectiveCofibrantSpans
