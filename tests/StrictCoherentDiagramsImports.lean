import HigherToposTheory

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.TopologicalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev E := WalkingIdempotent.{0}
private abbrev End := ULift.{0} WalkingIdempotentEnd
private abbrev target := discreteTopologicalCategory E

private def arrow (e : End) : Idem.{0} _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star End) (X₁ := SingleObj.star End) e

-- The strict identity diagram retains the nontrivial idempotent edge.
example :
    (coherentDiagramOfEnriched (𝟙 target)).app (op ⦋1⦌)
        (arrow ⟨WalkingIdempotentEnd.idempotent⟩) ≠
      (coherentDiagramOfEnriched (𝟙 target)).app (op ⦋1⦌)
        (arrow ⟨WalkingIdempotentEnd.identity⟩) := by
  rw [coherentDiagramOfEnriched_id]
  intro h
  have h' := ((isIso_iff_bijective
    ((discreteTopologicalNerveIso E).hom.app (op ⦋1⦌))).1 inferInstance).injective h
  have hh := congrArg (fun s : Idem.{0} _⦋1⦌ ↦ (s.map' 0 1 : End)) h'
  exact (by decide : WalkingIdempotentEnd.idempotent ≠ .identity) (congrArg ULift.down hh)

example : List Lean.Name :=
  [``strictDiagramEnrichment_map_apply, ``coherentDiagramOfStrict,
    ``coherentDiagramPostcomposition_isCategoricalEquivalence, ``exists_coherentDiagramLift]
