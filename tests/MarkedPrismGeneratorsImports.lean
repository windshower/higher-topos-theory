import HigherToposTheory.Chapter3.MarkedPrismGenerators

/-!
Import checks for HTT Proposition 3.1.1.5.
See `Examples/MarkedPrismGenerators.lean` for witnesses.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet HigherToposTheory
  HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedPrismGeneratorsImportTests

noncomputable section

/-! ### The classes -/

-- (2′): the prism `((∂Δⁿ)♭ × (Δ¹)♯) ∪ ((Δⁿ)♭ × {1}♯) ⊆ (Δⁿ)♭ × (Δ¹)♯`, with the marking induced
-- from the product.
example (n : ℕ) : markedPrismInclusions.{u} (markedPrismInclusion (flat.obj Δ[n]) (boundary n)) :=
  ⟨n⟩

example (n : ℕ) : (markedPrism (flat.obj Δ[n]) (boundary n)).obj =
    ((boundary n).unionProd terminalEndpoint.{u} : SSet.{u}) :=
  rfl

example (n : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ ((boundary n).unionProd terminalEndpoint.{u} : SSet.{u})) :
    e ∈ (markedPrism (flat.obj Δ[n]) (boundary n)).marked ↔
      e ≫ ((boundary n).unionProd terminalEndpoint).ι ∈ (flat.obj Δ[n] ⊗ sharp.obj Δ[1]).marked :=
  Iff.rfl

-- (2″): the same prism on any simplicial subset `A ⊆ B`.
example {B : SSet.{u}} (A : B.Subcomplex) :
    relativeMarkedPrismInclusions.{u} (markedPrismInclusion (flat.obj B) A) :=
  ⟨(⟨B, A⟩ : Σ B : SSet.{u}, B.Subcomplex)⟩

example {B : SSet.{u}} (A : B.Subcomplex) :
    Arrow.mk (markedPrismInclusion (flat.obj B) A) ≅
      Arrow.mk (flat.map A.ι) □ Arrow.mk (sharp.map terminalEndpoint.ι) :=
  markedPrismInclusionIso A

/-! ### The retractions -/

-- The source's retraction `(m, i) ↦ n` if `(m, i) = (n - 1, 1)`, else `m`, in the Book's indexing
-- of `Δⁿ⁺¹`.
example (n : ℕ) : lastHornFold n ((Fin.last n).castSucc, 1) = Fin.last (n + 1) := by
  simp [lastHornFold_apply]

example (n : ℕ) (a : Fin (n + 2)) (h : a ≠ (Fin.last n).castSucc) (i : Fin 2) :
    lastHornFold n (a, i) = a := by
  simp [lastHornFold_apply, h]

-- Each last horn inclusion is a retract of the prism on it.
example (n : ℕ) :
    RetractArrow (lastHornInclusion.{u} n)
      (markedPrismInclusion (stdSimplexFinalEdgeMarked n) Λ[n + 1, Fin.last (n + 1)]) :=
  lastHornPrismRetract n

/-! ### Proposition 3.1.1.5 -/

example : weakSaturation.{u} markedPrismInclusions.{u} ≤
    weakSaturation.{u} (innerHornGenerators ⊔ lastHornGenerators) :=
  weakSaturation_markedPrismInclusions_le_innerAndLastHornSaturation

example : relativeMarkedPrismInclusions.{u} ≤
    weakSaturation.{u} (innerHornGenerators ⊔ lastHornGenerators) :=
  relativeMarkedPrismInclusions_le_innerAndLastHornSaturation

end

end MarkedPrismGeneratorsImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.weakSaturation_relativeMarkedPrismInclusions,
  ``HigherToposTheory.MarkedSSet.weakSaturation_lastHornGenerators_le,
  ``HigherToposTheory.MarkedSSet.weakSaturation_markedPrismInclusions_le_innerAndLastHornSaturation,
  ``HigherToposTheory.MarkedSSet.relativeMarkedPrismInclusions_le_innerAndLastHornSaturation,
  ``HigherToposTheory.MarkedSSet.relativeMarkedPrismInclusions_le_markedAnodyne,
  ``HigherToposTheory.MarkedSSet.lastHornInclusionZeroRetract,
  ``HigherToposTheory.MarkedSSet.lastHornPrismRetract,
  ``HigherToposTheory.MarkedSSet.markedPrismInclusionIso]

example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.markedPrismInclusions_le_relativeMarkedPrismInclusions,
  ``HigherToposTheory.MarkedSSet.isPushout_markedPrism]

-- The attaching map of the cell filtration and the `ℕ`-indexed composition, shared with
-- HTT Lemma 3.2.1.9.
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.skeletonAttach,
  ``HigherToposTheory.MarkedSSet.skeletonAttach_mem_range_l,
  ``HigherToposTheory.MarkedSSet.mem_skeletonOfMono_succ,
  ``HigherToposTheory.MarkedSSet.skeletonAttach_injective,
  ``HigherToposTheory.MarkedSSet.skeletonAttach_app_mem,
  ``HigherToposTheory.MarkedSSet.preimage_unionProd_ιSigmaStdSimplex,
  ``HigherToposTheory.MarkedSSet.range_skeletonAttach_unionProd_le,
  ``HigherToposTheory.MarkedSSet.range_skeletonAttach_le,
  ``HigherToposTheory.MarkedSSet.comapHomOfLE_iSup_mem_of_succ,
  ``HigherToposTheory.MarkedSSet.comapHom_mem_of_iSup_eq_top]
