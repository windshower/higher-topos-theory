module

import HigherToposTheory.Chapter7.StrictSheafPresentations

/-!
Import and exposure check for `HigherToposTheory.Chapter7.StrictSheafPresentations`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``exists_strictPresheafDiagram_areHomotopic,
  ``isSheaf_iff_of_areHomotopic,
  ``exists_strictSheaf_iso,
  ``exists_strictSheaf_edges]

-- The strict diagram can replace the given one in a question which is invariant under equivalence.
example {P : Type (u + 1)} [PartialOrder P] {B : Type u} [PartialOrder B] (φ : P ≃o B)
    (Q : (nerve Pᵒᵖ ⟶ spaces.{u}) → Prop) (hQ : ∀ F F', AreHomotopic F F' → Q F' → Q F)
    (h : ∀ (G : Bᵒᵖ ⥤ SSet.{u}) (hG : ∀ V, (G.obj V).KanComplex),
      Q (strictPresheafDiagram φ G hG)) (F : nerve Pᵒᵖ ⟶ spaces.{u}) : Q F := by
  obtain ⟨G, hG, e⟩ := exists_strictPresheafDiagram_areHomotopic φ F
  exact hQ _ _ e (h G hG)

-- The strict presheaf satisfies strict descent for open covers, and the morphisms can be composed
-- with those of a given object `t` of `Shv(X)`.
example {X : Type u} [TopologicalSpace X]
    (F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ (G : (Opens X)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ V, (G.obj V).KanComplex)
      (hs : IsSheaf (strictPresheafDiagramOfSpace G hG)),
      IsSimplicialPresheafSheaf
          (fun (U : Opens X) (S : Set (Opens X)) ↦ (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)) G ∧
        (Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk (sheafOfDiagram _ hs)) →
          Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk F)) := by
  obtain ⟨G, hG, hs, ⟨i⟩⟩ := exists_strictSheaf_iso F
  exact ⟨G, hG, hs, (isSimplicialPresheafSheaf_iff_isSheaf _ G hG).2 hs,
    fun ⟨f⟩ ↦ ⟨f ≫ i.inv⟩⟩
