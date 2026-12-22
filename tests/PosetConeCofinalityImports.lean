module

import HigherToposTheory.Chapter7.PosetConeCofinality

/-!
A `module` import of `HigherToposTheory.Chapter7.PosetConeCofinality` exposes cocones over subsets
of a partially ordered set and the two criteria for a change of the index set.
-/

open CategoryTheory HigherToposTheory SSet
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)

universe u

example : List Lean.Name :=
  [``posetCocone_inl, ``posetCocone_inr, ``posetCommaIso_evaluation,
    ``isColimitDiagram_inducedCommaCone_iff_posetCocone, ``isColimitDiagram_posetCocone_congr,
    ``isLimitDiagram_posetCone_congr, ``small_nerve_op,
    ``isLimitDiagram_posetCone_comp_iff_of_embedding,
    ``isColimitDiagram_posetCocone_comp_iff_of_embedding, ``isPointwiseRightKan_posetObjProp_iff]

variable {P : Type u} [PartialOrder P] {C : SSet.{u}} [C.Quasicategory] (F : nerve Pᵒᵖ ⟶ C)

-- Fibres that are directed downwards: a set closed under binary infima is cofinal in the sieve that
-- it generates.
example {P' : Type u} [SemilatticeInf P'] (F : nerve P'ᵒᵖ ⟶ C) {Q : P' → Prop} {u : P'}
    (hQ : ∀ a b, Q a → Q b → Q (a ⊓ b)) :
    IsLimitDiagram (posetCone Q u ≫ F) ↔
      IsLimitDiagram (posetCone (fun b ↦ ∃ a ≤ u, Q a ∧ b ≤ a) u ≫ F) :=
  isLimitDiagram_posetCone_iff_of_subset F (fun a ha h ↦ ⟨a, ha, h, le_rfl⟩)
    fun _ _ h ↦ ⟨h, .inr fun a ha b hb ↦ ⟨a ⊓ b, ⟨inf_le_left.trans ha.1, hQ a b ha.2.1 hb.2.1,
      le_inf ha.2.2 hb.2.2⟩, inf_le_left, inf_le_right⟩⟩

-- A least element `v` of `Q` above `u` computes the colimit, by a set with one element.
example {Q : P → Prop} {u v : P} (hv : Q v) (huv : u ≤ v) (hmin : ∀ a, u ≤ a → Q a → v ≤ a) :
    IsColimitDiagram (posetCocone (· = v) u ≫ F) ↔ IsColimitDiagram (posetCocone Q u ≫ F) :=
  isColimitDiagram_posetCocone_iff_of_subset F (fun _ _ h ↦ h ▸ hv)
    fun b hb hQ ↦ ⟨⟨v, huv, rfl, hmin b hb hQ⟩, .inl fun _ ha _ ha' ↦
      ⟨v, ⟨huv, rfl, hmin b hb hQ⟩, ha.2.1.le, ha'.2.1.le⟩⟩

-- A diagram is a left Kan extension from the complement of `{u}` if and only if its value at `u` is
-- the colimit of the values at the larger elements.
example (u : P) : IsPointwiseLeftKan (posetObjProp (· ≠ u)) F ↔
    IsColimitDiagram (posetCocone (· ≠ u) u ≫ F) :=
  (isPointwiseLeftKan_posetObjProp_iff _ F).trans
    ⟨fun h ↦ h u fun h ↦ h rfl, fun h _ hv ↦ (not_not.1 hv) ▸ h⟩
