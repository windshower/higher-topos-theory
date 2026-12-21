module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

/-!
# Transporting an adjunction along isomorphisms of its endpoints

An adjunction of quasicategories in the sense of
[HTT Definition 5.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358)
is a Cartesian and coCartesian correspondence whose endpoint comparisons are
categorical equivalences. Precomposing those comparisons with isomorphisms of
the endpoints keeps the same correspondence. This module has only the
interval-correspondence prerequisites, so light modules can use it.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (whiskerRight_snd)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem intervalFace_whisker {X Y : SSet.{u}} (f : X ⟶ Y) (i : Fin 2) :
    IntervalCorrespondence.intervalFace X i ≫ (f ▷ Δ[1]) =
      f ≫ IntervalCorrespondence.intervalFace Y i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem intervalEdge_whisker {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ (f ▷ Δ[1]) =
      IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Transport an adjunction through isomorphisms of its two endpoints. -/
theorem IsQuasicategoryLeftAdjoint.of_endpointIso
    {X Y X' Y' : SSet.{u}} [X'.Quasicategory] [Y'.Quasicategory]
    {f : X ⟶ Y} {g : Y ⟶ X} {f' : X' ⟶ Y'} {g' : Y' ⟶ X'}
    (h : IsQuasicategoryLeftAdjoint f g)
    (a : X' ≅ X) (b : Y' ≅ Y)
    (hf : a.hom ≫ f = f' ≫ b.hom) (hg : b.hom ≫ g = g' ≫ a.hom) :
    IsQuasicategoryLeftAdjoint f' g' := by
  obtain ⟨M, ⟨F, hF⟩, ⟨G, hG⟩⟩ := h
  let N : QuasicategoryAdjunction X' Y' := {
    total := M.total
    projection := M.projection
    source := a.hom ≫ M.source
    target := b.hom ≫ M.target
    sourceEquivalence := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) M.sourceEquivalence
    targetEquivalence := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) M.targetEquivalence
    sourceQuasicategory := inferInstance
    targetQuasicategory := inferInstance
    cartesian := M.cartesian
    cocartesian := M.cocartesian }
  have hSource : N.sourceInclusion = a.hom ≫ M.sourceInclusion := Category.assoc _ _ _
  have hTarget : N.targetInclusion = b.hom ≫ M.targetInclusion := Category.assoc _ _ _
  refine ⟨N, ⟨⟨(a.hom ▷ Δ[1]) ≫ F.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩,
    ⟨⟨(b.hom ▷ Δ[1]) ≫ G.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩⟩
  · change (a.hom ▷ Δ[1]) ≫ F.hom ≫ M.projection = _
    rw [F.over, whiskerRight_snd]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, F.atSource, hSource]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, F.atTarget, hTarget,
      ← Category.assoc, hf, Category.assoc]
  · rw [← Category.assoc, intervalEdge_whisker]
    exact hF _
  · change (b.hom ▷ Δ[1]) ≫ G.hom ≫ M.projection = _
    rw [G.over, whiskerRight_snd]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, G.atSource, hSource,
      ← Category.assoc, hg, Category.assoc]
  · rw [← Category.assoc, intervalFace_whisker, Category.assoc, G.atTarget, hTarget]
  · rw [← Category.assoc, intervalEdge_whisker]
    exact hG _

end

end HigherToposTheory
