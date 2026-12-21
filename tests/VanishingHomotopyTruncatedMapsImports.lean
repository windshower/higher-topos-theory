module

import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-! The narrow import exposes the hypotheses and conclusions used by a public caller. For a
connected object, maps from the cotensor with the zero-sphere to a discrete object do not
distinguish two maps that have the same evaluation at the base point. -/

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example {C : SSet.{u}} [C.Quasicategory] (hp : IsCartesianFibration (arrowEndpoint C 1))
    {t x : C _⦋0⦌} (ht : IsFinal C t) {f : Edge x t}
    (hf : IsNConnective (1 : WithBot (WithTop ℕ)) f)
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {a z T : C _⦋0⦌} {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge 0 ≫ q)
    (hT : IsTruncatedObject 0 T) (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk T)
    (g g' : HomotopyCategory.mk z ⟶ HomotopyCategory.mk a) (h : g ≫ homMk ev = g' ≫ homMk ev) :
    g ≫ φ = g' ≫ φ := by
  have hx : HasTrivialHomotopyGroup x 0 := hf.hasTrivialHomotopyGroup_source ht (by decide)
  obtain ⟨χ, rfl⟩ := hx.exists_sphereEvaluation_comp_eq hp ht hq hlim hev hT φ
  rw [← Category.assoc, h, Category.assoc]

example : List Lean.Name :=
  [``HasTrivialHomotopyGroup.map, ``hasTrivialHomotopyGroup_iff_of_trivialKanFibration,
    ``HasTrivialHomotopyGroup.bijective_sphereEvaluation_comp,
    ``IsLocalizationMorphism.bijective_homMk_comp, ``sphereEvaluationEdge_eq,
    ``simplicialOvercategoryProjection_overcategoryVertex]
