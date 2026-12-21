module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedCoordinateChart
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths

open CategoryTheory EnrichedCategory HigherToposTheory SSet
open HigherToposTheory.CoherentBoundary BoundedCoordinateChart
open scoped Simplicial

namespace BoundedChartBoundary

universe u

noncomputable section

private abbrev Thick (d : ℕ) := SimplicialThickening (ULift.{u} (Fin (d + 1)))

/-- A chart factors through the actual Book boundary model if each long
interval has a cubical coordinate forced to one or to zero. -/
def TakesBoundary {d m : ℕ} (A : BoundedCoordinateChart.Chart.{u} d (m + 1)) : Prop :=
  ∀ x y, A.color x = ⊥ → A.color y = ⊤ →
    (∃ k : Vertices.{u} m, ⊥ < k ∧ k < ⊤ ∧ k ∈ A.marks x) ∨
    (∃ k : Vertices.{u} m, ⊥ < k ∧ k < ⊤ ∧ (∀ v, A.color v ≠ k) ∧ ∀ v, k ∉ A.marks v)

private theorem map_le {d m : ℕ} (A : BoundedCoordinateChart.Chart.{u} d (m + 1))
    (hA : TakesBoundary A) (x y : Thick.{u} d) :
    Subcomplex.range ((BoundedCoordinateChart.functor A).map x y) ≤ TauCeti.hornHom ⊥ (A.color x.as) (A.color y.as) := by
  by_cases h : A.color x.as = ⊥ ∧ A.color y.as = ⊤
  · rcases hA x.as y.as h.1 h.2 with ⟨k, hk₀, hk₁, hmark⟩ | ⟨k, hk₀, hk₁, hcolor, hmark⟩
    · rintro q _ ⟨p, rfl⟩
      unfold TauCeti.hornHom
      rw [ite_eq_left h]
      apply (TauCeti.mem_hornPaths_iff _ _).2
      exact Or.inr ⟨k, h.1 ▸ hk₀, h.2 ▸ hk₁,
        BoundedCoordinateChart.endpoint_upper A h.2 (p.obj 0) hmark⟩
    · rintro q _ ⟨p, rfl⟩
      exact TauCeti.mem_hornHom_of_notMem (h.1 ▸ hk₀) (h.2 ▸ hk₁) hk₀.ne'
        (BoundedCoordinateChart.endpoint_lower A h.2 (p.obj (Fin.last _)) hcolor hmark)
  · rw [TauCeti.hornHom_eq_top _ h]
    exact le_top

set_option backward.isDefEq.respectTransparency false in
/-- A witness that the label of every chart classified by one of these
facial tests is determined by the original boundary. -/
def lift {d m : ℕ} (A : BoundedCoordinateChart.Chart.{u} d (m + 1)) (hA : TakesBoundary A) :
    EnrichedFunctor SSet.{u} (Thick.{u} d) (pathModel.{u} m) where
  obj x := ⟨A.color x.as⟩
  map x y := Subcomplex.lift _ (map_le A hA x y)
  map_id x := by
    apply (cancel_mono (TauCeti.hornHom (⊥ : Vertices.{u} m) (A.color x.as) (A.color x.as)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, TauCeti.HornThickening.eId_ι]
    exact ((BoundedCoordinateChart.functor A)).map_id x
  map_comp x y z := by
    apply (cancel_mono (TauCeti.hornHom (⊥ : Vertices.{u} m) (A.color x.as) (A.color z.as)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.assoc, TauCeti.HornThickening.eComp_ι,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Subcomplex.lift_ι,
      Subcomplex.lift_ι]
    exact ((BoundedCoordinateChart.functor A)).map_comp x y z

set_option backward.isDefEq.respectTransparency false in
theorem lift_comp {d m : ℕ} (A : BoundedCoordinateChart.Chart.{u} d (m + 1)) (hA : TakesBoundary A) :
    EnrichedFunctor.comp SSet (lift A hA) (pathInclusion m) = (BoundedCoordinateChart.functor A) := by
  refine EnrichedFunctor.ext SSet (F := EnrichedFunctor.comp SSet (lift A hA) (pathInclusion m))
    (G := (BoundedCoordinateChart.functor A)) (fun _ ↦ rfl) ?_
  intro x y
  change (Subcomplex.lift _ (map_le A hA x y) ≫ (TauCeti.hornHom ⊥ (A.color x.as)
    (A.color y.as)).ι) ≫ 𝟙 _ = _
  rw [Category.comp_id, Subcomplex.lift_ι]

end

end BoundedChartBoundary
