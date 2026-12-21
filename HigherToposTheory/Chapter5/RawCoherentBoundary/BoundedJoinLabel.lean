module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedCoordinateChart
import LeanFormalizations.Quasicategories.NerveJoin
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open HigherToposTheory.CoherentBoundary BoundedCoordinateChart
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join

namespace BoundedJoinLabel

universe u

noncomputable section

private abbrev Mask (m : ℕ) := Set (ULift.{u} (Fin m))
private abbrev Physical (m : ℕ) := ULift.{u} (Fin (m + 1))
private abbrev Label (m : ℕ) := Join (Mask.{u} m) (Physical.{u} m)

private def color {m : ℕ} (x : Label.{u} m) : Vertices.{u} m := by
  cases x with
  | left _ => exact ⊥
  | right k => exact ⟨k.down.succ⟩

private def marks {m : ℕ} (x : Label.{u} m) : Set (Vertices.{u} m) := by
  cases x with
  | left S => exact interiorVertex '' S
  | right _ => exact ∅

private theorem color_mono {m : ℕ} {s t : Label.{u} m} (f : s ⟶ t) : color s ≤ color t := by
  induction f using Join.homInduction with
  | left s t f => exact bot_le
  | right s t f =>
    change s.down.succ ≤ t.down.succ
    exact Fin.succ_le_succ_iff.mpr (show s ≤ t from leOfHom f)
  | edge s t => exact bot_le

private theorem marks_source {m : ℕ} {s : Label.{u} m} {k : Vertices.{u} m}
    (hk : k ∈ marks s) : color s = ⊥ := by
  cases s with
  | left => rfl
  | right => exact hk.elim

private theorem marks_pos {m : ℕ} {s : Label.{u} m} {k : Vertices.{u} m}
    (hk : k ∈ marks s) : ⊥ < k := by
  cases s with
  | left S =>
    obtain ⟨i, _, rfl⟩ := hk
    exact (interiorVertex_bounds i).1
  | right => exact hk.elim

private theorem marks_mono {m : ℕ} {s t : Label.{u} m} (f : s ⟶ t)
    (ht : color t = ⊥) : marks s ⊆ marks t := by
  induction f using Join.homInduction with
  | left s t f => exact Set.image_mono (leOfHom f)
  | right s t f => exact Set.empty_subset _
  | edge s t =>
    have hh := congrArg (fun k : Vertices.{u} m ↦ k.down.val) ht
    change t.down.val + 1 = 0 at hh
    omega

/-- The virtual marks of every vertex of a bounded simplex are bounded by
every positive color of that simplex. -/
def bounded (m : ℕ) : (nerve (Label.{u} m)).Subcomplex where
  obj _ := {σ | ∀ v k, k ∈ marks (σ.obj v) → ∀ w, ⊥ < color (σ.obj w) → k ≤ color (σ.obj w)}
  map f σ h := by
    intro v k hk w hw
    exact h (f.unop.toOrderHom v) k hk (f.unop.toOrderHom w) hw

/-- The exact coherent realization chart for each bounded simplex. -/
def chart {m d : ℕ} (σ : (bounded.{u} m : SSet.{u}) _⦋d⦌) :
    BoundedCoordinateChart.Chart.{u} d (m + 1) where
  color :=
    { toFun v := color (σ.val.obj v.down)
      monotone' := fun _ _ h ↦ color_mono (σ.val.map (homOfLE h)) }
  marks v := marks (σ.val.obj v.down)
  source_of_mem := marks_source
  pos_of_mem := marks_pos
  bounded h w := σ.prop _ _ h w.down
  monotone_marks h := marks_mono (σ.val.map (homOfLE h))

/-- The bounded join labels actual coherent simplices. -/
def toCoherentNerve (m : ℕ) :
    (bounded.{u} m : SSet.{u}) ⟶ simplicialNerveFunctor.obj
      (cosimplicialThickening.obj ⦋m + 1⦌) where
  app _ := TypeCat.ofHom fun σ ↦ BoundedCoordinateChart.functor (chart σ)
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro σ
    change BoundedCoordinateChart.functor (chart (((bounded m : SSet).map f) σ)) =
      EnrichedFunctor.comp SSet (SimplicialThickening.functor f.unop.toOrderHom.uliftMap)
        (BoundedCoordinateChart.functor (chart σ))
    exact BoundedCoordinateChart.functor_pre (chart σ) f.unop.toOrderHom.uliftMap

end

end BoundedJoinLabel
