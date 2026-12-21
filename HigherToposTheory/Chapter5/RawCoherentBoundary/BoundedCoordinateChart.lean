module

import HigherToposTheory.Chapter1.CoherentBoundaryPaths

/-!
For a list of virtual source vertices followed by physical vertices, a path
carries its physical vertices and the marks of its virtual vertices. Marks are
bounded by every positive physical label in the list. This is what lets
composition preserve the union of paths.
-/

open CategoryTheory EnrichedCategory HigherToposTheory SSet
open scoped Simplicial

namespace BoundedCoordinateChart

universe u

private abbrev Ord (n : ℕ) := ULift.{u} (Fin (n + 1))
private abbrev Thick (n : ℕ) := SimplicialThickening (Ord.{u} n)

structure Chart (d n : ℕ) where
  color : Ord.{u} d →o Ord.{u} n
  marks : Ord.{u} d → Set (Ord.{u} n)
  source_of_mem {v k} : k ∈ marks v → color v = ⊥
  pos_of_mem {v k} : k ∈ marks v → ⊥ < k
  bounded {v k} : k ∈ marks v → ∀ w, ⊥ < color w → k ≤ color w
  monotone_marks {v w} : v ≤ w → color w = ⊥ → marks v ⊆ marks w

private def pathSet {d n : ℕ} (A : Chart.{u} d n) (S : Set (Ord.{u} d)) (y : Ord.{u} d) :
    Set (Ord.{u} n) :=
  A.color '' S ∪ {k | k ≤ A.color y ∧ ∃ v ∈ S, k ∈ A.marks v}

private def mapPath {d n : ℕ} (A : Chart.{u} d n) {x y : Thick.{u} d} (p : x ⟶ y) :
    SimplicialThickening.mk (A.color x.as) ⟶ SimplicialThickening.mk (A.color y.as) where
  I := pathSet A p.I y.as
  left := Or.inl (Set.mem_image_of_mem _ p.left)
  right := Or.inl (Set.mem_image_of_mem _ p.right)
  left_le k hk := by
    rcases hk with ⟨v, hv, rfl⟩ | ⟨_, v, hv, hkv⟩
    · exact A.color.monotone (p.left_le v hv)
    · rw [le_bot_iff.mp ((A.color.monotone (p.left_le v hv)).trans_eq (A.source_of_mem hkv))]
      exact bot_le
  le_right k hk := by
    rcases hk with ⟨v, hv, rfl⟩ | ⟨h, _⟩
    · exact A.color.monotone (p.le_right v hv)
    · exact h

private def mapPathFunctor {d n : ℕ} (A : Chart.{u} d n) (x y : Thick.{u} d) :
    (x ⟶ y) ⥤ (SimplicialThickening.mk (A.color x.as) ⟶
      SimplicialThickening.mk (A.color y.as)) where
  obj := mapPath A
  map f := InducedCategory.homMk (homOfLE (by
    have h := f.1.1.1
    rintro k (hk | ⟨hk, v, hv, hkv⟩)
    · exact Or.inl (Set.image_mono h hk)
    · exact Or.inr ⟨hk, v, h hv, hkv⟩))

private theorem mapPath_id {d n : ℕ} (A : Chart.{u} d n) (x : Thick.{u} d) :
    mapPath A (𝟙 x) = 𝟙 (SimplicialThickening.mk (A.color x.as)) := by
  apply SimplicialThickening.Path.ext
  change A.color '' {x.as} ∪ {k | k ≤ A.color x.as ∧ ∃ v ∈ ({x.as} : Set _), k ∈ A.marks v} = _
  change _ = ({A.color x.as} : Set (Ord.{u} n))
  rw [Set.image_singleton, Set.union_eq_left]
  rintro k ⟨hk, v, rfl, hkv⟩
  exact ((A.pos_of_mem hkv).not_ge (hk.trans_eq (A.source_of_mem hkv))).elim

private theorem mapPath_comp {d n : ℕ} (A : Chart.{u} d n) {x y z : Thick.{u} d}
    (p : x ⟶ y) (q : y ⟶ z) : mapPath A (p ≫ q) = mapPath A p ≫ mapPath A q := by
  apply SimplicialThickening.Path.ext
  change A.color '' (p.I ∪ q.I) ∪ {k | k ≤ A.color z.as ∧ ∃ v ∈ p.I ∪ q.I, k ∈ A.marks v} =
    (A.color '' p.I ∪ {k | k ≤ A.color y.as ∧ ∃ v ∈ p.I, k ∈ A.marks v}) ∪
      (A.color '' q.I ∪ {k | k ≤ A.color z.as ∧ ∃ v ∈ q.I, k ∈ A.marks v})
  rw [Set.image_union]
  ext k
  constructor
  · rintro ((hp | hq) | ⟨hk, v, hv | hv, hkv⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr (Or.inl hq)
    · by_cases hy : A.color y.as = ⊥
      · exact Or.inr (Or.inr ⟨hk, y.as, q.left, A.monotone_marks (p.le_right _ hv) hy hkv⟩)
      · exact Or.inl (Or.inr ⟨A.bounded hkv y.as (bot_lt_iff_ne_bot.mpr hy), v, hv, hkv⟩)
    · exact Or.inr (Or.inr ⟨hk, v, hv, hkv⟩)
  · rintro ((hp | ⟨hk, v, hv, hkv⟩) | (hq | ⟨hk, v, hv, hkv⟩))
    · exact Or.inl (Or.inl hp)
    · exact Or.inr ⟨hk.trans (A.color.monotone (SimplicialThickening.Path.le q)), v,
        Or.inl hv, hkv⟩
    · exact Or.inl (Or.inr hq)
    · exact Or.inr ⟨hk, v, Or.inr hv, hkv⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The map defined on each interval by adjoining its designated virtual coordinates. -/
def functor {d n : ℕ} (A : Chart.{u} d n) : EnrichedFunctor SSet.{u} (Thick.{u} d) (Thick.{u} n) where
  obj x := .mk (A.color x.as)
  map x y := nerveMap (mapPathFunctor A x y)
  map_id x := by
    ext q : 2
    ext v
    apply nerve.ext_of_isThin (C := SimplicialThickening.Path (A.color x.as) (A.color x.as))
    funext i
    exact mapPath_id A x
  map_comp x y z := by
    ext r : 2
    ext ⟨p, q⟩
    apply nerve.ext_of_isThin (C := SimplicialThickening.Path (A.color x.as) (A.color z.as))
    funext i
    exact mapPath_comp A (p.obj i) (q.obj i)

/-- Restrict a chart along any order map of the indexing simplex. -/
def pre {c d n : ℕ} (A : Chart.{u} d n) (f : Ord.{u} c →o Ord.{u} d) : Chart.{u} c n where
  color := A.color.comp f
  marks v := A.marks (f v)
  source_of_mem := A.source_of_mem
  pos_of_mem := A.pos_of_mem
  bounded h w := A.bounded h (f w)
  monotone_marks h := A.monotone_marks (f.monotone h)

private theorem mapPath_pre {c d n : ℕ} (A : Chart.{u} d n) (f : Ord.{u} c →o Ord.{u} d)
    {x y : Thick.{u} c} (p : x ⟶ y) :
    mapPath (pre A f) p = mapPath A ((SimplicialThickening.functorMap f x y).obj p) := by
  apply SimplicialThickening.Path.ext
  change (A.color.comp f) '' p.I ∪ {k | k ≤ A.color (f y.as) ∧ ∃ v ∈ p.I, k ∈ A.marks (f v)} =
    A.color '' (f '' p.I) ∪ {k | k ≤ A.color (f y.as) ∧ ∃ v ∈ f '' p.I, k ∈ A.marks v}
  rw [Set.image_image]
  ext k
  constructor
  · rintro (h | ⟨hk, v, hv, hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hk, f v, Set.mem_image_of_mem _ hv, hm⟩
  · rintro (h | ⟨hk, _, ⟨v, hv, rfl⟩, hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hk, v, hv, hm⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem functor_pre {c d n : ℕ} (A : Chart.{u} d n) (f : Ord.{u} c →o Ord.{u} d) :
    functor (pre A f) = EnrichedFunctor.comp SSet (SimplicialThickening.functor f) (functor A) := by
  refine EnrichedFunctor.ext SSet (F := functor (pre A f)) (G := EnrichedFunctor.comp SSet
    (SimplicialThickening.functor f) (functor A)) (fun _ ↦ rfl) ?_
  intro x y
  change (functor (pre A f)).map x y ≫ 𝟙 _ = _
  rw [Category.comp_id]
  ext q : 2
  ext p
  apply nerve.ext_of_isThin (C := SimplicialThickening.Path (A.color (f x.as)) (A.color (f y.as)))
  funext i
  exact mapPath_pre A f (p.obj i)

/-- The endpoint coordinate is the union of physical occurrences and virtual marks. -/
theorem endpoint_coordinate {d n : ℕ} (A : Chart.{u} d n) {x y : Thick.{u} d} (hy : A.color y.as = ⊤)
    (p : x ⟶ y) (k : Ord.{u} n) :
    k ∈ (mapPath A p).I ↔ (∃ v ∈ p.I, A.color v = k) ∨ ∃ v ∈ p.I, k ∈ A.marks v := by
  change (_ ∨ (k ≤ A.color y.as ∧ _)) ↔ _
  rw [hy, iff_true_intro le_top, true_and]
  rfl

/-- An upper facial coordinate is forced by the first virtual vertex. -/
theorem endpoint_upper {d n : ℕ} (A : Chart.{u} d n) {x y : Thick.{u} d}
    (hy : A.color y.as = ⊤) (p : x ⟶ y) {k : Ord.{u} n} (h : k ∈ A.marks x.as) :
    k ∈ (mapPath A p).I :=
  (endpoint_coordinate A hy p k).2 (Or.inr ⟨x.as, p.left, h⟩)

/-- A lower facial coordinate is absent if all vertices omit it in both roles. -/
theorem endpoint_lower {d n : ℕ} (A : Chart.{u} d n) {x y : Thick.{u} d}
    (hy : A.color y.as = ⊤) (p : x ⟶ y) {k : Ord.{u} n}
    (hp : ∀ v, A.color v ≠ k) (hv : ∀ v, k ∉ A.marks v) :
    k ∉ (mapPath A p).I := by
  rw [endpoint_coordinate A hy p k]
  rintro (⟨v, _, h⟩ | ⟨v, _, h⟩)
  · exact hp v h
  · exact hv v h

end BoundedCoordinateChart
