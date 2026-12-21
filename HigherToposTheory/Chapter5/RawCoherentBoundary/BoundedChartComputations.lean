module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinLabel
import all HigherToposTheory.Chapter5.RawCoherentBoundary.RawConeMaximum
import all HigherToposTheory.Chapter5.RawCoherentBoundary.RawFillerComparisons

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open HigherToposTheory.CoherentBoundary HigherToposTheory.CoherentBoundaryHomotopy
open HigherToposTheory.CoherentNerveBoundaryFillers
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

namespace BoundedChartComputations

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev Chart := BoundedCoordinateChart.Chart.{u}
private abbrev Th (d : ℕ) := cosimplicialThickening.{u}.obj ⦋d⦌
private abbrev ord (d : ℕ) := BoundedCoordinateChart.Ord.{u} d
private abbrev F {d n : ℕ} (A : Chart.{u} d n) : Th d ⟶ Th n := BoundedCoordinateChart.functor A
private abbrev start (r : ℕ) := RawConeMaximum.start.{u} r
private abbrev tip (r : ℕ) := RawConeMaximum.tip.{u} r

/-- Without virtual marks the chart is the ordinary thickening of its color map. -/
theorem chart_no_marks {d n : ℕ} (A : Chart.{u} d n) (h : ∀ v, A.marks v = ∅) :
    F A = SimplicialThickening.functor A.color := by
  refine EnrichedFunctor.ext SSet (F := F A) (G := SimplicialThickening.functor A.color)
    (fun _ ↦ rfl) ?_
  intro x y
  change (F A).map x y ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply SSet.hom_ext
  intro q
  apply ConcreteCategory.hom_ext
  intro p
  apply nerve.ext_of_isThin (C := SimplicialThickening.Path (A.color x.as) (A.color y.as))
  funext k
  apply SimplicialThickening.Path.ext
  change A.color '' (p.obj k).I ∪ {l | l ≤ A.color y.as ∧ ∃ v ∈ (p.obj k).I, l ∈ A.marks v} =
    A.color '' (p.obj k).I
  simp [h]

private theorem transport_path {n : ℕ} {a b c d : Th.{u} n} (ha : a = c) (hb : b = d)
    {q : SimplexCategoryᵒᵖ} (p : (a ⟶[SSet.{u}] b).obj q) (j : Fin (q.unop.len+1)) :
    (((eqToHom (by rw [ha,hb]) : (a ⟶[SSet.{u}] b) ⟶ (c ⟶[SSet.{u}] d)).app q p).obj j).I =
      (p.obj j).I := by
  subst c d
  rfl

/-- The only physical occurrence in a standard cone probe is the tip.
On its full Hom, the chart is the given mask chain evaluated at the
maximum source vertex belonging to each selected path. -/
theorem terminal_hom {m r : ℕ} (σ : (simplicialCube.{u} m) _⦋r⦌)
    (A : Chart.{u} (r+1) (m+1))
    (hcolor : ∀ v : Fin (r+1), A.color ⟨v.castSucc⟩ = ⊥)
    (htip : A.color ⟨Fin.last (r+1)⟩ = ⊤)
    (hmarks : ∀ v : Fin (r+1), A.marks ⟨v.castSucc⟩ = interiorVertex '' σ.obj v)
    (hmarkTip : A.marks ⟨Fin.last (r+1)⟩ = ∅) :
    homMap (A := Th (r+1)) (B := Th (m+1)) (F A) (a := start r) (b := tip r)
      (c := (⟨⊥⟩ : Th (m+1))) (d := (⟨⊤⟩ : Th (m+1)))
      (congrArg SimplicialThickening.mk (hcolor 0)) (congrArg SimplicialThickening.mk htip) =
      RawConeMaximum.maximum r ≫ SSet.yonedaEquiv.symm σ ≫ (endpointCubeIso m).inv := by
  apply (cancel_mono (endpointCubeIso m).hom).1
  rw [Category.assoc (RawConeMaximum.maximum r), Category.assoc (SSet.yonedaEquiv.symm σ),
    Iso.inv_hom_id, Category.comp_id]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro p
  apply nerve.ext_of_isThin
  funext j
  ext k
  let P := p.obj j
  let s := MixedPathQuotient.pathPrefix P
  let l := s.finset.max' s.nonempty
  have hl : l ∈ s.finset := Finset.max'_mem _ _
  have hle (v : ord r) (hv : v ∈ s.finset) : v ≤ l := Finset.le_max' _ _ hv
  have hlp : ULift.up l.down.castSucc ∈ P.I := (MixedPathQuotient.mem_prefix P _).1 hl
  have hs : ((RawConeMaximum.maximum r).app (op ⦋d⦌) p) j = l.down :=
    subdivisionLastVertex_apply ((MixedPathQuotient.chain (0 : Fin (r+1))).app _ p) j
  have hy : ((SSet.yonedaEquiv.symm σ).app (op ⦋d⦌)
      ((RawConeMaximum.maximum r).app (op ⦋d⦌) p)).obj j = σ.obj l.down := by
    change σ.obj (((RawConeMaximum.maximum r).app (op ⦋d⦌) p) j) = _
    rw [hs]
  change interiorVertex k ∈
     (((homMap (F A) _ _).app (op ⦋d⦌) p).obj j).I ↔
    k ∈ ((SSet.yonedaEquiv.symm σ).app _ ((RawConeMaximum.maximum r).app _ p)).obj j
  rw [hy]
  change interiorVertex k ∈
    (((eqToHom _ : ((F A).obj (start r) ⟶[SSet.{u}] (F A).obj (tip r)) ⟶
        ((⟨⊥⟩ : Th (m+1)) ⟶[SSet.{u}] (⟨⊤⟩ : Th (m+1)))).app _
      (((F A).map (start r) (tip r)).app _ p)).obj j).I ↔ _
  have htr := transport_path (n := m+1)
    (congrArg SimplicialThickening.mk (hcolor 0)) (congrArg SimplicialThickening.mk htip)
      (((F A).map (start r) (tip r)).app (op ⦋d⦌) p) j
  refine (Iff.of_eq (congrArg (fun R : Set (ord (m+1)) ↦ interiorVertex k ∈ R) htr)).trans ?_
  change interiorVertex k ∈ (BoundedCoordinateChart.mapPath A P).I ↔ _
  rw [BoundedCoordinateChart.endpoint_coordinate A htip P]
  constructor
  · rintro (⟨⟨v⟩,hv,hv'⟩ | ⟨⟨v⟩,hv,hv'⟩)
    · refine Fin.lastCases ?_ (fun w ↦ ?_) v hv'
      · rw [htip]
        exact fun e ↦ ((interiorVertex_bounds k).2.ne.symm e).elim
      · rw [hcolor]
        exact fun e ↦ ((interiorVertex_bounds k).1.ne e).elim
    · revert hv hv'
      refine Fin.lastCases ?_ (fun w ↦ ?_) v
      · rw [hmarkTip]
        exact fun _ e ↦ e.elim
      · intro hw hm'
        rw [hmarks] at hm'
        obtain ⟨k',hk',ee⟩ := hm'
        have e := interiorVertex_injective ee
        subst k'
        exact leOfHom (σ.map (homOfLE (hle ⟨w⟩ ((MixedPathQuotient.mem_prefix P w).2 hw)))) hk'
  · intro hk
    exact Or.inr ⟨⟨l.down.castSucc⟩, hlp, (hmarks l.down).symm ▸ ⟨k,hk,rfl⟩⟩

end

end BoundedChartComputations
