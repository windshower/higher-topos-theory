/-
In the private `mem_marked_of_isCartesianEdge`, the step lifting an edge into the equivalence core
follows the proof of `nonempty_invStruct_iff_exists_coherentIso_extension` in
LeanFormalizations/Quasicategories/CoherentIsomorphismExtensions.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter3.MarkedAnodyne
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.LastOuterHornFilling
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-!
# Marked anodyne maps and Cartesian fibrations

HTT Proposition 3.1.1.6, Corollary 3.1.1.7, Definition 3.1.1.8 and Remark 3.1.1.9
(April 9, 2017, printed pp. 149–150,
[PDF pp. 167–168](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=167)).

## Proposition 3.1.1.6

`rlp_markedAnodyne_iff` states that a map `p : X ⟶ S` of marked simplicial sets has the right
lifting property against all marked anodyne maps exactly when `CartesianConditions p` holds:

* (A) the underlying map is an inner fibration;
* (B) an edge of `X` is marked if and only if its image is marked and it is `p`-Cartesian;
* (C) every marked edge of `S` ending at the image of a vertex `y` lifts to a marked edge ending
  at `y`.

Since marked anodyne maps form a weakly saturated class, it suffices to lift against the four
generating families (`rlp_markedAnodyne`). As in the source:

* lifting against (1) is (A);
* lifting against (2) for `n = 1` is (C), and for `n ≥ 2` it says that marked edges are
  Cartesian, by the last outer horn criterion (Remark 2.4.1.4);
* for the converse half of (B), let `e : x ⟶ y` be Cartesian with marked image. By (C) there is
  a marked edge `e' : x' ⟶ y` over `p(e)`, and a 2-simplex `σ` with `d₀σ = e'`, `d₁σ = e` and
  `d₂σ` over a degenerate edge. In the base change of `p` along `p(e)` the edge `d₂σ` is
  Cartesian (Proposition 2.4.1.7), hence an equivalence. It therefore lies in the largest Kan
  complex contained in that base change, whose edges have marked images in `S`; lifting against
  (4) marks `d₂σ`, and lifting against (3) marks `e`. The source uses the largest Kan complex in
  the fiber `X_{p(x)}`; the base change along `p(e)` serves the same purpose.

For the converse, (3) and (4) hold because composites and edges in the image of a Kan complex
are Cartesian. The source replaces `S` by `Δ²` and by `K`, but an edge that is Cartesian after
base change to `Δ²` or `K` need not be `p`-Cartesian. It is locally `p`-Cartesian, and we close
the gap with (C) and Remark 2.4.2.13: a locally Cartesian edge is Cartesian once some Cartesian
edge has the same target and image, and (C) supplies one.

## Corollary 3.1.1.7

We prove that `(Λ²₂)♯ ⊔_{(Λ²₂)♭} (Δ²)♭ ⟶ (Δ²)♯` has the left lifting property against every map
satisfying (A)–(C), hence against every map with the right lifting property against marked
anodyne maps (`markedAnodyne_rlp_llp_markSubcomplexToSharp_horn_two_two`). The source then
concludes by the small object argument that the map is marked anodyne. That step is
`MarkedSSet.markedAnodyne_markSubcomplexToSharp_horn_two_two` in
`HigherToposTheory.Chapter3.MarkedSmallObject`, which applies the small object argument to the
small generating set of Remark 3.1.1.3.

## Definition 3.1.1.8 and Remark 3.1.1.9

`natural p hp` is `X♮`: the simplicial set `X` of a Cartesian fibration `p : X ⟶ S` with the
`p`-Cartesian edges marked. Degenerate edges are Cartesian for a Cartesian fibration over any
base (`IsCartesianFibration.isCartesianEdge_const`). The map `p` is an explicit argument, as
Remark 3.1.1.9 requires: `natural_marked_ne` shows that `Δ¹` acquires different markings from
the identity of `Δ¹` and from the map `Δ¹ ⟶ Δ⁰`. By Proposition 3.1.1.6 the map `X♮ ⟶ S♯` has
the right lifting property against all marked anodyne maps (`rlp_markedAnodyne_naturalHom`).
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace MarkedSSet

/-! ### Edges of standard simplices and horns -/

/-- An edge of `Δ[m]` with equal endpoints, followed by a map to a marked simplicial set, is
marked. -/
private theorem comp_mem_of_apply_eq {m : ℕ} (Y : MarkedSSet.{u}) (a : (Δ[1] : SSet.{u}) ⟶ Δ[m])
    (h : SSet.yonedaEquiv a 0 = SSet.yonedaEquiv a 1) (σ : Δ[m] ⟶ Y.obj) :
    a ≫ σ ∈ Y.marked := by
  rw [stdSimplex_edge_eq_of_apply_eq a h, Category.assoc, Category.assoc]
  exact Y.comp_vertex_mem _ _

/-- The face `δ i` of `Δ²` does not factor through the horn `Λ[2, i]`. -/
private theorem comp_ι_ne_δ {i : Fin 3} (a : (Δ[1] : SSet.{u}) ⟶ (Λ[2, i] : SSet.{u})) :
    a ≫ Λ[2, i].ι ≠ stdSimplex.δ i := by
  intro h
  have hmem : SSet.yonedaEquiv (a ≫ Λ[2, i].ι) ∈ Λ[2, i].obj (op ⦋1⦌) := by
    rw [SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv a).2
  rw [h, show stdSimplex.δ i = stdSimplex.map (SimplexCategory.δ i) from rfl,
    SSet.yonedaEquiv_map] at hmem
  exact (SSet.objEquiv_symm_δ_notMem_horn_iff i i).2 rfl hmem

/-- The vertex of the horn `Λ¹₁`, which is `Λ[0 + 1, Fin.last (0 + 1)]` in
`lastHornInclusion 0`. -/
private abbrev hornOneOneVertex :
    (Δ[0] : SSet.{u}) ⟶ (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u}) :=
  horn.ι (Fin.last (0 + 1)) 0 (by decide)

private theorem hornOneOneVertex_ι :
    hornOneOneVertex.{u} ≫ Λ[0 + 1, Fin.last (0 + 1)].ι = stdSimplex.δ 0 :=
  horn.ι_ι _ _ _

private theorem horn_one_one_hom_ext {T : SSet.{u}}
    {f g : (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u}) ⟶ T}
    (h : hornOneOneVertex ≫ f = hornOneOneVertex ≫ g) : f = g := by
  apply horn.hom_ext
  intro j hj
  obtain rfl : j = 0 := by
    fin_cases j
    · rfl
    · exact absurd rfl hj
  rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv h

/-- No edge of `Λ¹₁` maps to the nondegenerate edge of `Δ¹`. -/
private theorem comp_ι_ne_id (a : (Δ[1] : SSet.{u}) ⟶ (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u})) :
    a ≫ Λ[0 + 1, Fin.last (0 + 1)].ι ≠ 𝟙 _ := by
  intro h
  have hmem : SSet.yonedaEquiv (a ≫ Λ[0 + 1, Fin.last (0 + 1)].ι) ∈
      Λ[0 + 1, Fin.last (0 + 1)].obj (op ⦋1⦌) := by
    rw [SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv a).2
  rw [h, ← stdSimplex.map_id, SSet.yonedaEquiv_map] at hmem
  exact SSet.objEquiv_symm_notMem_horn_of_isIso _ (𝟙 ⦋1⦌) hmem

private theorem finalEdge_zero : finalEdge.{u} 0 = 𝟙 _ := by
  rw [finalEdge, ← stdSimplex.map_id]
  congr 1
  decide

/-! ### Lifting against the generators -/

variable {X S : MarkedSSet.{u}} (p : X ⟶ S)

/-- Lifting against Definition 3.1.1.1 (1) is being an inner fibration. -/
theorem innerFibration_iff_hasLiftingProperty_innerHorn :
    InnerFibration p.hom ↔ ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      HasLiftingProperty (flat.map Λ[n, i].ι) p := by
  rw [innerFibration_iff]
  constructor
  · intro h n i h₀ hn
    exact (hasLiftingProperty_flat_map_iff p _).2 (h _ (horn_ι_mem_innerHornInclusions h₀ hn))
  · rintro h _ _ _ ⟨i, h₀, hn⟩
    exact (hasLiftingProperty_flat_map_iff p _).1 (h _ i h₀ hn)

/-- Lifting against Definition 3.1.1.1 (2) for `n = 1` is condition (C) of
Proposition 3.1.1.6. -/
theorem hasLiftingProperty_lastHornInclusion_zero_iff :
    HasLiftingProperty (lastHornInclusion 0) p ↔
      ∀ (y : (Δ[0] : SSet.{u}) ⟶ X.obj) (e : (Δ[1] : SSet.{u}) ⟶ S.obj), e ∈ S.marked →
        stdSimplex.δ 0 ≫ e = y ≫ p.hom →
        ∃ e' ∈ X.marked, stdSimplex.δ 0 ≫ e' = y ∧ e' ≫ p.hom = e := by
  rw [hasLiftingProperty_lastHornInclusion_iff, finalEdge_zero]
  have hv : hornOneOneVertex.{u} ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  constructor
  · intro h y e he hy
    obtain ⟨l, hl₁, hl₂, hl₃⟩ := h (stdSimplex.isTerminalObj₀.from _ ≫ y) e
      (horn_one_one_hom_ext (by
        calc hornOneOneVertex ≫ (stdSimplex.isTerminalObj₀.from _ ≫ y) ≫ p.hom
            = (hornOneOneVertex ≫ stdSimplex.isTerminalObj₀.from _) ≫ y ≫ p.hom := by
              simp only [Category.assoc]
          _ = stdSimplex.δ 0 ≫ e := by rw [hv, Category.id_comp, hy]
          _ = hornOneOneVertex ≫ Λ[0 + 1, Fin.last (0 + 1)].ι ≫ e := by
              rw [← Category.assoc, hornOneOneVertex_ι]))
      (fun a ha ↦ absurd ha (comp_ι_ne_id a)) (by rwa [Category.id_comp])
    refine ⟨l, by rwa [Category.id_comp] at hl₃, ?_, hl₂⟩
    rw [← hornOneOneVertex_ι, Category.assoc, hl₁, ← Category.assoc, hv, Category.id_comp]
  · intro h d c hw _ hc
    rw [Category.id_comp] at hc
    obtain ⟨e', he', h₀, h₁⟩ := h (hornOneOneVertex ≫ d) c hc (by
      rw [← hornOneOneVertex_ι, Category.assoc, ← hw, Category.assoc])
    refine ⟨e', horn_one_one_hom_ext ?_, h₁, by rwa [Category.id_comp]⟩
    rw [← Category.assoc, hornOneOneVertex_ι, h₀]

/-- Lifting against Definition 3.1.1.1 (2) for `n ≥ 2`: every last outer horn whose final edge
is marked extends over its given simplex of `S`. -/
private theorem hasLiftingProperty_lastHornInclusion_succ_iff (k : ℕ) :
    HasLiftingProperty (lastHornInclusion (0 + k + 1)) p ↔
      ∀ (d : (Λ[0 + k + 2, Fin.last (0 + k + 2)] : SSet.{u}) ⟶ X.obj)
        (c : Δ[0 + k + 2] ⟶ S.obj) (sq : CommSq d (horn (0 + k + 2) (Fin.last (0 + k + 2))).ι
          p.hom c),
        LeanFormalizations.Quasicategories.lastOuterHornFinalEdge k ≫ d ∈ X.marked →
          sq.HasLift := by
  have hE : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} k ≫
      (horn (0 + k + 2) (Fin.last (0 + k + 2))).ι = finalEdge (0 + k + 1) :=
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion k
  rw [hasLiftingProperty_lastHornInclusion_iff]
  constructor
  · intro h d c sq hd
    obtain ⟨l, hl₁, hl₂, -⟩ := h d c sq.w (fun e he ↦ by
      rw [show e = LeanFormalizations.Quasicategories.lastOuterHornFinalEdge k from
        (cancel_mono (horn (0 + k + 2) (Fin.last (0 + k + 2))).ι).1 (he.trans hE.symm)]
      exact hd) (by
        rw [← hE, Category.assoc, ← sq.w, ← Category.assoc]
        exact p.map_mem hd)
    exact ⟨⟨⟨l, hl₁, hl₂⟩⟩⟩
  · intro h d c hw hd _
    have hfin := hd _ hE
    obtain ⟨l⟩ := (h d c ⟨hw⟩ hfin).exists_lift
    refine ⟨l.l, l.fac_left, l.fac_right, ?_⟩
    rw [← hE, Category.assoc, l.fac_left]
    exact hfin

/-- Lifting against Definition 3.1.1.1 (2) for all `n ≥ 2` says that every marked edge is
`p`-Cartesian (Remark 2.4.1.4). -/
theorem forall_hasLiftingProperty_lastHornInclusion_succ_iff :
    (∀ k : ℕ, HasLiftingProperty (lastHornInclusion (k + 1)) p) ↔
      ∀ e ∈ X.marked, IsCartesianEdge p.hom e := by
  constructor
  · intro h e he
    rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
    intro k d c sq hd
    have hk := h (0 + k)
    exact (hasLiftingProperty_lastHornInclusion_succ_iff p k).1 hk d c sq (by rw [hd]; exact he)
  · intro h k
    rw [show k + 1 = 0 + k + 1 by omega]
    refine (hasLiftingProperty_lastHornInclusion_succ_iff p k).2 fun d c sq hd ↦ ?_
    exact (isCartesianEdge_iff_hasLift_lastOuterHorn p.hom _).1 (h _ hd) k sq rfl

/-- Lifting against `(Λ²ᵢ)♯ ⊔_{(Λ²ᵢ)♭} (Δ²)♭ ⟶ (Δ²)♯`: for every 2-simplex `σ` of `X` whose faces
`δ j ≫ σ`, `j ≠ i`, are marked and whose face `δ i ≫ σ` has marked image, the face `δ i ≫ σ` is
marked. -/
theorem hasLiftingProperty_markSubcomplexToSharp_horn_two_iff (i : Fin 3) :
    HasLiftingProperty (markSubcomplexToSharp Λ[2, i]) p ↔
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X.obj, (∀ j : Fin 3, j ≠ i → stdSimplex.δ j ≫ σ ∈ X.marked) →
        (stdSimplex.δ i ≫ σ) ≫ p.hom ∈ S.marked → stdSimplex.δ i ≫ σ ∈ X.marked := by
  rw [hasLiftingProperty_markSubcomplexToSharp_iff]
  have faces (σ : (Δ[2] : SSet.{u}) ⟶ X.obj)
      (hj : ∀ j : Fin 3, j ≠ i → stdSimplex.δ j ≫ σ ∈ X.marked)
      (a : (Δ[1] : SSet.{u}) ⟶ Δ[2]) (ha : a ≠ stdSimplex.δ i) : a ≫ σ ∈ X.marked := by
    rcases stdSimplex_two_edge_cases a with h | rfl | rfl | rfl
    · exact comp_mem_of_apply_eq X a h σ
    all_goals exact hj _ (fun h ↦ ha (by rw [h]))
  constructor
  · intro h σ hj hi
    refine h σ (fun e ↦ faces σ hj _ (comp_ι_ne_δ e)) (fun e ↦ ?_) _
    by_cases he : e = stdSimplex.δ i
    · rw [he, ← Category.assoc]
      exact hi
    · rw [← Category.assoc]
      exact p.map_mem (faces σ hj e he)
  · intro h σ hA hS e
    have hface (j : Fin 3) (hji : j ≠ i) : stdSimplex.δ j ≫ σ ∈ X.marked := by
      have := hA (horn.ι i j hji)
      rwa [horn.ι_ι] at this
    by_cases he : e = stdSimplex.δ i
    · rw [he]
      exact h σ hface (by rw [Category.assoc]; exact hS _)
    · rcases stdSimplex_two_edge_cases e with h' | rfl | rfl | rfl
      · exact comp_mem_of_apply_eq X e h' σ
      all_goals exact hface _ fun h ↦ he (by rw [h])

/-! ### Proposition 3.1.1.6 -/

/-- The conditions (A), (B) and (C) of HTT Proposition 3.1.1.6 on a map `p : X ⟶ S` of marked
simplicial sets. -/
structure CartesianConditions : Prop where
  /-- (A) The underlying map of simplicial sets is an inner fibration. -/
  innerFibration : InnerFibration p.hom
  /-- (B) An edge is marked if and only if its image is marked and it is `p`-Cartesian. -/
  mem_marked_iff (e : (Δ[1] : SSet.{u}) ⟶ X.obj) :
    e ∈ X.marked ↔ e ≫ p.hom ∈ S.marked ∧ IsCartesianEdge p.hom e
  /-- (C) Every marked edge of `S` ending at the image of a vertex `y` of `X` lifts to a marked
  edge of `X` ending at `y`. -/
  exists_marked_lift (y : (Δ[0] : SSet.{u}) ⟶ X.obj) (e : (Δ[1] : SSet.{u}) ⟶ S.obj) :
    e ∈ S.marked → stdSimplex.δ 0 ≫ e = y ≫ p.hom →
      ∃ e' ∈ X.marked, stdSimplex.δ 0 ≫ e' = y ∧ e' ≫ p.hom = e

variable {p}

/-- The "only if" half of (B) in HTT Proposition 3.1.1.6: a `p`-Cartesian edge with marked image
is marked, when `p` lifts against the generators (2), (3) and (4). The Cartesian edge `e` and a
marked Cartesian edge `e'` with the same target and image span a 2-simplex `τ` whose first edge
`d₂τ` lies over a degenerate edge. It is an equivalence in the base change of `p` along `p(e)`,
so it lies in the largest Kan complex contained in that base change and is marked by (4). Then
`e = d₁τ` is marked by (3). -/
private theorem mem_marked_of_isCartesianEdge [InnerFibration p.hom]
    (hC : ∀ (y : (Δ[0] : SSet.{u}) ⟶ X.obj) (e : (Δ[1] : SSet.{u}) ⟶ S.obj), e ∈ S.marked →
      stdSimplex.δ 0 ≫ e = y ≫ p.hom → ∃ e' ∈ X.marked, stdSimplex.δ 0 ≫ e' = y ∧ e' ≫ p.hom = e)
    (hcart : ∀ e ∈ X.marked, IsCartesianEdge p.hom e)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X.obj,
      (∀ j : Fin 3, j ≠ 1 → stdSimplex.δ j ≫ σ ∈ X.marked) →
        (stdSimplex.δ 1 ≫ σ) ≫ p.hom ∈ S.marked → stdSimplex.δ 1 ≫ σ ∈ X.marked)
    (hkan : ∀ (K : SSet.{u}) [K.KanComplex] (φ : K ⟶ X.obj),
      (∀ k : (Δ[1] : SSet.{u}) ⟶ K, k ≫ φ ≫ p.hom ∈ S.marked) →
        ∀ k : (Δ[1] : SSet.{u}) ⟶ K, k ≫ φ ∈ X.marked)
    {e : (Δ[1] : SSet.{u}) ⟶ X.obj} (he : IsCartesianEdge p.hom e)
    (hpe : e ≫ p.hom ∈ S.marked) : e ∈ X.marked := by
  obtain ⟨e', he'm, he'₀, he'₁⟩ :=
    hC (stdSimplex.δ 0 ≫ e) (e ≫ p.hom) hpe (Category.assoc _ _ _).symm
  have he' := hcart e' he'm
  obtain ⟨τ, hτ₀, hτ₁, hτp⟩ := exists_triangle_of_isCartesianEdge p.hom he' he'₀ he'₁
  have hu : stdSimplex.δ 2 ≫ τ ∈ X.marked := by
    let P := pullback p.hom (e ≫ p.hom)
    let q₁ := pullback.snd p.hom (e ≫ p.hom)
    have : P.Quasicategory := quasicategory_of_innerFibration q₁
    have pb := IsPullback.of_hasPullback p.hom (e ≫ p.hom)
    let t₁ : (Δ[2] : SSet.{u}) ⟶ P := pullback.lift τ (stdSimplex.σ 0) hτp
    have hcart₁ (i : Fin 3) (hi : IsCartesianEdge p.hom (stdSimplex.δ i ≫ τ)) :
        IsCartesianEdge q₁ (stdSimplex.δ i ≫ t₁) :=
      isCartesianEdge_of_isPullback pb _ (by rw [Category.assoc, pullback.lift_fst]; exact hi)
    have hf₁ : IsCartesianEdge q₁ (stdSimplex.δ 2 ≫ t₁) :=
      (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last q₁ t₁
        (hcart₁ 0 (by rw [hτ₀]; exact he'))).2 (hcart₁ 1 (by rw [hτ₁]; exact he))
    let f₁ := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t₁))
    have hinv₁ : Nonempty f₁.InvStruct := by
      refine LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map q₁ f₁ ?_ ?_
      · rw [← isCartesianEdge_iff_shared]
        simpa only [f₁, Edge.mk'_edge, Equiv.symm_apply_apply] using hf₁
      · refine ⟨(Edge.InvStruct.invStructId
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).ofEq ?_⟩
        rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
          Category.assoc, pullback.lift_snd, stdSimplex_δ_two_comp_σ_zero,
          stdSimplex.yonedaEquiv_σ_comp]
    have hmem : SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t₁) ∈ (equivalenceCore P).obj (op ⦋1⦌) :=
      edge_mem_equivalenceCore_iff.mpr hinv₁
    have : (equivalenceCore P : SSet.{u}).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_equivalenceCore P
    let k₀ : (Δ[1] : SSet.{u}) ⟶ (equivalenceCore P : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨_, hmem⟩
    have hk₀ : k₀ ≫ (equivalenceCore P).ι = stdSimplex.δ 2 ≫ t₁ := by
      dsimp only [k₀]
      rw [SSet.yonedaEquiv_symm_comp]
      exact SSet.yonedaEquiv.symm_apply_apply _
    have hφ : ∀ k : (Δ[1] : SSet.{u}) ⟶ (equivalenceCore P : SSet.{u}),
        k ≫ ((equivalenceCore P).ι ≫ pullback.fst _ _) ≫ p.hom ∈ S.marked := by
      intro k
      have hk : k ≫ ((equivalenceCore P).ι ≫ pullback.fst _ _) ≫ p.hom =
          (k ≫ (equivalenceCore P).ι ≫ q₁) ≫ e ≫ p.hom := by
        simp only [Category.assoc, pullback.condition, q₁]
      rw [hk]
      rcases stdSimplex_one_edge_cases (k ≫ (equivalenceCore P).ι ≫ q₁) with ha | ha
      · exact comp_mem_of_apply_eq S _ ha _
      · rw [ha, Category.id_comp]
        exact hpe
    have := hkan _ _ hφ k₀
    rwa [← Category.assoc, hk₀, Category.assoc, pullback.lift_fst] at this
  rw [← hτ₁]
  refine hcomp τ (fun j hj ↦ ?_) (by rw [hτ₁]; exact hpe)
  fin_cases j
  · rw [show stdSimplex.δ ((fun i ↦ i) ⟨0, by decide⟩ : Fin 3) ≫ τ = e' from hτ₀]
    exact he'm
  · exact absurd rfl hj
  · exact hu

/-- HTT Proposition 3.1.1.6: for a map `p : X ⟶ S` of marked simplicial sets, lifting against
every marked anodyne map is equivalent to the conjunction of (A) `p` is an inner fibration, (B)
the marked edges of `X` are the `p`-Cartesian edges with marked image, and (C) marked edges of
`S` ending at the image of a vertex `y` lift to marked edges ending at `y`. -/
theorem rlp_markedAnodyne_iff (p : X ⟶ S) : markedAnodyne.rlp p ↔ CartesianConditions p := by
  rw [rlp_markedAnodyne, rlp_markedAnodyneGenerators_iff,
    ← innerFibration_iff_hasLiftingProperty_innerHorn]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have hC := (hasLiftingProperty_lastHornInclusion_zero_iff p).1 (h₂ 0)
    have hcart := (forall_hasLiftingProperty_lastHornInclusion_succ_iff p).1 fun k ↦ h₂ (k + 1)
    have hcomp := (hasLiftingProperty_markSubcomplexToSharp_horn_two_iff p 1).1 h₃
    have hkan := fun (K : SSet.{u}) [K.KanComplex] ↦
      (hasLiftingProperty_flatToSharp_iff p K).1 (h₄ K)
    refine ⟨h₁, fun e ↦ ⟨fun he ↦ ⟨p.map_mem he, hcart e he⟩, fun ⟨hpe, he⟩ ↦ ?_⟩, hC⟩
    exact mem_marked_of_isCartesianEdge hC hcart hcomp hkan he hpe
  · intro hp
    have := hp.innerFibration
    have hcart (e) (he : e ∈ X.marked) : IsCartesianEdge p.hom e := ((hp.mem_marked_iff e).1 he).2
    -- A locally Cartesian edge with marked image is marked: (C) supplies a Cartesian edge with
    -- the same target and image (Remark 2.4.2.13).
    have hloc (f : (Δ[1] : SSet.{u}) ⟶ X.obj) (hf : IsLocallyCartesianEdge p.hom f)
        (hpf : f ≫ p.hom ∈ S.marked) : f ∈ X.marked := by
      obtain ⟨f', hf'm, h₀, h₁⟩ :=
        hp.exists_marked_lift (stdSimplex.δ 0 ≫ f) (f ≫ p.hom) hpf (Category.assoc _ _ _).symm
      exact (hp.mem_marked_iff f).2 ⟨hpf,
        isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge hf (hcart f' hf'm) h₀ h₁⟩
    refine ⟨inferInstance, fun n ↦ ?_, ?_, fun K _ ↦ ?_⟩
    · cases n with
      | zero => exact (hasLiftingProperty_lastHornInclusion_zero_iff p).2 hp.exists_marked_lift
      | succ k => exact (forall_hasLiftingProperty_lastHornInclusion_succ_iff p).2 hcart k
    · refine (hasLiftingProperty_markSubcomplexToSharp_horn_two_iff p 1).2 fun σ hj hpσ ↦ ?_
      -- Lemma 2.4.2.7, then Remark 2.4.2.13 via `hloc`: the long edge of a 2-simplex with
      -- Cartesian first and last edges is locally Cartesian, hence marked.
      exact hloc _ ((isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last p.hom σ
        (hcart _ (hj 0 (by decide)))).1 (hcart _ (hj 2 (by decide))).isLocallyCartesianEdge) hpσ
    · refine (hasLiftingProperty_flatToSharp_iff p K).2 fun φ hφ k ↦ ?_
      -- In the base change along `p ∘ φ`, the edge `k` of the section `K ⟶ X ×_S K` is an
      -- equivalence, hence Cartesian (Proposition 2.4.1.5).
      let P := pullback p.hom (φ ≫ p.hom)
      have pb := IsPullback.of_hasPullback p.hom (φ ≫ p.hom)
      have : P.Quasicategory := quasicategory_of_innerFibration (pullback.snd p.hom (φ ≫ p.hom))
      let s : K ⟶ P := pullback.lift φ (𝟙 K) (Category.id_comp _).symm
      have hmem : SSet.yonedaEquiv (k ≫ s) ∈ (equivalenceCore P).obj (op ⦋1⦌) := by
        refine range_le_equivalenceCore_of_kanComplex s (op ⦋1⦌) ?_
        rw [SSet.yonedaEquiv_comp]
        exact ⟨_, rfl⟩
      have hc : IsCartesianEdge (pullback.snd p.hom (φ ≫ p.hom)) (k ≫ s) :=
        (isCartesianEdge_iff_shared _ _).2
          (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct _ _
            (edge_mem_equivalenceCore_iff.mp hmem))
      have hl := (isLocallyCartesianEdge_iff_of_isPullback pb (k ≫ s)).1 hc.isLocallyCartesianEdge
      rw [Category.assoc, pullback.lift_fst] at hl
      exact hloc _ hl (hφ k)

/-- HTT Proposition 3.1.1.6, the "if" direction. -/
theorem CartesianConditions.rlp_markedAnodyne (hp : CartesianConditions p) :
    markedAnodyne.rlp p :=
  (rlp_markedAnodyne_iff p).2 hp

/-! ### Corollary 3.1.1.7 -/

/-- The map `(Λ²₂)♯ ⊔_{(Λ²₂)♭} (Δ²)♭ ⟶ (Δ²)♯` of HTT Corollary 3.1.1.7 has the left lifting
property against every map satisfying the conditions of Proposition 3.1.1.6. As in the source,
this is Proposition 2.4.1.7, here in the form of Remark 2.4.2.14 (a): the first edge of a
2-simplex with Cartesian last edge and locally Cartesian long edge is Cartesian once (C) supplies
a Cartesian edge with the same target and image. -/
theorem CartesianConditions.hasLiftingProperty_markSubcomplexToSharp_horn_two_two
    (hp : CartesianConditions p) : HasLiftingProperty (markSubcomplexToSharp Λ[2, 2]) p := by
  have := hp.innerFibration
  refine (hasLiftingProperty_markSubcomplexToSharp_horn_two_iff p 2).2 fun σ hj hpσ ↦ ?_
  have hcart (e) (he : e ∈ X.marked) : IsCartesianEdge p.hom e := ((hp.mem_marked_iff e).1 he).2
  obtain ⟨f', hf'm, h₀, h₁⟩ := hp.exists_marked_lift (stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ σ)
    ((stdSimplex.δ 2 ≫ σ) ≫ p.hom) hpσ (Category.assoc _ _ _).symm
  exact (hp.mem_marked_iff _).2 ⟨hpσ, isCartesianEdge_first_of_isLocallyCartesianEdge_long σ
    (hcart _ (hj 0 (by decide))) (hcart _ (hj 1 (by decide))).isLocallyCartesianEdge
    (hcart f' hf'm) h₀ h₁⟩

/-- HTT Corollary 3.1.1.7, up to the small object argument: the map
`(Λ²₂)♯ ⊔_{(Λ²₂)♭} (Δ²)♭ ⟶ (Δ²)♯` has the left lifting property against every map with the right
lifting property against all marked anodyne maps. The corollary itself is
`markedAnodyne_markSubcomplexToSharp_horn_two_two`. -/
theorem markedAnodyne_rlp_llp_markSubcomplexToSharp_horn_two_two :
    markedAnodyne.{u}.rlp.llp (markSubcomplexToSharp Λ[2, 2]) :=
  fun _ _ _ hp ↦
    ((rlp_markedAnodyne_iff _).1 hp).hasLiftingProperty_markSubcomplexToSharp_horn_two_two

/-! ### Definition 3.1.1.8 and Remark 3.1.1.9 -/

/-- HTT Definition 3.1.1.8. For a Cartesian fibration `p : X ⟶ S`, the marked simplicial set
`X♮` on `X` whose marked edges are the `p`-Cartesian edges. Degenerate edges are `p`-Cartesian
over any base (`IsCartesianFibration.isCartesianEdge_const`). As Remark 3.1.1.9 notes, `X♮`
depends on `p`, which is an explicit argument. -/
def natural {X S : SSet.{u}} (p : X ⟶ S) (hp : IsCartesianFibration p) : MarkedSSet.{u} where
  obj := X
  marked := {e | IsCartesianEdge p e}
  const_mem x := hp.isCartesianEdge_const x

theorem mem_natural_marked_iff {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X) : e ∈ (natural p hp).marked ↔ IsCartesianEdge p e :=
  Iff.rfl

/-- The map `p : X♮ ⟶ S♯` of a Cartesian fibration. -/
def naturalHom {X S : SSet.{u}} (p : X ⟶ S) (hp : IsCartesianFibration p) :
    natural p hp ⟶ sharp.obj S :=
  (sharpHomEquiv _ S).symm p

/-- For a Cartesian fibration `p : X ⟶ S`, the map `X♮ ⟶ S♯` satisfies the conditions of HTT
Proposition 3.1.1.6. -/
theorem cartesianConditions_naturalHom {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
    CartesianConditions (naturalHom p hp) where
  innerFibration := hp.innerFibration
  mem_marked_iff e := ⟨fun he ↦ ⟨trivial, he⟩, fun h ↦ h.2⟩
  exists_marked_lift y e _ he := by
    obtain ⟨e', h₀, h₁, h⟩ := hp.2 e y he.symm
    exact ⟨e', h, h₀, h₁⟩

/-- For a Cartesian fibration `p : X ⟶ S`, the map `X♮ ⟶ S♯` has the right lifting property
against all marked anodyne maps (HTT Proposition 3.1.1.6). -/
theorem rlp_markedAnodyne_naturalHom {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
    markedAnodyne.rlp (naturalHom p hp) :=
  (cartesianConditions_naturalHom hp).rlp_markedAnodyne

/-- The nondegenerate edge of `Δ¹` is not Cartesian for the map `Δ¹ ⟶ Δ⁰`: an inverse of it would
be an edge of `Δ¹` from `1` to `0`. -/
theorem not_isCartesianEdge_toPoint :
    ¬ IsCartesianEdge (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
  intro h
  let f := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : SSet.yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 h
  exact stdSimplex_one_false_of_edge I.inv rfl rfl

/-- The map from a quasicategory `C` to the point is a Cartesian fibration: degenerate edges are
Cartesian lifts. -/
theorem isCartesianFibration_toPoint (C : SSet.{u}) [C.Quasicategory] :
    IsCartesianFibration (stdSimplex.isTerminalObj₀.from C) := by
  have : InnerFibration (stdSimplex.isTerminalObj₀.from C) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  refine ⟨inferInstance, fun f y _ ↦ ⟨SSet.const (SSet.yonedaEquiv y), ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _, isPCartesianEdge_const _ _⟩⟩
  rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- HTT Remark 3.1.1.9. The marking of `X♮` depends on the Cartesian fibration `p`, not only on
`X`: on `X = Δ¹`, the nondegenerate edge is Cartesian for the identity of `Δ¹` and not for the
map `Δ¹ ⟶ Δ⁰`. -/
theorem natural_marked_ne :
    ∃ (hp : IsCartesianFibration (𝟙 (Δ[1] : SSet.{u})))
      (hq : IsCartesianFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))),
      (natural _ hp).marked ≠ (natural _ hq).marked := by
  refine ⟨isCartesianFibration_of_isIso (𝟙 (Δ[1] : SSet.{u})), isCartesianFibration_toPoint _,
    fun h ↦ ?_⟩
  have h₁ : 𝟙 (Δ[1] : SSet.{u}) ∈
      (natural _ (isCartesianFibration_of_isIso (𝟙 (Δ[1] : SSet.{u})))).marked :=
    isCartesianEdge_of_isIso _ _
  rw [h] at h₁
  exact not_isCartesianEdge_toPoint h₁

end MarkedSSet

end HigherToposTheory
