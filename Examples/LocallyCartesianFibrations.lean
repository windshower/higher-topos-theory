import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import LeanFormalizations.Quasicategories.CartesianTriangleCounterexample
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-! HTT Corollary 2.4.2.5, Definition 2.4.2.6, Lemma 2.4.2.7 and Proposition 2.4.2.8 on concrete
witnesses. The shared counterexample module is not imported by the Book root. Build it
first with `lake build LeanFormalizations.Quasicategories.CartesianTriangleCounterexample`, then
run `lake env lean -DwarningAsError=true Examples/LocallyCartesianFibrations.lean`.

The witnesses are the Cartesian fibration `Δ[1] ⟶ Δ[0]`, which is not a right fibration, and the
shared inner fibration `exists_innerFibration_cartesian_triangle_cancellation_counterexample`
over a base that is not a quasicategory. No locally Cartesian fibration that is not a Cartesian
fibration is exhibited. A monomorphic inner fibration that is a locally Cartesian fibration
contains every edge of the base ending in it and is then a Cartesian fibration, so the shared
counterexample does not provide one. -/

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace LocallyCartesianFibrationsTests

noncomputable section

private abbrev toPoint : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

local instance : InnerFibration toPoint.{u} :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

-- Each vertex has a Cartesian lift of the unique edge of the base: its degenerate edge.
theorem isCartesianFibration_toPoint : IsCartesianFibration toPoint.{u} := by
  refine ⟨inferInstance, fun f y _ ↦ ⟨SSet.const (yonedaEquiv y), ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _, isPCartesianEdge_const toPoint _⟩⟩
  rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

-- The nondegenerate edge `0 ⟶ 1` is not an equivalence, so it is not Cartesian over the point
-- (Remark 2.4.1.4 (∗)).
theorem not_isCartesianEdge_toPoint_id : ¬ IsCartesianEdge toPoint.{u} (𝟙 (Δ[1] : SSet.{u})) := by
  intro h
  let f := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 h
  exact stdSimplex_one_false_of_edge I.inv rfl rfl

/-! ### Corollary 2.4.2.5 -/

-- `p = Δ[1] ⟶ Δ[0]` is not a right fibration.
theorem not_isRightFibration_toPoint : ¬ IsRightFibration toPoint.{u} := fun h ↦
  not_isCartesianEdge_toPoint_id
    (((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 h).2 _)

-- `X⁰ ≠ X`: the nondegenerate edge of `Δ[1]` does not lie in `X⁰`.
theorem cartesianEdgeSubcomplex_toPoint_ne_top : cartesianEdgeSubcomplex toPoint.{u} ≠ ⊤ := by
  intro h
  have hmem : yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) ∈
      (cartesianEdgeSubcomplex toPoint.{u}).obj (op ⦋1⦌) := by
    rw [h]
    trivial
  apply not_isCartesianEdge_toPoint_id
  have := hmem (𝟙 _)
  rwa [Category.id_comp, Equiv.symm_apply_apply] at this

-- The vertices of `Δ[1]` lie in `X⁰`: their degenerate edges are Cartesian.
example (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    x ∈ (cartesianEdgeSubcomplex toPoint.{u}).obj (op ⦋0⦌) := by
  rw [isCartesianFibration_toPoint.mem_cartesianEdgeSubcomplex_iff]
  intro i j h
  fin_cases i
  fin_cases j
  exact absurd h (lt_irrefl _)

-- `p|X⁰` is a right fibration although `p` is not.
example : IsRightFibration ((cartesianEdgeSubcomplex toPoint.{u}).ι ≫ toPoint) ∧
    ¬ IsRightFibration toPoint.{u} ∧ cartesianEdgeSubcomplex toPoint.{u} ≠ ⊤ :=
  ⟨isCartesianFibration_toPoint.isRightFibration_cartesianEdgeSubcomplex,
    not_isRightFibration_toPoint, cartesianEdgeSubcomplex_toPoint_ne_top⟩

-- For a right fibration, here the identity of `Δ[1]`, every simplex lies in `X⁰`.
example : cartesianEdgeSubcomplex (𝟙 (Δ[1] : SSet.{u})) = ⊤ := by
  ext n s
  simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
  intro a
  exact isCartesianEdge_of_isIso _ _

/-! ### Definition 2.4.2.6 -/

example : IsLocallyCartesianFibration toPoint.{u} :=
  isCartesianFibration_toPoint.isLocallyCartesianFibration

-- The reformulation: a locally Cartesian lift of the edge of `Δ[0]` ending at each vertex.
example (x : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ Δ[1],
      stdSimplex.δ (0 : Fin 2) ≫ e' = x ∧ e' ≫ toPoint = toPoint ∧
        IsLocallyPCartesianEdge toPoint e' :=
  (isLocallyCartesianFibration_iff toPoint).1
    isCartesianFibration_toPoint.isLocallyCartesianFibration toPoint x
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

-- By Proposition 2.4.2.8 (1) ⇒ (3), the nondegenerate edge is not even locally Cartesian.
example : ¬ IsLocallyCartesianEdge toPoint.{u} (𝟙 (Δ[1] : SSet.{u})) := fun h ↦
  not_isCartesianEdge_toPoint_id
    (isCartesianFibration_toPoint.isCartesianEdge_of_isLocallyCartesianEdge h)

/-! ### Lemma 2.4.2.7 -/

-- (3) fails for the nondegenerate edge, by the Cartesian fibration case of (3) ⇒ (1).
example : ∃ σ : (Δ[2] : SSet.{u}) ⟶ Δ[1], stdSimplex.δ 0 ≫ σ = 𝟙 _ ∧
    IsLocallyCartesianEdge toPoint (stdSimplex.δ 2 ≫ σ) ∧
      ¬ IsLocallyCartesianEdge toPoint (stdSimplex.δ 1 ≫ σ) := by
  by_contra h
  refine not_isCartesianEdge_toPoint_id
    (isCartesianFibration_toPoint.isCartesianEdge_of_forall_long_of_first fun σ hσ hg ↦ ?_)
  by_contra hh
  exact h ⟨σ, hσ, hg, hh⟩

-- (1) ⇒ (2) over a base that is not a quasicategory. In the shared counterexample the last and
-- long edges of the triangle are Cartesian and its first edge is not, so Proposition 2.4.1.7
-- fails. The first edge is still locally Cartesian.
example : ∃ (A B : SSet.{0}) (p : A ⟶ B) (_ : InnerFibration p) (e : (Δ[1] : SSet.{0}) ⟶ A),
    IsLocallyCartesianEdge p e ∧ ¬ IsCartesianEdge p e := by
  obtain ⟨A, B, p, s, -, hi, hg, hh, hn⟩ :=
    LeanFormalizations.Quasicategories.exists_innerFibration_cartesian_triangle_cancellation_counterexample
  have : InnerFibration p := ⟨hi⟩
  rw [← isCartesianEdge_iff_shared] at hg hh hn
  exact ⟨A, B, p, this, _,
    (isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last p s hg).2
      hh.isLocallyCartesianEdge, hn⟩

-- The same counterexample is not a Cartesian fibration, by Proposition 2.4.1.7 for Cartesian
-- fibrations over an arbitrary base.
example : ∃ (A B : SSet.{0}) (p : A ⟶ B), InnerFibration p ∧ ¬ IsCartesianFibration p := by
  obtain ⟨A, B, p, s, -, hi, hg, hh, hn⟩ :=
    LeanFormalizations.Quasicategories.exists_innerFibration_cartesian_triangle_cancellation_counterexample
  have : InnerFibration p := ⟨hi⟩
  rw [← isCartesianEdge_iff_shared] at hg hh hn
  exact ⟨A, B, p, this, fun hp ↦ hn ((hp.isCartesianEdge_first_iff_long s hg).2 hh)⟩

/-! ### Lemma 2.4.2.7 (3) ⇒ (1) and Proposition 2.4.2.8 for locally Cartesian fibrations -/

private abbrev hpLoc : IsLocallyCartesianFibration toPoint.{u} :=
  isCartesianFibration_toPoint.isLocallyCartesianFibration

-- The nondegenerate edge of `Δ[1]` is not Cartesian, so by Lemma 2.4.2.7 condition (2) fails for
-- it: some 2-simplex ending in it has exactly one of its first and long edges locally Cartesian.
example : ∃ σ : (Δ[2] : SSet.{u}) ⟶ Δ[1], stdSimplex.δ 0 ≫ σ = 𝟙 _ ∧
    ¬ (IsLocallyCartesianEdge toPoint (stdSimplex.δ 2 ≫ σ) ↔
      IsLocallyCartesianEdge toPoint (stdSimplex.δ 1 ≫ σ)) := by
  by_contra h
  refine not_isCartesianEdge_toPoint_id
    (((hpLoc.isCartesianEdge_tfae _).out 2 1).1 fun σ hσ ↦ ?_)
  by_contra hn
  exact h ⟨σ, hσ, hn⟩

-- The same edge, through condition (3) and the locally Cartesian (3) ⇒ (1).
example : ¬ ∀ σ : (Δ[2] : SSet.{u}) ⟶ Δ[1], stdSimplex.δ 0 ≫ σ = 𝟙 _ →
    IsLocallyCartesianEdge toPoint (stdSimplex.δ 2 ≫ σ) →
      IsLocallyCartesianEdge toPoint (stdSimplex.δ 1 ≫ σ) := fun h ↦
  not_isCartesianEdge_toPoint_id (hpLoc.isCartesianEdge_of_forall_long_of_first h)

-- Degenerate edges are Cartesian, so they satisfy conditions (2) and (3).
example (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ Δ[1], stdSimplex.δ 0 ≫ σ = SSet.const x →
      (IsLocallyCartesianEdge toPoint (stdSimplex.δ 2 ≫ σ) ↔
        IsLocallyCartesianEdge toPoint (stdSimplex.δ 1 ≫ σ)) :=
  ((hpLoc.isCartesianEdge_tfae _).out 1 2).1 (isCartesianFibration_toPoint.isCartesianEdge_const x)

-- Proposition 2.4.2.8: `Δ[1] ⟶ Δ[0]` is a Cartesian fibration, so composites of locally
-- Cartesian edges are locally Cartesian, and every locally Cartesian edge is Cartesian.
example : (∀ σ : (Δ[2] : SSet.{u}) ⟶ Δ[1], IsLocallyCartesianEdge toPoint (stdSimplex.δ 2 ≫ σ) →
      IsLocallyCartesianEdge toPoint (stdSimplex.δ 0 ≫ σ) →
        IsLocallyCartesianEdge toPoint (stdSimplex.δ 1 ≫ σ)) ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ Δ[1], IsLocallyCartesianEdge toPoint e → IsCartesianEdge toPoint e :=
  ⟨(hpLoc.isCartesianFibration_tfae.out 1 2).1 isCartesianFibration_toPoint,
    (hpLoc.isCartesianFibration_tfae.out 1 3).1 isCartesianFibration_toPoint⟩

-- Base change: `Δ[1] × Δ[2] ⟶ Δ[2]` is a locally Cartesian fibration.
example : IsLocallyCartesianFibration
    (pullback.snd toPoint.{u} (stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u}))) :=
  hpLoc.of_isPullback (IsPullback.of_hasPullback _ _)

/-! ### Strict overcategory fibers of `Δ[2]` -/

-- Over the vertex `0`, the strict overcategory fiber of the edge `1 → 2` is terminal.
example : Nonempty (IsTerminal (simplicialOvercategoryFiber
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2])
    (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)))) :=
  ⟨isTerminalSimplicialOvercategoryFiberStdSimplex _ _ (by decide)⟩

-- Over the vertex `2`, it is empty.
example : IsEmpty ((simplicialOvercategoryFiber
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2])
    (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3))) _⦋0⦌) :=
  isEmpty_simplicialOvercategoryFiber_stdSimplex _ _ (by decide)

-- In `Δ[2]` over itself every edge is Cartesian. Restriction to the target over the vertex `0`
-- is a trivial Kan fibration for the edges `0 → 1` and `0 → 2` (base change to `Δ¹`), and hence
-- for the edge `1 → 2` (the triangle argument of Lemma 2.4.2.7).
example : trivialKanFibrations (cartesianEdgeFiberSquareTop
    (stdSimplex.δ (0 : Fin 3) ≫ 𝟙 (Δ[2] : SSet.{u})) (stdSimplex.δ 1 ≫ stdSimplex.δ 2)) := by
  have hloc (e : (Δ[1] : SSet.{u}) ⟶ Δ[2]) : IsLocallyCartesianEdge (𝟙 (Δ[2] : SSet.{u})) e :=
    (isCartesianEdge_of_isIso _ _).isLocallyCartesianEdge
  have h₁₂ : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    simpa only [CosimplicialObject.δ, Functor.map_comp] using
      congrArg stdSimplex.{u}.map (by decide :
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))
  refine trivialKanFibrations_cartesianEdgeFiberSquareTop_of_triangle (𝟙 _) _ ?_ ?_
  · exact trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge (𝟙 _)
      (hloc _) _ (by simp)
  · exact trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge (𝟙 _)
      (hloc _) _ (by simp [h₁₂])

end

end LocallyCartesianFibrationsTests
