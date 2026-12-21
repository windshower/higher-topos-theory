import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import LeanFormalizations.Quasicategories.CartesianTriangleCounterexample
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-! HTT Corollary 2.4.2.10, Proposition 2.4.2.11 and Remarks 2.4.2.13 and 2.4.2.14 on concrete
witnesses. The shared counterexample module is not imported by the
Book root. Build it first with
`lake build LeanFormalizations.Quasicategories.CartesianTriangleCounterexample`, then run
`lake env lean -DwarningAsError=true Examples/LocallyCartesianConsequences.lean`.

The witnesses are those of `Examples/LocallyCartesianFibrations.lean`: the Cartesian fibration
`Δ[1] ⟶ Δ[0]`, and the shared inner fibration
`exists_innerFibration_cartesian_triangle_cancellation_counterexample` over a base that is not a
quasicategory. For Proposition 2.4.2.11 we also take `r = p` over `q = 𝟙 S` for an arbitrary
locally Cartesian fibration `p`. Its maps of fibers `r_s` have a target with a single map from
each simplicial set, and every hypothesis of the proposition holds. We also take `r = 𝟙 X` over
`q = p`, whose maps of fibers are identities. -/

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace LocallyCartesianConsequencesTests

noncomputable section

/-! ### The Cartesian fibration `Δ[1] ⟶ Δ[0]` -/

private abbrev toPoint : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

local instance : InnerFibration toPoint.{u} :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

-- Each vertex has a Cartesian lift of the unique edge of the base: its degenerate edge.
theorem isCartesianFibration_toPoint : IsCartesianFibration toPoint.{u} := by
  refine ⟨inferInstance, fun f y _ ↦ ⟨SSet.const (yonedaEquiv y), ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _, isPCartesianEdge_const toPoint _⟩⟩
  rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private abbrev hpLoc : IsLocallyCartesianFibration toPoint.{u} :=
  isCartesianFibration_toPoint.isLocallyCartesianFibration

-- The nondegenerate edge `0 ⟶ 1` is not an equivalence, so it is not Cartesian over the point
-- (Remark 2.4.1.4 (∗)), and not locally Cartesian (Proposition 2.4.2.8 (1) ⇒ (3)).
theorem not_isLocallyCartesianEdge_toPoint_id :
    ¬ IsLocallyCartesianEdge toPoint.{u} (𝟙 (Δ[1] : SSet.{u})) := by
  intro h
  replace h := isCartesianFibration_toPoint.isCartesianEdge_of_isLocallyCartesianEdge h
  let f := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 h
  exact stdSimplex_one_false_of_edge I.inv rfl rfl

/-! ### Corollary 2.4.2.10 -/

-- The base changes of `Δ[1] ⟶ Δ[0]` over simplices of dimension at most 2 are Cartesian
-- fibrations.
example : ∀ n ≤ 2, ∀ c : Δ[n] ⟶ Δ[0], IsCartesianFibration (pullback.snd toPoint.{u} c) :=
  (isCartesianFibration_iff_forall_stdSimplex toPoint).1 isCartesianFibration_toPoint

-- The shared counterexample is an inner fibration that is not a Cartesian fibration, by
-- Proposition 2.4.1.7 for Cartesian fibrations over an arbitrary base. By Corollary 2.4.2.10 one
-- of its base changes over a simplex of dimension at most 2 is not a Cartesian fibration.
example : ∃ (A B : SSet.{0}) (p : A ⟶ B), InnerFibration p ∧
    ∃ n ≤ 2, ∃ c : Δ[n] ⟶ B, ¬ IsCartesianFibration (pullback.snd p c) := by
  obtain ⟨A, B, p, s, -, hi, hg, hh, hn⟩ :=
    LeanFormalizations.Quasicategories.exists_innerFibration_cartesian_triangle_cancellation_counterexample
  have : InnerFibration p := ⟨hi⟩
  rw [← isCartesianEdge_iff_shared] at hg hh hn
  refine ⟨A, B, p, this, ?_⟩
  by_contra h
  refine hn (((isCartesianFibration_iff_forall_stdSimplex p).2 fun n hn₂ c ↦ ?_
    ).isCartesianEdge_first_iff_long s hg |>.2 hh)
  by_contra hc
  exact h ⟨n, hn₂, c, hc⟩

/-! ### Proposition 2.4.2.11 -/

section Fiberwise

variable {X S : SSet.{u}} {p : X ⟶ S}

-- All maps into the fiber `S ×_S {s}` of `𝟙 S` agree.
private theorem pullback_id_hom_ext (s : (Δ[0] : SSet.{u}) ⟶ S) {T : SSet.{u}}
    (a b : T ⟶ pullback (𝟙 S) s) : a = b := by
  have h : a ≫ pullback.snd (𝟙 S) s = b ≫ pullback.snd (𝟙 S) s :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hc := pullback.condition (f := 𝟙 S) (g := s)
  rw [Category.comp_id] at hc
  apply pullback.hom_ext
  · rw [hc, ← Category.assoc, h, Category.assoc]
  · exact h

-- For `r = p` over `q = 𝟙 S`, each map of fibers `r_s : X_s ⟶ S ×_S {s}` is a locally Cartesian
-- fibration: the degenerate edge at a vertex is a locally Cartesian lift of every edge.
theorem isLocallyCartesianFibration_baseChangeMap_comp_id [InnerFibration p]
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    IsLocallyCartesianFibration (baseChangeMap (Category.comp_id p) s) := by
  have := innerFibration_baseChangeMap (Category.comp_id p) s
  refine (isLocallyCartesianFibration_iff _).2 fun e x _ ↦
    ⟨SSet.const (yonedaEquiv x), ?_, pullback_id_hom_ext s _ _, isLocallyCartesianEdge_const _ _⟩
  rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

-- Every edge is locally Cartesian for `𝟙 S`.
theorem isLocallyCartesianEdge_id (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsLocallyCartesianEdge (𝟙 S) e :=
  (isCartesianEdge_of_isIso _ _).isLocallyCartesianEdge

-- Proposition 2.4.2.11 for `r = p` over `q = 𝟙 S`. Every hypothesis holds for a locally
-- Cartesian fibration `p`. The characterization says that the locally `p`-Cartesian edges are
-- the long edges of 2-simplices over `s₀(p(e))` whose last edge is locally `p`-Cartesian and
-- whose first edge is locally Cartesian for the map from the fiber `X_s` to a point.
example (hp : IsLocallyCartesianFibration p) :
    IsLocallyCartesianFibration p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X,
      (IsLocallyCartesianEdge p e ↔
        ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ σ = e ∧
          σ ≫ p = stdSimplex.σ 0 ≫ e ≫ p ∧ IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ) ∧
          ∃ e' : (Δ[1] : SSet.{u}) ⟶ pullback p (stdSimplex.δ 1 ≫ e ≫ p),
            e' ≫ pullback.fst _ _ = stdSimplex.δ 2 ≫ σ ∧
              IsLocallyCartesianEdge
                (baseChangeMap (Category.comp_id p) (stdSimplex.δ 1 ≫ e ≫ p)) e') := by
  have := hp.innerFibration
  exact isLocallyCartesianFibration_and_isLocallyCartesianEdge_iff_of_fiberwise
    (Category.comp_id p) hp (fun _ _ ↦ isLocallyCartesianEdge_id _)
    isLocallyCartesianFibration_baseChangeMap_comp_id

-- For `r = 𝟙 X` over `q = p`, each map of fibers `r_s : X_s ⟶ X_s` is the identity, an
-- isomorphism, hence a locally Cartesian fibration (Proposition 2.4.2.3 (1)).
theorem isLocallyCartesianFibration_baseChangeMap_id_comp (s : (Δ[0] : SSet.{u}) ⟶ S) :
    IsLocallyCartesianFibration (baseChangeMap (Category.id_comp p) s) := by
  have h : baseChangeMap (Category.id_comp p) s = 𝟙 _ :=
    pullback.hom_ext (by simp) (by simp)
  rw [h]
  exact (isCartesianFibration_of_isIso _).isLocallyCartesianFibration

-- Proposition 2.4.2.11 for `r = 𝟙 X` over `q = p`. Every hypothesis holds for a locally
-- Cartesian fibration `p`, and here `q` is not the identity. Every edge is locally
-- `𝟙 X`-Cartesian, so the characterization says that every edge `e` of `X` is the long edge of a
-- 2-simplex over `s₀(p(e))` whose last edge is locally `p`-Cartesian and whose first edge lies in
-- the fiber `X_{p(x)}`.
example (hp : IsLocallyCartesianFibration p) :
    IsLocallyCartesianFibration (𝟙 X) ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X,
      (IsLocallyCartesianEdge (𝟙 X) e ↔
        ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ σ = e ∧
          σ ≫ p = stdSimplex.σ 0 ≫ e ≫ p ∧ IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ) ∧
          ∃ e' : (Δ[1] : SSet.{u}) ⟶ pullback p (stdSimplex.δ 1 ≫ e ≫ p),
            e' ≫ pullback.fst _ _ = stdSimplex.δ 2 ≫ σ ∧
              IsLocallyCartesianEdge
                (baseChangeMap (Category.id_comp p) (stdSimplex.δ 1 ≫ e ≫ p)) e') := by
  have : InnerFibration (𝟙 X) := (isCartesianFibration_of_isIso (𝟙 X)).innerFibration
  exact isLocallyCartesianFibration_and_isLocallyCartesianEdge_iff_of_fiberwise
    (Category.id_comp p) hp (fun e he ↦ by rwa [Category.comp_id])
    isLocallyCartesianFibration_baseChangeMap_id_comp

end Fiberwise

-- For `Δ[1] ⟶ Δ[0]`, by the "if" direction, the nondegenerate edge is not the long edge of any
-- 2-simplex as in Proposition 2.4.2.11.
example : ¬ ∃ σ : (Δ[2] : SSet.{u}) ⟶ Δ[1], stdSimplex.δ 1 ≫ σ = 𝟙 _ ∧
    σ ≫ toPoint = stdSimplex.σ 0 ≫ 𝟙 _ ≫ toPoint ∧
    IsLocallyCartesianEdge toPoint (stdSimplex.δ 0 ≫ σ) ∧
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ pullback toPoint (stdSimplex.δ 1 ≫ 𝟙 _ ≫ toPoint),
      e' ≫ pullback.fst _ _ = stdSimplex.δ 2 ≫ σ ∧
        IsLocallyCartesianEdge
          (baseChangeMap (Category.comp_id toPoint) (stdSimplex.δ 1 ≫ 𝟙 _ ≫ toPoint)) e' :=
  fun h ↦ not_isLocallyCartesianEdge_toPoint_id
    ((isLocallyCartesianEdge_iff_exists_fiberwise (Category.comp_id toPoint) hpLoc
      (fun _ _ ↦ isLocallyCartesianEdge_id _) (𝟙 _)).2 h)

-- By the "only if" direction, the degenerate edge at each vertex of `Δ[1]` is the long edge of
-- such a 2-simplex.
example (x : (Δ[1] : SSet.{u}) _⦋0⦌) : ∃ σ : (Δ[2] : SSet.{u}) ⟶ Δ[1],
    stdSimplex.δ 1 ≫ σ = SSet.const x ∧
    σ ≫ toPoint = stdSimplex.σ 0 ≫ SSet.const (X := Δ[1]) x ≫ toPoint ∧
    IsLocallyCartesianEdge toPoint (stdSimplex.δ 0 ≫ σ) ∧
    ∃ e' : (Δ[1] : SSet.{u}) ⟶
        pullback toPoint (stdSimplex.δ 1 ≫ SSet.const (X := Δ[1]) x ≫ toPoint),
      e' ≫ pullback.fst _ _ = stdSimplex.δ 2 ≫ σ ∧
        IsLocallyCartesianEdge (baseChangeMap (Category.comp_id toPoint)
          (stdSimplex.δ 1 ≫ SSet.const (X := Δ[1]) x ≫ toPoint)) e' :=
  (isLocallyCartesianEdge_iff_exists_fiberwise (Category.comp_id toPoint) hpLoc
    (fun _ _ ↦ isLocallyCartesianEdge_id _) _).1 (isLocallyCartesianEdge_const toPoint x)

/-! ### Remarks 2.4.2.13 and 2.4.2.14 on the shared counterexample -/

-- In the shared counterexample the first edge `f` of the triangle is locally Cartesian but not
-- Cartesian. By Remark 2.4.2.13 no Cartesian edge has the image and the target of `f`.
example : ∃ (A B : SSet.{0}) (p : A ⟶ B) (_ : InnerFibration p) (f : (Δ[1] : SSet.{0}) ⟶ A),
    IsLocallyCartesianEdge p f ∧ ¬ ∃ f' : (Δ[1] : SSet.{0}) ⟶ A, IsCartesianEdge p f' ∧
      stdSimplex.δ 0 ≫ f' = stdSimplex.δ 0 ≫ f ∧ f' ≫ p = f ≫ p := by
  obtain ⟨A, B, p, s, -, hi, hg, hh, hn⟩ :=
    LeanFormalizations.Quasicategories.exists_innerFibration_cartesian_triangle_cancellation_counterexample
  have : InnerFibration p := ⟨hi⟩
  rw [← isCartesianEdge_iff_shared] at hg hh hn
  have hf := (isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last p s hg).2
    hh.isLocallyCartesianEdge
  exact ⟨A, B, p, this, _, hf, fun ⟨f', hf', h₀, h₁⟩ ↦
    hn (isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge hf hf' h₀ h₁)⟩

-- Remark 2.4.2.14 (a) in the same triangle: its last and long edges are Cartesian and its first
-- edge is not, so no Cartesian edge has the image and the target of the first edge.
example : ∃ (A B : SSet.{0}) (p : A ⟶ B) (_ : InnerFibration p) (σ : (Δ[2] : SSet.{0}) ⟶ A),
    IsCartesianEdge p (stdSimplex.δ 0 ≫ σ) ∧ IsCartesianEdge p (stdSimplex.δ 1 ≫ σ) ∧
      ¬ ∃ f' : (Δ[1] : SSet.{0}) ⟶ A, IsCartesianEdge p f' ∧
        stdSimplex.δ 0 ≫ f' = stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ σ ∧
          f' ≫ p = (stdSimplex.δ 2 ≫ σ) ≫ p := by
  obtain ⟨A, B, p, s, -, hi, hg, hh, hn⟩ :=
    LeanFormalizations.Quasicategories.exists_innerFibration_cartesian_triangle_cancellation_counterexample
  have : InnerFibration p := ⟨hi⟩
  rw [← isCartesianEdge_iff_shared] at hg hh hn
  exact ⟨A, B, p, this, s, hg, hh, fun ⟨f', hf', h₀, h₁⟩ ↦
    hn (isCartesianEdge_first_of_isLocallyCartesianEdge_long s hg hh.isLocallyCartesianEdge hf'
      h₀ h₁)⟩

-- The final sentence of Remark 2.4.2.14, derived from (a) and (b): for a Cartesian fibration,
-- the first edge of a 2-simplex whose last edge is Cartesian is Cartesian if and only if its
-- long edge is. The Cartesian lifts `f̃` and `h̃` exist because `p` is a Cartesian fibration.
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hg : IsCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔ IsCartesianEdge p (stdSimplex.δ 1 ≫ σ) := by
  have := hp.innerFibration
  constructor
  · intro hf
    obtain ⟨h', h'₀, h'₁, hh'⟩ := hp.2 ((stdSimplex.δ 1 ≫ σ) ≫ p)
      (stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ σ) (by simp only [Category.assoc])
    exact isCartesianEdge_long_of_isLocallyCartesianEdge_first σ hg hf.isLocallyCartesianEdge hh'
      h'₀ h'₁
  · intro hh
    obtain ⟨f', f'₀, f'₁, hf'⟩ := hp.2 ((stdSimplex.δ 2 ≫ σ) ≫ p)
      (stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ σ) (by simp only [Category.assoc])
    exact isCartesianEdge_first_of_isLocallyCartesianEdge_long σ hg hh.isLocallyCartesianEdge hf'
      f'₀ f'₁

-- Remark 2.4.2.13 over `Δ[0]`: the degenerate edge at a vertex of `Δ[1]` is Cartesian, from
-- the degenerate edge at the same vertex.
example (x : (Δ[1] : SSet.{u}) _⦋0⦌) : IsCartesianEdge toPoint (SSet.const (X := Δ[1]) x) :=
  isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge_of_quasicategory
    (isLocallyCartesianEdge_const toPoint x) (isPCartesianEdge_const toPoint x) rfl rfl

end

end LocallyCartesianConsequencesTests
