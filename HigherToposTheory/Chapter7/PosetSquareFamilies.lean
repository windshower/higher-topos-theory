module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter7.FunctorFilteredColimits
public import HigherToposTheory.Chapter7.PosetConeCofinality
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Families of squares in a partially ordered set, and their colimits

Let `t ≤ u, v ≤ w` be four monotone maps from a partially ordered set `R` to a partially ordered set
`P`. For a diagram `F` on `Pᵒᵖ` they give the squares
```
  F(w(r)) ⟶ F(u(r))
    ↓          ↓
  F(v(r)) ⟶ F(t(r))
```
We construct them as one diagram on `Rᵒᵖ`, with values in the quasicategory of squares in `C`. Then
we use it to show that a square is a pullback square: this holds if each of the four objects of the
square at `r` is the colimit of the corresponding objects over a set `Q` of elements above `r`, if
the squares over `Q` are pullback squares, and if colimits of this shape in `C` are left exact.

[HTT Theorem 7.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=790) uses this for the
squares of `U ∪ U'`, `U`, `U'` and `U ∩ U'`, where `U` and `U'` are open neighbourhoods of compact
sets.

## Main definitions and results

- `PosetSquareFamily R P`: four monotone maps as above.
- `PosetSquareFamily.squares`: the family of squares in `C` given by a diagram on `Pᵒᵖ`, with its
  values at the elements of `R` (`squares_vertex`) and at the corners (`squares_corner`).
- `PosetSquareFamily.isPullbackSquare_of_isColimitDiagram`: the criterion for pullback squares.
- `isFiltered_nerve_op_posetSubAbove` and `small_nerve_op_posetSubAbove`: the shape of the colimit
  is filtered if `Q` is nonempty and directed downwards above `r`, and it is small if `R` is small.
-/

public section

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {P R : Type u} [PartialOrder P] [PartialOrder R]

/-! ### The shape of the colimits -/

/-- If the elements of `Q` above `r` form a nonempty set which is directed downwards, then the nerve
of its opposite is filtered. -/
theorem isFiltered_nerve_op_posetSubAbove {Q : R → Prop} {r : R}
    (hne : {a | r ≤ a ∧ Q a}.Nonempty) (hdir : DirectedOn (· ≥ ·) {a | r ≤ a ∧ Q a}) :
    IsFiltered (nerve (posetSubAbove Q r)ᵒᵖ) := by
  have : Nonempty (posetSubAbove Q r) := hne.elim fun a ha ↦ ⟨⟨a, ha⟩⟩
  have : IsCodirectedOrder (posetSubAbove Q r) := ⟨fun a b ↦ by
    obtain ⟨c, hc, hca, hcb⟩ := hdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, hca, hcb⟩⟩
  exact isFiltered_nerve_iff_ordinary.2 inferInstance

/-- The shape of the colimits is as small as `R`. -/
theorem small_nerve_op_posetSubAbove [Small.{v} R] (Q : R → Prop) (r : R) :
    FunctorToTypes.Small.{v} (nerve (posetSubAbove Q r)ᵒᵖ) :=
  small_nerve_op

/-! ### Families of squares -/

/-- Four monotone maps `t ≤ u, v ≤ w` from `R` to `P`. They give a square in `P` for each element of
`R`. -/
structure PosetSquareFamily (R P : Type u) [PartialOrder R] [PartialOrder P] where
  /-- The largest corner. -/
  w : R →o P
  /-- The first intermediate corner. -/
  u : R →o P
  /-- The second intermediate corner. -/
  v : R →o P
  /-- The smallest corner. -/
  t : R →o P
  hu : u ≤ w
  hv : v ≤ w
  htu : t ≤ u
  htv : t ≤ v

namespace PosetSquareFamily

variable (s : PosetSquareFamily R P)

/-- The corners of the squares, indexed as in `posetSquare`. -/
@[expose] def corner (p : SquarePoset.{u}) : R →o P :=
  match p.down with
  | (0, 0) => s.w
  | (1, 0) => s.u
  | (0, 1) => s.v
  | (1, 1) => s.t

private theorem corner_anti {p q : SquarePoset.{u}} (h : p ≤ q) : s.corner q ≤ s.corner p := by
  obtain ⟨⟨a, b⟩⟩ := p
  obtain ⟨⟨c, d⟩⟩ := q
  have hle : (a, b) ≤ (c, d) := h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact le_rfl
    | exact s.hu
    | exact s.hv
    | exact s.htu
    | exact s.htv
    | exact s.htu.trans s.hu
    | (exfalso; exact absurd hle (by decide))

private def functor : SquarePoset.{u} × Rᵒᵖ ⥤ Pᵒᵖ where
  obj x := op (s.corner x.1 x.2.unop)
  map {_ y} f := (homOfLE (((s.corner y.1).monotone (leOfHom f.2.unop)).trans
    (s.corner_anti (leOfHom f.1) _))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def product : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ nerve Rᵒᵖ ⟶ nerve Pᵒᵖ :=
  (squareIsoNerve.hom ▷ nerve Rᵒᵖ) ≫ (nerveProdIso _ _).inv ≫ nerveMap s.functor

variable {C : SSet.{u}} (F : nerve Pᵒᵖ ⟶ C)

/-- The family of squares in `C`, as a diagram on `Rᵒᵖ`. -/
def squares : nerve Rᵒᵖ ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C :=
  curry (s.product ≫ F)

/-- Evaluation of the family at a vertex of the square is the composite of `F` with the map that
gives the corresponding corner. -/
theorem squares_corner (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    s.squares F ≫ evalAtVertex x C =
      nerveMap (s.corner ((squareIsoNerve.hom.app _ x : ComposableArrows _ 0).obj
        0)).monotone.functor.op ≫ F := by
  rw [comp_evalAtVertex, squares, uncurry_curry, ← Category.assoc]
  congr 1

/-- The vertex of a curried map. -/
private theorem functionSpaceVertexEquiv_symm_curry {A T D : SSet.{u}} (φ : A ⊗ T ⟶ D)
    (t : T _⦋0⦌) : (functionSpaceVertexEquiv A D).symm ((curry φ).app (op ⦋0⦌) t) =
      lift (𝟙 A) (SSet.const t) ≫ φ := by
  apply (functionSpaceVertexEquiv A D).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  let e := isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (e.inv ≫ curry' (lift (𝟙 A) (SSet.const t) ≫ φ) ≫ 𝟙 _))
  rw [Equiv.symm_apply_apply, Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, curry', uncurry_curry]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [rightUnitor_hom]
  · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- The value of the family at an element `r` is the square of `F` at the four corners of `r`. -/
theorem squares_vertex (r : R) :
    (functionSpaceVertexEquiv _ C).symm ((s.squares F).app (op ⦋0⦌) (posetOpVertex r)) =
      posetSquare (s.hu r) (s.hv r) (s.htu r) (s.htv r) ≫ F := by
  rw [squares, functionSpaceVertexEquiv_symm_curry, ← Category.assoc]
  congr 1
  have h : Functor.prod' (𝟭 _) ((Functor.const _).obj (op r)) ⋙ s.functor =
      posetSquareFunctor (s.hu r) (s.hv r) (s.htu r) (s.htv r) := by
    refine CategoryTheory.Functor.ext (fun ⟨a, b⟩ ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    fin_cases a <;> fin_cases b <;> rfl
  rw [posetSquare, ← h]
  rfl

/-- **Pullback squares from colimits of pullback squares.** Let `Q` be a set of elements of `R`, and
suppose that colimits over the opposite of the set of all `a ≥ r` in `Q` are left exact in `C`. If
each corner of the square at `r` is the colimit of the corners of the squares at these elements `a`,
and if the squares at these elements are pullback squares, then the square at `r` is a pullback
square. -/
theorem isPullbackSquare_of_isColimitDiagram [C.Quasicategory] {Q : R → Prop} {r : R}
    (L : LeftExactColimit (nerve (posetSubAbove Q r)ᵒᵖ) C)
    (hcorner : ∀ p, IsColimitDiagram
      (posetCocone Q r ≫ nerveMap (s.corner p).monotone.functor.op ≫ F))
    (hsq : ∀ a, r ≤ a → Q a →
      IsPullbackSquare (posetSquare (s.hu a) (s.hv a) (s.htu a) (s.htv a) ≫ F)) :
    IsPullbackSquare (posetSquare (s.hu r) (s.hv r) (s.htu r) (s.htv r) ≫ F) := by
  let q : simplicialRightCone (nerve (posetSubAbove Q r)ᵒᵖ) ⟶
      (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C := posetCocone Q r ≫ s.squares F
  have hapex : colimitConeApex q = (s.squares F).app (op ⦋0⦌) (posetOpVertex r) := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ posetCocone Q r ≫ s.squares F) = _
    rw [posetCocone_inr_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
  have h := L.isPullbackSquare_colimitConeApex q (fun x ↦ ?_) fun i ↦ ?_
  · rwa [hapex, squares_vertex] at h
  · change IsColimitDiagram (posetCocone Q r ≫ s.squares F ≫ evalAtVertex x C)
    rw [squares_corner]
    exact hcorner _
  · obtain ⟨a, rfl⟩ := nerveVertex_surjective i
    have hbase : simplicialRightConeDiagram.app (nerve (posetSubAbove Q r)ᵒᵖ) ≫ q =
        nerveMap (posetSubAboveIncl Q r) ≫ s.squares F := posetCocone_inl_assoc Q r _
    have ha : (nerveMap (posetSubAboveIncl Q r)).app (op ⦋0⦌) (nerveVertex a) =
        posetOpVertex a.unop.1 := ComposableArrows.ext₀ rfl
    have h' := hsq a.unop.1 a.unop.2.1 a.unop.2.2
    rw [← squares_vertex, ← ha] at h'
    rw [hbase]
    exact h'

end PosetSquareFamily

end

end HigherToposTheory
