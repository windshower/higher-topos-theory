module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Shared helpers for factorization systems

Small helpers used by the factorization-system modules of
[HTT §5.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=387) and by several Chapter 6
modules. The module imports little, so that callers outside §5.2.8 can use the helpers without
importing `Chapter5/FullFactorizationSystem`. `Chapter5/FactorizationSystems` re-exports it.

- `edgeSource`, `edgeTarget` and `IsEquivalenceEdge`: the endpoints of an edge `Δ[1] ⟶ C`, and
  the condition that the edge is an equivalence of `C`.
- `ordinalProductMap`: the map `Δ[a] × Δ[b] ⟶ Δ[c]` induced by a monotone map
  `[a] × [b] → [c]`. `intervalMin` and `intervalMax` are the minimum and the maximum
  `Δ¹ × Δ¹ ⟶ Δ¹`.
- `curry_vertex`: the vertex of `Fun(A, C)` at `x` of the curried map of `F : A × K ⟶ C` is the
  restriction of `F` to `A × {x}`.
- `isIso_homMk_of_edge_eq`: two edges of `C` with the same underlying `1`-simplex are equivalences
  together. `edgeIso_of_invStruct`: an edge with an inverse gives an isomorphism of its endpoints
  in the homotopy category.
- `isEquivalenceEdge_iff_pointwise`: an edge of `Fun(S, C)` is an equivalence exactly when each of
  its components is. This reads the shared criterion
  `LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff` in terms of
  `IsEquivalenceEdge`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Edges and equivalences -/

/-- The source vertex `f(0)` of an edge `f : Δ[1] ⟶ C`. -/
abbrev edgeSource {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : C _⦋0⦌ :=
  f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

/-- The target vertex `f(1)` of an edge `f : Δ[1] ⟶ C`. -/
abbrev edgeTarget {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : C _⦋0⦌ :=
  f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)

/-- An edge `f : Δ[1] ⟶ C` is an equivalence in the ∞-category `C` when its class in the
homotopy category `hC` is an isomorphism. -/
@[expose]
def IsEquivalenceEdge {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f)))

/-- Two edges of `C` with the same underlying `1`-simplex are equivalences together: transport
`IsIso (homMk e)` along an equality of underlying simplices. -/
theorem isIso_homMk_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} (e : C.Edge x y) (e' : C.Edge x' y')
    (h : e.edge = e'.edge) (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    IsIso (SSet.HomotopyCategory.homMk e') := by
  have hx : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  have hy : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst hx hy
  exact Edge.ext h ▸ he

/-- An edge `e : Δ[1] ⟶ X` with an inverse gives an isomorphism between its endpoints in the
homotopy category. -/
theorem edgeIso_of_invStruct {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    Nonempty (HomotopyCategory.mk (edgeSource e) ≅ HomotopyCategory.mk (edgeTarget e)) := by
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have h₀ : X.δ 1 (SSet.yonedaEquiv e) = edgeSource e := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  have h₁ : X.δ 0 (SSet.yonedaEquiv e) = edgeTarget e := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  have : IsIso (HomotopyCategory.homMk a) :=
    (isIso_homMk_iff_nonempty_invStruct a).2 he
  exact ⟨eqToIso (congrArg HomotopyCategory.mk h₀.symm) ≪≫
    asIso (HomotopyCategory.homMk a) ≪≫ eqToIso (congrArg HomotopyCategory.mk h₁)⟩

/-! ### Maps of products of standard simplices -/

/-- The map `Δ[a] × Δ[b] ⟶ Δ[c]` induced by a monotone map `k : [a] × [b] → [c]`: a pair of
simplices `(σ, τ)` goes to the simplex `i ↦ k (σ i, τ i)`. -/
@[expose] def ordinalProductMap {a b c : ℕ} (k : Fin (a + 1) × Fin (b + 1) →o Fin (c + 1)) :
    (Δ[a] : SSet.{u}) ⊗ Δ[b] ⟶ Δ[c] where
  app d := TypeCat.ofHom fun z : ((Δ[a] : SSet.{u}) ⊗ Δ[b]).obj d ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ k ((stdSimplex.objEquiv z.1).toOrderHom i,
        (stdSimplex.objEquiv z.2).toOrderHom i),
        fun _ _ h ↦ k.monotone
          ⟨(stdSimplex.objEquiv z.1).toOrderHom.monotone h,
            (stdSimplex.objEquiv z.2).toOrderHom.monotone h⟩⟩)
  naturality _ _ _ := by
    ext z
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    rfl

/-- The minimum `Δ¹ × Δ¹ ⟶ Δ¹`, `(i, j) ↦ min i j`. -/
@[expose] def intervalMin : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] :=
  ordinalProductMap ⟨fun p ↦ min p.1 p.2, fun _ _ h ↦ min_le_min h.1 h.2⟩

/-- The maximum `Δ¹ × Δ¹ ⟶ Δ¹`, `(i, j) ↦ max i j`. -/
@[expose] def intervalMax : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] :=
  ordinalProductMap ⟨fun p ↦ max p.1 p.2, fun _ _ h ↦ max_le_max h.1 h.2⟩

/-! ### Function spaces -/

/-- The vertex of `Fun(A, C)` at `x` of the curried map of `F : A × K ⟶ C` is the restriction of
`F` to `A × {x}`. -/
theorem curry_vertex {A K C : SSet.{u}} (F : A ⊗ K ⟶ C) (x : K _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv A C).symm ((curry F).app (op ⦋0⦌) x) =
      lift (𝟙 A) (SSet.const x) ≫ F := by
  have hx : SSet.yonedaEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) = x :=
    SSet.yonedaEquiv_const _
  apply (SSet.functionSpaceVertexEquiv A C).injective
  rw [Equiv.apply_symm_apply, ← hx, ← SSet.yonedaEquiv_comp, ← curry_natural_left,
    SSet.functionSpaceVertexEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curryHomEquiv'_apply, curry',
    ← curry_natural_left]
  rw [hx]
  congr 2

/-- An edge `a` of `Fun(S, C)` is an equivalence exactly when its component at every vertex `v`
of `S` is an equivalence of `C`. -/
theorem isEquivalenceEdge_iff_pointwise {S C : SSet.{u}} [C.Quasicategory]
    (a : (Δ[1] : SSet.{u}) ⟶ (ihom S).obj C) :
    IsEquivalenceEdge a ↔ ∀ v : S _⦋0⦌,
      IsEquivalenceEdge (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry a) := by
  unfold IsEquivalenceEdge
  rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  refine forall_congr' fun v ↦ ?_
  have h : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry a =
      a ≫ LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation S C v := by
    simp [uncurry_eq, LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation,
      ← Category.assoc, lift_whiskerLeft, comp_lift, SSet.comp_const]
  have eq : ((Edge.mk' (SSet.yonedaEquiv a)).map
        (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation S C v)).edge =
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫
        uncurry a))).edge := by
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, h, SSet.yonedaEquiv_comp]
  exact ⟨isIso_homMk_of_edge_eq _ _ eq, isIso_homMk_of_edge_eq _ _ eq.symm⟩

end

end HigherToposTheory
