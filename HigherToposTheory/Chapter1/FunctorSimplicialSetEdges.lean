module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Edges of functor simplicial sets

Let `f g : K ⟶ C` be simplicial maps. An edge of the functor simplicial set
`Fun(K, C)` of HTT Notation 1.2.7.2 from the vertex of `f` to the vertex of `g`
corresponds to a simplicial homotopy from `f` to `g`: a map `K × Δ¹ ⟶ C`
whose restrictions to the two ends of `Δ¹` are `f` and `g`. The Book often
presents natural transformations, for instance the unit transformations of
[HTT Definition 5.2.2.7, April 2017, printed p. 342](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=360),
in this second form. The equivalence below identifies them with morphisms of
the functor simplicial set.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-- A vertex of the functor simplicial set gives the map obtained by
restricting its product map along the unique map to the point. -/
theorem functorSimplicialSetVertexEquiv_apply (x : (functorSimplicialSet K C) _⦋0⦌) :
    functorSimplicialSetVertexEquiv K C x =
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫
        functorSimplicialSetSimplexEquiv K C ⦋0⦌ x := by
  simp only [functorSimplicialSetVertexEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id]
  congr 1

/-- The faces of an edge of the functor simplicial set restrict its product
map to the corresponding ends of the interval. -/
theorem functorSimplicialSetVertexEquiv_δ (e : (functorSimplicialSet K C) _⦋1⦌) (i : Fin 2) :
    functorSimplicialSetVertexEquiv K C ((functorSimplicialSet K C).δ i e) =
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ i) ≫
        functorSimplicialSetSimplexEquiv K C ⦋1⦌ e := by
  rw [functorSimplicialSetVertexEquiv_apply]
  change _ ≫ functorSimplicialSetSimplexEquiv K C ⦋0⦌
    ((functorSimplicialSet K C).map (SimplexCategory.δ i).op e) = _
  rw [functorSimplicialSetSimplexEquiv_naturality, ← Category.assoc]
  congr 1

/-- The source of an edge of the functor simplicial set is the restriction
of its product map along `ι₀`. -/
theorem functorSimplicialSetVertexEquiv_δ_one (e : (functorSimplicialSet K C) _⦋1⦌) :
    functorSimplicialSetVertexEquiv K C ((functorSimplicialSet K C).δ 1 e) =
      SSet.ι₀ ≫ functorSimplicialSetSimplexEquiv K C ⦋1⦌ e := by
  rw [functorSimplicialSetVertexEquiv_δ, SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
  rfl

/-- The target of an edge of the functor simplicial set is the restriction
of its product map along `ι₁`. -/
theorem functorSimplicialSetVertexEquiv_δ_zero (e : (functorSimplicialSet K C) _⦋1⦌) :
    functorSimplicialSetVertexEquiv K C ((functorSimplicialSet K C).δ 0 e) =
      SSet.ι₁ ≫ functorSimplicialSetSimplexEquiv K C ⦋1⦌ e := by
  rw [functorSimplicialSetVertexEquiv_δ, SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
  rfl

/-- Edges of the functor simplicial set between the vertices of two maps
correspond to simplicial homotopies between the maps. The homotopy is the
product map of the edge. -/
@[expose]
def functorSimplicialSetEdgeEquiv (f g : K ⟶ C) :
    SSet.Edge ((functorSimplicialSetVertexEquiv K C).symm f)
        ((functorSimplicialSetVertexEquiv K C).symm g) ≃ SSet.Homotopy f g where
  toFun e :=
    { h := functorSimplicialSetSimplexEquiv K C ⦋1⦌ e.edge
      h₀ := by
        change SSet.ι₀ ≫ _ = f
        rw [← functorSimplicialSetVertexEquiv_δ_one, e.src_eq, Equiv.apply_symm_apply]
      h₁ := by
        change SSet.ι₁ ≫ _ = g
        rw [← functorSimplicialSetVertexEquiv_δ_zero, e.tgt_eq, Equiv.apply_symm_apply]
      rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  invFun H := SSet.Edge.mk ((functorSimplicialSetSimplexEquiv K C ⦋1⦌).symm H.h)
    ((Equiv.eq_symm_apply _).2 (by
      rw [functorSimplicialSetVertexEquiv_δ_one, Equiv.apply_symm_apply]
      exact SSet.Homotopy.h₀ H))
    ((Equiv.eq_symm_apply _).2 (by
      rw [functorSimplicialSetVertexEquiv_δ_zero, Equiv.apply_symm_apply]
      exact SSet.Homotopy.h₁ H))
  left_inv e := SSet.Edge.ext ((functorSimplicialSetSimplexEquiv K C ⦋1⦌).symm_apply_apply e.edge)
  right_inv H := SSet.RelativeMorphism.Homotopy.ext
    ((functorSimplicialSetSimplexEquiv K C ⦋1⦌).apply_symm_apply H.h)

/-- The homotopy of an edge of the functor simplicial set is its product map. -/
@[simp]
theorem functorSimplicialSetEdgeEquiv_apply_h {f g : K ⟶ C}
    (e : SSet.Edge ((functorSimplicialSetVertexEquiv K C).symm f)
      ((functorSimplicialSetVertexEquiv K C).symm g)) :
    (functorSimplicialSetEdgeEquiv f g e).h = functorSimplicialSetSimplexEquiv K C ⦋1⦌ e.edge :=
  rfl

/-- The edge of a homotopy is the simplex of its product map. -/
@[simp]
theorem functorSimplicialSetEdgeEquiv_symm_apply_edge {f g : K ⟶ C} (H : SSet.Homotopy f g) :
    ((functorSimplicialSetEdgeEquiv f g).symm H).edge =
      (functorSimplicialSetSimplexEquiv K C ⦋1⦌).symm H.h :=
  rfl

end

end HigherToposTheory
