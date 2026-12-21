module

import HigherToposTheory.Chapter1.ReedyLatchingEnlargement
import HigherToposTheory.Chapter1.ReedySimplexCategory
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# A proper simplex factorization in two orientations

The constant map from the edge to the middle vertex of the triangle factors
through a genuine codegeneracy. Both enlarged diagrams retain this arrow
and the distinguished right factor, or its reversed left factor.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.ReedyLatchingEnlargement

private abbrev R := simplexReedyCategory
private abbrev j := ⦋2⦌
private abbrev S : ObjectProperty (Over j) := fun a ↦ a.left.len < 2
private abbrev T : ObjectProperty (Under (op j)) := fun a ↦ a.right.unop.len < 2

private theorem degree_mono {a b : SimplexCategory} (h : R.Precedes a b) : a.len ≤ b.len := by
  induction h with
  | refl => exact le_rfl
  | tail _ step ih =>
    exact ih.trans (SimplexCategory.reedyStructure.deg_lt_of_reedyStep step).le

private theorem overEnlargement : R.IsLatchingEnlargement S where
  contains a hr hn := by
    let : Mono a.hom := SimplexCategory.mono_iff_injective.2 ((simplexReedyCategory_right_iff _).1 hr)
    exact lt_of_le_of_ne (SimplexCategory.len_le_of_mono a.hom) (fun e ↦ hn (SimplexCategory.ext e))
  excludes _ ha h := (Nat.not_le_of_lt ha) (degree_mono h)

private theorem underEnlargement : R.op.IsMatchingEnlargement T where
  contains a hl hn := by
    have hr : R.right a.hom.unop := hl
    let : Mono a.hom.unop := SimplexCategory.mono_iff_injective.2 ((simplexReedyCategory_right_iff _).1 hr)
    exact lt_of_le_of_ne (SimplexCategory.len_le_of_mono a.hom.unop)
      (fun e ↦ hn (congrArg op (SimplexCategory.ext e)))
  excludes _ ha h := (Nat.not_le_of_lt ha) (degree_mono ((R.precedes_op_iff).1 h))

private abbrev leftFactor : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.σ 0
private abbrev rightFactor : ⦋0⦌ ⟶ j := SimplexCategory.const ⦋0⦌ j 1
private abbrev arrow : ⦋1⦌ ⟶ j := leftFactor ≫ rightFactor
private abbrev fullOver : S.FullSubcategory := ⟨Over.mk arrow, by decide⟩
private abbrev fullUnder : T.FullSubcategory := ⟨Under.mk arrow.op, by decide⟩

private def originalFactorization : R.left.MapFactorizationData R.right fullOver.obj.hom where
  Z := ⦋0⦌
  i := leftFactor
  p := rightFactor
  fac := rfl
  hi := (simplexReedyCategory_left_iff _).2 (SimplexCategory.epi_iff_surjective.1 inferInstance)
  hp := (simplexReedyCategory_right_iff _).2 (fun x y _ ↦ (Subsingleton.elim (α := Fin 1) x y))

private def vertices : SimplexCategory ⥤ Type where
  obj n := Fin (n.len + 1)
  map f := ↾f.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cone leg for the actual non-right arrow in the enlarged overcategory
and the cone leg for its reversal both compute the same middle vertex. -/
example :
    (R.factorLatchingTriangle overEnlargement fullOver originalFactorization).hom.hom.left =
      SimplexCategory.σ 0 ∧
    (colimit.ι (ReedyCategory.enlargedLatchingDiagram (S := S) vertices) fullOver ≫
      ReedyCategory.enlargedLatchingMap vertices) (1 : Fin 2) = (1 : Fin 3) ∧
    ((ReedyCategory.enlargedMatchingMap (Functor.op vertices) ≫
      limit.π (ReedyCategory.enlargedMatchingDiagram (T := T) (Functor.op vertices))
        fullUnder).unop) (1 : Fin 2) = (1 : Fin 3) := by
  refine ⟨R.factorLatchingTriangle_hom_left _ _ _, ?_, ?_⟩
  · erw [ReedyCategory.enlargedLatchingMap_ι]
    rfl
  · erw [ReedyCategory.enlargedMatchingMap_π]
    rfl

/-- The original canonical matching map on the opposite diagram has the
same enlarged projection through the actual matching comparison. -/
example :
    (((R.op.matchingMap (Functor.op vertices) (op j) ≫
      (R.op.matchingEnlargementIso underEnlargement (Functor.op vertices)).hom) ≫
      limit.π (ReedyCategory.enlargedMatchingDiagram (T := T) (Functor.op vertices))
        fullUnder).unop) (0 : Fin 2) = (1 : Fin 3) := by
  have h := R.op.enlargedMatchingMap_comp_matchingEnlargementIso_inv underEnlargement (Functor.op vertices)
  have h' := ((R.op.matchingEnlargementIso underEnlargement (Functor.op vertices)).eq_comp_inv).1 h.symm
  erw [h', ReedyCategory.enlargedMatchingMap_π]
  rfl

/-- The incoming comparison carries the original colimit injection of the
right factor to the same middle vertex. -/
example :
    ((colimit.ι (ReedyCategory.rightSieveDiagram vertices (R.latchingObjects j))
      (R.factorLatchingIndex overEnlargement fullOver originalFactorization) ≫
      (R.latchingEnlargementIso overEnlargement vertices).hom) ≫
      ReedyCategory.enlargedLatchingMap vertices) (0 : Fin 1) = (1 : Fin 3) := by
  erw [Category.assoc, ReedyCategory.latchingEnlargementIso_comp, ReedyCategory.latchingMap_ι,
    ReedyCategory.factorLatchingIndex_hom]
  rfl

end HigherToposTheory.Examples.ReedyLatchingEnlargement
