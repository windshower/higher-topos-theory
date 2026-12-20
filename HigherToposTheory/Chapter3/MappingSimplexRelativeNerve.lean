module

public import HigherToposTheory.Chapter3.RelativeNerve
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexQuasiEquivalence
import all HigherToposTheory.Chapter3.RelativeNerve

/-!
# Mapping simplices and relative nerves of ordinal diagrams

For the prescribed covariant diagram on a finite ordinal, the original
mapping simplex maps to the actual relative nerve. Each initial segment
uses the original first-fiber simplex restricted to that segment and
transported by the diagram to the segment's last vertex. The comparison
lies over the standard nerve isomorphism, and retains the strict vertex
fibers and the degenerate coordinates of the printed marked edges.

The constructions are those of HTT Remark 3.2.2.1 and Definition 3.2.5.2
(April 2017, printed pp. 179 and 195,
[PDF p. 197](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=197) and
[PDF p. 213](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=213)).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open RelativeNerve

/-- The strict ordinal diagram viewed in the universe of the relative nerve. -/
abbrev relativeNerveOrdinalDiagram {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    ULift.{u} (Fin (n + 1)) ⥤ SSet.{u} :=
  (ULift.orderIso : ULift.{u} (Fin (n + 1)) ≃o Fin (n + 1)).monotone.functor ⋙ A

/-- The projection of the relative nerve, over the original standard simplex. -/
abbrev relativeNerveOrdinalProjection {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    relativeNerve (relativeNerveOrdinalDiagram A) ⟶ Δ[n] :=
  relativeNerveProjection _ ≫ (stdSimplex.isoNerve.{u} n).inv

set_option backward.isDefEq.respectTransparency false in
private def mappingSimplexToRelativeSimplex {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (d : SimplexCategory) (f : d ⟶ ⦋n⦌)
    (x : (A.obj (f.toOrderHom 0)).obj (op d)) :
    Simplex (relativeNerveOrdinalDiagram A) d.len where
  base := ((ULift.orderIso : ULift.{u} (Fin (n + 1)) ≃o Fin (n + 1)).symm.monotone.comp
    f.toOrderHom.monotone).functor
  value j := stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
    SSet.yonedaEquiv.symm x ≫ A.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le j)))
  compatible {i j} h := by
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, prefixInclusion_comp]
    change _ = (stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ i.isLt)) ≫
      SSet.yonedaEquiv.symm x ≫ A.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le i)))) ≫
      A.map (homOfLE (f.toOrderHom.monotone h))
    simp only [Category.assoc, ← Functor.map_comp]
    congr 3

set_option backward.isDefEq.respectTransparency false in
/-- The actual comparison from a covariant mapping simplex to the relative
nerve of the same diagram, over the lifted ordinal. -/
def covariantMappingSimplexToRelativeNerve {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    covariantMappingSimplex A ⟶ relativeNerve (relativeNerveOrdinalDiagram A) where
  app d := ↾fun ⟨f, x⟩ ↦ mappingSimplexToRelativeSimplex A d.unop f x
  naturality {d d'} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    change stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
        SSet.yonedaEquiv.symm ((A.map (covariantMappingSimplexFirstVertexMap r f)).app d'
          ((A.obj _).map r x)) ≫ A.map (homOfLE _) =
      stdSimplex.map (prefixRestriction r.unop j) ≫
        stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ (r.unop.toOrderHom j).isLt)) ≫
          SSet.yonedaEquiv.symm x ≫ A.map (homOfLE _)
    have hx : SSet.yonedaEquiv.symm ((A.map (covariantMappingSimplexFirstVertexMap r f)).app d'
        ((A.obj _).map r x)) =
      stdSimplex.map r.unop ≫ SSet.yonedaEquiv.symm x ≫
        A.map (covariantMappingSimplexFirstVertexMap r f) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
        ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    rw [hx]
    simp only [Category.assoc, ← Functor.map_comp_assoc, prefixRestriction_comp_inclusion,
      ← Functor.map_comp]
    congr 3

/-- The comparison is over the original standard simplex. -/
theorem covariantMappingSimplexToRelativeNerve_projection {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    covariantMappingSimplexToRelativeNerve A ≫ relativeNerveOrdinalProjection A =
      covariantMappingSimplexProjection A := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, x⟩
  change (stdSimplex.isoNerve.{u} n).inv.app d
      (mappingSimplexToRelativeSimplex A d.unop f x).base =
    stdSimplex.objEquiv.symm f
  apply stdSimplex.ext
  intro i
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalVertex_toNerve {n : ℕ} (i : Fin (n + 1)) :
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ (stdSimplex.isoNerve.{u} n).hom =
      SSet.const (nerveEquiv.symm (ULift.up i)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  apply nerveEquiv.injective
  rfl

private theorem isPullback_relativeNerveOrdinalFiber {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (i : Fin (n + 1)) :
    IsPullback (relativeNerveFiberInclusion (relativeNerveOrdinalDiagram A) (ULift.up i))
      (stdSimplex.isTerminalObj₀.from (A.obj i)) (relativeNerveOrdinalProjection A)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) := by
  let b := stdSimplex.isoNerve.{u} n
  refine (isPullback_relativeNerveFiber (relativeNerveOrdinalDiagram A) (ULift.up i)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) b.symm
      (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by simp [relativeNerveOrdinalProjection]; rfl) ?_
  rw [← ordinalVertex_toNerve i, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Iso.refl_hom,
    Category.comp_id, Category.id_comp]

/-- The actual strict vertex fiber of the ordinal relative nerve is the
original diagram value. -/
def relativeNerveOrdinalFiberIso {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) (i : Fin (n + 1)) :
    A.obj i ≅ pullback (relativeNerveOrdinalProjection A)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) :=
  (isPullback_relativeNerveOrdinalFiber A i).isoPullback

@[reassoc]
theorem relativeNerveOrdinalFiberIso_hom_fst {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) (i : Fin (n + 1)) :
    (relativeNerveOrdinalFiberIso A i).hom ≫ pullback.fst _ _ =
      relativeNerveFiberInclusion (relativeNerveOrdinalDiagram A) (ULift.up i) :=
  (isPullback_relativeNerveOrdinalFiber A i).isoPullback_hom_fst

set_option backward.isDefEq.respectTransparency false in
private theorem mappingSimplexToRelativeNerve_fiberInclusion {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (i : Fin (n + 1)) :
    ((covariantMappingSimplexVertexFiberIso A i).inv ≫ pullback.fst _ _) ≫
      covariantMappingSimplexToRelativeNerve A =
      relativeNerveFiberInclusion (relativeNerveOrdinalDiagram A) (ULift.up i) := by
  rw [covariantMappingSimplexVertexFiberIso_inv_fst]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let g := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  change (covariantMappingSimplexToRelativeNerve A).app d
    ((covariantMappingSimplexMap A g).app d
      ((covariantMappingSimplexZeroIso (g.toOrderHom.toFunctor ⋙ A)).inv.app d x)) = _
  rw [covariantMappingSimplexZeroIso_inv_app]
  change mappingSimplexToRelativeSimplex A d.unop (SimplexCategory.const d.unop ⦋n⦌ i) x =
    constantBaseSimplex (relativeNerveOrdinalDiagram A) (ULift.up i) d.unop x
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      SSet.yonedaEquiv.symm x ≫ A.map (homOfLE (le_rfl : i ≤ i)) =
    stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫ SSet.yonedaEquiv.symm x
  rw [show homOfLE (le_rfl : i ≤ i) = 𝟙 i from Subsingleton.elim _ _, A.map_id, Category.comp_id]

/-- The actual comparison on strict vertex fibers is the canonical isomorphism
with the original diagram value. -/
theorem covariantMappingSimplexToRelativeNerve_fiberComparison {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (i : Fin (n + 1)) :
    covariantMappingSimplexFiberComparison A (relativeNerveOrdinalProjection A)
      (covariantMappingSimplexToRelativeNerve A) (covariantMappingSimplexToRelativeNerve_projection A) i =
      (relativeNerveOrdinalFiberIso A i).hom := by
  apply pullback.hom_ext
  · rw [covariantMappingSimplexFiberComparison_fst, relativeNerveOrdinalFiberIso_hom_fst, ← Category.assoc]
    exact mappingSimplexToRelativeNerve_fiberInclusion A i
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every marked edge of the mapping simplex has a degenerate target-value
edge after applying the relative-nerve comparison. -/
theorem covariantMappingSimplexToRelativeNerve_marked {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A) (he : e ∈ covariantMappingSimplexMarkedEdges A) :
    let z := SSet.yonedaEquiv (e ≫ covariantMappingSimplexToRelativeNerve A)
    SSet.yonedaEquiv (z.value (1 : Fin 2)) ∈
      ((relativeNerveOrdinalDiagram A).obj (z.base.obj 1)).degenerate 1 := by
  obtain ⟨⟨f, x⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  have hx := (covariantMappingSimplexMarkedEdges_yonedaEquiv_symm A f x).1 he
  dsimp only
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv (stdSimplex.map (prefixInclusion (le_refl 1)) ≫
    SSet.yonedaEquiv.symm x ≫ A.map (homOfLE (f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)))) ∈
      (A.obj (f.toOrderHom 1)).degenerate 1
  rw [prefixInclusion_id, stdSimplex.{u}.map_id ⦋1⦌, Category.id_comp, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  exact SSet.degenerate_app_apply hx _

end

end HigherToposTheory
