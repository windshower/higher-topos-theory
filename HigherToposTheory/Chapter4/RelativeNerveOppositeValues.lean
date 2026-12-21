module

public import HigherToposTheory.Chapter3.RelativeNerveQuillen
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits

import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison

/-!
# The relative nerve and opposites of the values

Objectwise equivalent diagrams of Kan complexes have equivalent relative nerves over the
ordinary nerve. A Kan complex is naturally equivalent to its opposite: reversing the vertices
of the topological simplices identifies a singular simplicial set with its opposite. So the
relative nerves of `F` and of `F ⋙ SSet.opFunctor` are related by covariant equivalences of
left fibrations. This removes the opposite from the classification of a strict Kan diagram in
`strictKanDiagram_relativeNerve_classifies`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open Convexity (StdSimplex)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

section Reversal

/-- Reversal of the vertices of a topological simplex. -/
private def reverseSimplex (n : SimplexCategory) :
    SimplexCategory.toTop.{u}.obj n ⟶ SimplexCategory.toTop.{u}.obj n :=
  TopCat.uliftFunctor.map (TopCat.ofHom ⟨StdSimplex.map Fin.rev, StdSimplex.continuous_map ℝ _⟩)

private theorem reverseSimplex_reverseSimplex (n : SimplexCategory) :
    reverseSimplex.{u} n ≫ reverseSimplex n = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  apply ULift.ext
  change (x.map Fin.rev).map Fin.rev = x
  rw [StdSimplex.map_map]
  simp only [Fin.rev_rev]
  exact StdSimplex.map_id x

private theorem map_reverseSimplex {m n : SimplexCategory} (f : m ⟶ n) :
    SimplexCategory.toTop.{u}.map (SimplexCategory.rev.map f) ≫ reverseSimplex n =
      reverseSimplex m ≫ SimplexCategory.toTop.map f := by
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  apply ULift.ext
  change (x.map (SimplexCategory.rev.map f).toOrderHom).map Fin.rev =
    (x.map Fin.rev).map f.toOrderHom
  rw [StdSimplex.map_map, StdSimplex.map_map]
  congr 1
  funext i
  exact Fin.rev_rev _

private theorem reverseSimplex_assoc {n : SimplexCategory} {X : TopCat.{u}}
    (x : SimplexCategory.toTop.obj n ⟶ X) : reverseSimplex n ≫ reverseSimplex n ≫ x = x := by
  rw [← Category.assoc, reverseSimplex_reverseSimplex, Category.id_comp]

/-- A singular simplicial set is naturally isomorphic to its opposite, by reversal of the
topological simplices. -/
def singularOpIso : TopCat.toSSet.{u} ⋙ SSet.opFunctor ≅ TopCat.toSSet :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents
    (fun n ↦ Equiv.toIso
      { toFun x := ULift.up (reverseSimplex n.unop ≫ ULift.down (opObjEquiv x))
        invFun x := opObjEquiv.symm (ULift.up (reverseSimplex n.unop ≫ x.down))
        left_inv _ := congrArg ULift.up (reverseSimplex_assoc _)
        right_inv _ := congrArg ULift.up (reverseSimplex_assoc _) })
    (fun {m n} f ↦ by
      apply ConcreteCategory.hom_ext
      rintro ⟨x⟩
      apply congrArg ULift.up
      change reverseSimplex n.unop ≫
          SimplexCategory.toTop.map (SimplexCategory.rev.map f.unop) ≫ x =
        SimplexCategory.toTop.map f.unop ≫ reverseSimplex m.unop ≫ x
      have h := map_reverseSimplex.{u} (SimplexCategory.rev.map f.unop)
      rw [SimplexCategory.rev_map_rev_map] at h
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ x) h.symm).trans (Category.assoc _ _ _))))
    (fun _ ↦ rfl)

end Reversal

namespace RelativeNerve

variable {C : Type u} [SmallCategory C]

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

private theorem isFibrant_of_kanValues (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) :
    IsFibrant F := by
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  intro c
  let e := (evaluation C SSet.{u}).obj c
  have hT : IsTerminal ((⊤_ (C ⥤ SSet.{u})).obj c) := terminalIsTerminal.isTerminalObj e
  exact (modelCategoryQuillen.fibration_iff ((terminal.from F).app c)).1
    ((isFibrant_iff_of_isTerminal _ hT).1 (hF c))

/-- An objectwise weak equivalence between diagrams of Kan complexes gives equivalent relative
nerves. -/
theorem relativeNerve_covariantZigzag_of_weakEquivalence {F G : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) (η : F ⟶ G)
    (hη : ∀ c, simplicialGeometricWeakEquivalences (η.app c)) :
    LeftFibrationCovariantZigzag (Over.mk (relativeNerveProjection F))
      (Over.mk (relativeNerveProjection G)) := by
  obtain ⟨M, _, _, hC, hW, _, _, _⟩ := exists_covariantModelCategory (nerve C)
  let := M
  let := isFibrant_of_kanValues F hF
  let := isFibrant_of_kanValues G hG
  let : WeakEquivalence η := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    exact hη
  have h := (isQuillenAdjunction_relativeNerve hC hW).map_fibrant_weakEquivalence η
  rw [weakEquivalence_iff, hW] at h
  exact Relation.EqvGen.rel _ _ ⟨leftFibrations_relativeNerveProjection F hF,
    leftFibrations_relativeNerveProjection G hG, _, h⟩

/-- The relative nerves of a diagram of Kan complexes and of the diagram of their opposites are
related by covariant equivalences of left fibrations. -/
theorem relativeNerve_covariantZigzag_opFunctor (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) :
    LeftFibrationCovariantZigzag (Over.mk (relativeNerveProjection (F ⋙ SSet.opFunctor)))
      (Over.mk (relativeNerveProjection F)) := by
  let S := F ⋙ SSet.toTop ⋙ TopCat.toSSet
  have hS : ∀ c, (S.obj c).KanComplex := fun c ↦ singularSet_kanComplex _
  have hop : ∀ G : C ⥤ SSet.{u}, (∀ c, (G.obj c).KanComplex) →
      ∀ c, ((G ⋙ SSet.opFunctor).obj c).KanComplex := fun G hG c ↦ by
    let : (G.obj c).KanComplex := hG c
    exact inferInstanceAs (G.obj c).op.KanComplex
  let η : F ⟶ S := Functor.whiskerLeft F sSetTopAdj.unit
  have hη : ∀ c, simplicialGeometricWeakEquivalences (η.app c) := fun c ↦
    simplicialGeometricWeakEquivalences_unit (F.obj c)
  have h₁ := relativeNerve_covariantZigzag_of_weakEquivalence hF hS η hη
  have h₂ := relativeNerve_covariantZigzag_of_weakEquivalence (hop F hF) (hop S hS)
    (Functor.whiskerRight η SSet.opFunctor)
    fun c ↦ (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 (hη c)
  let e : S ⋙ SSet.opFunctor ⟶ S := Functor.whiskerLeft (F ⋙ SSet.toTop) singularOpIso.hom
  have h₃ := relativeNerve_covariantZigzag_of_weakEquivalence (hop S hS) hS e
    fun c ↦ simplicialGeometricWeakEquivalences.of_isIso _
  exact .trans _ _ _ h₂ (.trans _ _ _ h₃ (.symm _ _ h₁))

end RelativeNerve

end

end HigherToposTheory
