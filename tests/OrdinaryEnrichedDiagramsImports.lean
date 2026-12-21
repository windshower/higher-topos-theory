module

import HigherToposTheory

open CategoryTheory Limits MonoidalCategory
open HigherToposTheory
open scoped MonoidalClosed

noncomputable section

private abbrev V := Type

private abbrev swap : WalkingParallelPair ⥤ WalkingParallelPair :=
  parallelPair WalkingParallelPairHom.right WalkingParallelPairHom.left

private abbrev negate : Bool ⟶ Bool := ↾Bool.not

private abbrev pairDiagram : WalkingParallelPair ⥤ Type :=
  parallelPair (𝟙 Bool) negate

private abbrev recovered :=
  UnitCopower.ordinaryDiagram V
    ((UnitCopower.restrictDiagrams V swap).obj (UnitCopower.enrichDiagram V pairDiagram))

private theorem recovered_eq : recovered = swap ⋙ pairDiagram := by
  exact (UnitCopower.ordinaryDiagram_restrictDiagrams V swap
    (UnitCopower.enrichDiagram V pairDiagram)).trans
      (congrArg (swap ⋙ ·) (UnitCopower.ordinaryDiagram_enrichDiagram V pairDiagram))

-- The two parallel arrows index different summands. The actual reindexing
-- sends the first summand to the second, and recovers Boolean negation there.
example :
    UnitCopower.indexHom V (C := WalkingParallelPair) WalkingParallelPairHom.left ≫
      (UnitCopower.enrichIndexFunctor V swap).map
        (UnitCopower.indexObj V WalkingParallelPair.zero)
        (UnitCopower.indexObj V WalkingParallelPair.one) =
      UnitCopower.indexHom V (C := WalkingParallelPair) WalkingParallelPairHom.right :=
  UnitCopower.indexHom_enrichIndexFunctor_map V swap WalkingParallelPairHom.left

example : (recovered.map WalkingParallelPairHom.left) true = false := by
  have h := Functor.congr_hom recovered_eq WalkingParallelPairHom.left
  change recovered.map WalkingParallelPairHom.left = 𝟙 _ ≫ negate ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact ConcreteCategory.congr_hom h true

example : (recovered.map WalkingParallelPairHom.right) true = true := by
  have h := Functor.congr_hom recovered_eq WalkingParallelPairHom.right
  change recovered.map WalkingParallelPairHom.right = 𝟙 _ ≫ 𝟙 Bool ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact ConcreteCategory.congr_hom h true

open HomotopicalAlgebra in
example {A : Type*} [Category A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    {F G : EnrichedFunctorCategory V (UnitCopower.Index V WalkingParallelPair) A} (α : F ⟶ G) :
    (HigherToposTheory.injectiveFibrations WalkingParallelPair A (UnitCopower.ordinaryNatTrans V α) ↔
      EnrichedFunctorCategory.injectiveFibrations α) ∧
    (HigherToposTheory.projectiveCofibrations WalkingParallelPair A (UnitCopower.ordinaryNatTrans V α) ↔
      EnrichedFunctorCategory.projectiveCofibrations α) :=
  ⟨UnitCopower.injectiveFibrations_ordinaryNatTrans_iff V α,
    UnitCopower.projectiveCofibrations_ordinaryNatTrans_iff V α⟩
