import HigherToposTheory.Chapter5.GroupIndCompletion

/-! The ordinary Ind equivalence carries a nonidentity swap of free generators. -/

open CategoryTheory Opposite HigherToposTheory

private abbrev rankTwo : FinitelyPresentedGroups :=
  ⟨GrpCat.of (FreeGroup Bool), inferInstance⟩

private def swapGenerators : rankTwo.obj ⟶ rankTwo.obj :=
  GrpCat.ofHom (FreeGroup.map Bool.not)

private theorem swapGenerators_ne_id : swapGenerators ≠ 𝟙 rankTwo.obj := by
  intro h
  have eq := ConcreteCategory.congr_hom h (FreeGroup.of false)
  change FreeGroup.map Bool.not (FreeGroup.of false) = FreeGroup.of false at eq
  rw [FreeGroup.map.of] at eq
  exact Bool.noConfusion (FreeGroup.of_injective eq)

noncomputable section

private abbrev groupIndPresheaf :=
  groupsEquivIndFinitelyPresented.functor ⋙ Ind.inclusion FinitelyPresentedGroups

private abbrev comparisonAtRankTwo :=
  (groupsEquivIndFinitelyPresented_inclusion.app rankTwo.obj).app (op rankTwo)

example :
    comparisonAtRankTwo.hom
      ((groupIndPresheaf.map swapGenerators).app (op rankTwo)
        (comparisonAtRankTwo.inv (𝟙 rankTwo.obj))) ≠ 𝟙 rankTwo.obj := by
  have h := NatTrans.congr_app
    (groupsEquivIndFinitelyPresented_inclusion.hom.naturality swapGenerators) (op rankTwo)
  have hm := ConcreteCategory.congr_hom h (comparisonAtRankTwo.inv (𝟙 rankTwo.obj))
  change comparisonAtRankTwo.hom
      ((groupIndPresheaf.map swapGenerators).app (op rankTwo)
        (comparisonAtRankTwo.inv (𝟙 rankTwo.obj))) =
    comparisonAtRankTwo.hom (comparisonAtRankTwo.inv (𝟙 rankTwo.obj)) ≫ swapGenerators at hm
  rw [hm, ← types_comp_apply, Iso.inv_hom_id, types_id_apply]
  intro eq
  exact swapGenerators_ne_id ((Category.id_comp swapGenerators).symm.trans eq)
