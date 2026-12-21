import HigherToposTheory

open CategoryTheory Opposite HigherToposTheory

example : List Lean.Name :=
  [``groupsEquivIndFinitelyPresented, ``groupsEquivIndFinitelyPresented_inclusion,
    ``finitelyPresentedGroupsInclusion_comp_groupsEquivInd]

private abbrev rankTwo : FinitelyPresentedGroups :=
  ⟨GrpCat.of (FreeGroup Bool), inferInstance⟩

private def swap : rankTwo ⟶ rankTwo :=
  ObjectProperty.homMk (GrpCat.ofHom (FreeGroup.map Bool.not))

example :
    groupsEquivIndFinitelyPresented.functor.map (finitelyPresentedGroupsInclusion.map swap) ≫
      finitelyPresentedGroupsInclusion_comp_groupsEquivInd.hom.app rankTwo =
    finitelyPresentedGroupsInclusion_comp_groupsEquivInd.hom.app rankTwo ≫ Ind.yoneda.map swap :=
  finitelyPresentedGroupsInclusion_comp_groupsEquivInd.hom.naturality swap
