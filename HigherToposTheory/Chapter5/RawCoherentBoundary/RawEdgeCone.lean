module

import all HigherToposTheory.Chapter5.CoherentBoundaryHomotopy
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import all HigherToposTheory.Chapter2.JoyalBergnerComparison
import all HigherToposTheory.Chapter2.PointBaseStraightening

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingRealization
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial CategoryTheory.Prod

namespace RawEdgeCone

noncomputable section

universe u

local notation "R" => coherentRealization
local notation "v" => (coherentRealizationObjectsIso : coherentRealization ⋙ objects ≅ vertices)
local notation "W" => LeanFormalizations.Quasicategories.SimplicialWalkingArrow.walkingSimplicialArrow
local notation "Q" => HigherToposTheory.rightMappingRealization

private abbrev source (X : SSet.{u}) : (W).obj ((Q).obj X) := .source
private abbrev target (X : SSet.{u}) : (W).obj ((Q).obj X) := .target

private def coneMarked (X : SSet.{u}) :=
  (pointBaseMarkedFunctorEquiv X (source X) (target X)).symm (𝟙 ((Q).obj X))

private theorem coneMarked_map (X : SSet.{u}) :
    pointBaseStraighteningComparison X ≫ homMap (coneMarked X).val
      (coneMarked X).property.1 (coneMarked X).property.2 = 𝟙 _ :=
  (pointBaseMarkedFunctorEquiv X (source X) (target X)).apply_symm_apply _

private def coneInverseMarked (X : SSet.{u}) :=
  (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv ((Q).obj X)
    (vertex R v (pointBaseSource X)) (vertex R v (pointBaseTarget X))).symm
      (pointBaseStraighteningComparison X)

private theorem coneInverseMarked_map (X : SSet.{u}) :
    homMap (coneInverseMarked X).val (coneInverseMarked X).property.1 (coneInverseMarked X).property.2 =
      pointBaseStraighteningComparison X :=
  (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv ((Q).obj X)
    (vertex R v (pointBaseSource X)) (vertex R v (pointBaseTarget X))).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
private def coneWalkingIso (X : SSet.{u}) : (R).obj (rightMappingCone X) ≅ (W).obj ((Q).obj X) where
  hom := (coneMarked X).val
  inv := (coneInverseMarked X).val
  hom_inv_id := by
    let j := coneMarked X
    let i := coneInverseMarked X
    let a := vertex R v (pointBaseSource X)
    let b := vertex R v (pointBaseTarget X)
    let F0 : (R).obj (rightMappingCone X) ⟶ (R).obj (rightMappingCone X) := j.val ≫ i.val
    let F : MarkedEnrichedFunctor (A := (R).obj (rightMappingCone X)) a b a b :=
      ⟨F0, (congrArg i.val.obj j.property.1).trans i.property.1,
        (congrArg i.val.obj j.property.2).trans i.property.2⟩
    let I0 : (R).obj (rightMappingCone X) ⟶ (R).obj (rightMappingCone X) := 𝟙 _
    let I : MarkedEnrichedFunctor (A := (R).obj (rightMappingCone X)) a b a b := ⟨I0, rfl, rfl⟩
    suffices F = I from congrArg Subtype.val this
    apply (pointBaseMarkedFunctorEquiv X a b).injective
    rw [pointBaseMarkedFunctorEquiv_apply, pointBaseMarkedFunctorEquiv_apply]
    have hh : homMap F.val F.property.1 F.property.2 =
        homMap j.val j.property.1 j.property.2 ≫ homMap i.val i.property.1 i.property.2 :=
      (homMap_comp (F := j.val) (G := i.val) (H := F.val) rfl
        j.property.1 j.property.2 i.property.1 i.property.2 F.property.1 F.property.2).symm
    have hi : homMap I.val I.property.1 I.property.2 = 𝟙 _ := Category.comp_id _
    rw [hh, hi, show homMap i.val i.property.1 i.property.2 = _ from coneInverseMarked_map X,
      ← Category.assoc, show pointBaseStraighteningComparison X ≫ homMap j.val j.property.1 j.property.2 = _
        from coneMarked_map X, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    let j := coneMarked X
    let i := coneInverseMarked X
    let a := source X
    let b := target X
    let F0 : (W).obj ((Q).obj X) ⟶ (W).obj ((Q).obj X) := i.val ≫ j.val
    let F : MarkedEnrichedFunctor (A := (W).obj ((Q).obj X)) a b a b :=
      ⟨F0, (congrArg j.val.obj i.property.1).trans j.property.1,
        (congrArg j.val.obj i.property.2).trans j.property.2⟩
    let I0 : (W).obj ((Q).obj X) ⟶ (W).obj ((Q).obj X) := 𝟙 _
    let I : MarkedEnrichedFunctor (A := (W).obj ((Q).obj X)) a b a b := ⟨I0, rfl, rfl⟩
    suffices F = I from congrArg Subtype.val this
    let k := LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv ((Q).obj X) a b
    apply k.injective
    dsimp only [k]
    rw [LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv_apply,
      LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv_apply]
    have hh : homMap F.val F.property.1 F.property.2 =
        homMap i.val i.property.1 i.property.2 ≫ homMap j.val j.property.1 j.property.2 :=
      (homMap_comp (F := i.val) (G := j.val) (H := F.val) rfl
        i.property.1 i.property.2 j.property.1 j.property.2 F.property.1 F.property.2).symm
    have hi : homMap I.val I.property.1 I.property.2 = 𝟙 _ := Category.comp_id _
    rw [hh, hi, show homMap i.val i.property.1 i.property.2 = _ from coneInverseMarked_map X]
    exact coneMarked_map X

private theorem coneMap_source {X Y : SSet.{u}} (f : X ⟶ Y) :
    ((R).map (rightMappingConeMap f)).obj (vertex R v (pointBaseSource X)) =
      vertex R v (pointBaseSource Y) :=
  (vertex_map R v _ _).trans (congrArg (vertex R v) (pointBaseConeMap_source f))

private theorem coneMap_target {X Y : SSet.{u}} (f : X ⟶ Y) :
    ((R).map (rightMappingConeMap f)).obj (vertex R v (pointBaseTarget X)) =
      vertex R v (pointBaseTarget Y) :=
  (vertex_map R v _ _).trans (congrArg (vertex R v) (pointBaseConeMap_target f))

set_option backward.isDefEq.respectTransparency false in
private theorem coneWalkingIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (R).map (rightMappingConeMap f) ≫ (coneWalkingIso Y).hom =
      (coneWalkingIso X).hom ≫ (W).map ((Q).map f) := by
  let F₀ := (R).map (rightMappingConeMap f) ≫ (coneMarked Y).val
  let F : MarkedEnrichedFunctor (vertex R v (pointBaseSource X)) (vertex R v (pointBaseTarget X))
      (source Y) (target Y) :=
    ⟨F₀, (congrArg (coneMarked Y).val.obj (coneMap_source f)).trans (coneMarked Y).property.1,
      (congrArg (coneMarked Y).val.obj (coneMap_target f)).trans (coneMarked Y).property.2⟩
  let m := (W).map ((Q).map f)
  let G₀ := (coneMarked X).val ≫ m
  let G : MarkedEnrichedFunctor (vertex R v (pointBaseSource X)) (vertex R v (pointBaseTarget X))
      (source Y) (target Y) :=
    ⟨G₀, congrArg m.obj (coneMarked X).property.1, congrArg m.obj (coneMarked X).property.2⟩
  suffices F = G from congrArg Subtype.val this
  apply (pointBaseMarkedFunctorEquiv X (source Y) (target Y)).injective
  rw [pointBaseMarkedFunctorEquiv_apply, pointBaseMarkedFunctorEquiv_apply]
  have hF : homMap F.val F.property.1 F.property.2 =
      pointBaseStraighteningMap f ≫ homMap (coneMarked Y).val (coneMarked Y).property.1 (coneMarked Y).property.2 :=
    (homMap_comp (F := (R).map (rightMappingConeMap f)) (G := (coneMarked Y).val) (H := F.val) rfl
      (coneMap_source f) (coneMap_target f) (coneMarked Y).property.1 (coneMarked Y).property.2
      F.property.1 F.property.2).symm
  have hG : homMap G.val G.property.1 G.property.2 =
      homMap (coneMarked X).val (coneMarked X).property.1 (coneMarked X).property.2 ≫ (Q).map f := by
    refine (homMap_comp (F := (coneMarked X).val) (G := m) (H := G.val) rfl
      (coneMarked X).property.1 (coneMarked X).property.2 rfl rfl G.property.1 G.property.2).symm.trans ?_
    congr 1
  rw [hF, hG, ← Category.assoc, ← pointBaseStraighteningComparison_naturality,
    Category.assoc, coneMarked_map, Category.comp_id, ← Category.assoc, coneMarked_map, Category.id_comp]

private theorem categorical_rightMappingConeMap {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : simplicialGeometricWeakEquivalences f) : categoricalEquivalences (rightMappingConeMap f) := by
  let : ModelCategory SSet.{u} := joyalModelCategory.{u}
  rw [← joyalModelCategory_classes.{u}.2.1, ← JoyalBergner.realization_weakEquivalence_iff]
  have h := JoyalBergner.walkingArrow_weakEquivalence ((Q).map f)
    ((geometricWeakEquivalence_rightMappingRealization_map_iff f).2 hf)
  have hx : JoyalBergner.bergnerWeakEquivalences (coneWalkingIso X).hom :=
    JoyalBergner.isomorphisms_le_bergnerWeakEquivalences _ (MorphismProperty.of_isIso _ _)
  have hy : JoyalBergner.bergnerWeakEquivalences (coneWalkingIso Y).hom :=
    JoyalBergner.isomorphisms_le_bergnerWeakEquivalences _ (MorphismProperty.of_isIso _ _)
  have h' := JoyalBergner.bergnerWeakEquivalences.comp_mem _ _ hx h
  rw [← coneWalkingIso_naturality] at h'
  exact JoyalBergner.bergnerWeakEquivalences.of_postcomp _ _ hy h'

private def coneFunctor : SSet.{u} ⥤ SSet.{u} where
  obj := rightMappingCone
  map := rightMappingConeMap
  map_id T := by
    apply pushout.hom_ext
    · rw [rightMappingCone_inl_map, Category.comp_id]
      rw [← CategoryTheory.prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    · rw [rightMappingConeMap, pushout.inr_desc, Category.comp_id]
  map_comp f g := by
    apply pushout.hom_ext
    · rw [rightMappingCone_inl_map, rightMappingCone_inl_map_assoc, rightMappingCone_inl_map,
        ← Category.assoc, ← Functor.map_comp]
      rfl
    · simp only [rightMappingConeMap, pushout.inr_desc, pushout.inr_desc_assoc]

private abbrev P0 := (Δ[0] : SSet.{u})
private abbrev I := (Δ[1] : SSet.{u})

private abbrev coneJoin := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
private abbrev coneInl := LeanFormalizations.Quasicategories.simplicialJoinInl (P0 : SSet.{u}) P0
private abbrev coneInr := LeanFormalizations.Quasicategories.simplicialJoinInr (P0 : SSet.{u}) P0
private abbrev toPoint := stdSimplex.isTerminalObj₀.from (P0 : SSet.{u})
private abbrev conePushoutInl := pushout.inl coneInl.{u} toPoint

private def conePointIso : rightMappingCone (P0 : SSet.{u}) ≅ I := by
  let : IsIso toPoint.{u} := (stdSimplex.isTerminalObj₀.hom_ext toPoint (𝟙 _)).symm ▸ inferInstanceAs (IsIso (𝟙 _))
  exact (asIso conePushoutInl.{u}).symm ≪≫ coneJoin

@[reassoc]
private theorem conePointIso_source : (stdSimplex.δ 1 : P0 ⟶ I) ≫ conePointIso.{u}.inv =
    rightMappingConeSource P0 := by
  change (stdSimplex.δ 1 : P0 ⟶ I) ≫ coneJoin.inv ≫ conePushoutInl = _
  have h : (stdSimplex.δ 1 : P0 ⟶ I) ≫ coneJoin.inv = coneInl := by
    apply (cancel_mono coneJoin.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  rw [← Category.assoc, h, pushout.condition]
  exact (congrArg (· ≫ pushout.inr coneInl.{u} toPoint.{u})
    (stdSimplex.isTerminalObj₀.hom_ext toPoint (𝟙 _))).trans (Category.id_comp _)

@[reassoc]
private theorem conePointIso_target : (stdSimplex.δ 0 : P0 ⟶ I) ≫ conePointIso.{u}.inv =
    rightMappingConeTarget P0 := by
  change (stdSimplex.δ 0 : P0 ⟶ I) ≫ coneJoin.inv ≫ conePushoutInl = _
  have h : (stdSimplex.δ 0 : P0 ⟶ I) ≫ coneJoin.inv = coneInr := by
    apply (cancel_mono coneJoin.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  rw [← Category.assoc, h]

private abbrev maxProjection : (Q : SSet.{u} ⥤ SSet.{u}) ⟶ 𝟭 _ :=
  rightMappingRealizationProjection v coherentRealizationStdSimplexIso HigherToposTheory.coherentRightMapping_preserves

private def coneLabelMarked {X : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    (a b : D) (g : X ⟶ (a ⟶[SSet.{u}] b)) :=
  (pointBaseMarkedFunctorEquiv X a b).symm (maxProjection.app X ≫ g)

private def coneLabel {X : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    (a b : D) (g : X ⟶ (a ⟶[SSet.{u}] b)) : rightMappingCone X ⟶ simplicialNerveFunctor.obj D :=
  coherentRealizationAdjunction.homEquiv _ _ (coneLabelMarked a b g).val

set_option backward.isDefEq.respectTransparency false in
private theorem coneLabel_naturality {X Y : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    (a b : D) (f : X ⟶ Y) (g : Y ⟶ (a ⟶[SSet.{u}] b)) :
    rightMappingConeMap f ≫ coneLabel a b g = coneLabel a b (f ≫ g) := by
  unfold coneLabel
  rw [← coherentRealizationAdjunction.homEquiv_naturality_left]
  apply congrArg (coherentRealizationAdjunction.homEquiv _ _)
  let j := coneLabelMarked a b g
  let F₀ := (R).map (rightMappingConeMap f) ≫ j.val
  let F : MarkedEnrichedFunctor (vertex R v (pointBaseSource X)) (vertex R v (pointBaseTarget X)) a b :=
    ⟨F₀, (congrArg j.val.obj (coneMap_source f)).trans j.property.1,
      (congrArg j.val.obj (coneMap_target f)).trans j.property.2⟩
  suffices F = coneLabelMarked a b (f ≫ g) from congrArg Subtype.val this
  apply (pointBaseMarkedFunctorEquiv X a b).injective
  have hF : homMap F.val F.property.1 F.property.2 =
      pointBaseStraighteningMap f ≫ homMap j.val j.property.1 j.property.2 :=
    (homMap_comp (F := (R).map (rightMappingConeMap f)) (G := j.val) (H := F.val) rfl
      (coneMap_source f) (coneMap_target f) j.property.1 j.property.2 F.property.1 F.property.2).symm
  have hj : pointBaseStraighteningComparison Y ≫ homMap j.val j.property.1 j.property.2 =
      maxProjection.app Y ≫ g := (pointBaseMarkedFunctorEquiv Y a b).apply_symm_apply _
  change pointBaseMarkedFunctorEquiv X a b F =
    pointBaseMarkedFunctorEquiv X a b ((pointBaseMarkedFunctorEquiv X a b).symm _)
  rw [Equiv.apply_symm_apply, pointBaseMarkedFunctorEquiv_apply, hF, ← Category.assoc,
    ← pointBaseStraighteningComparison_naturality, Category.assoc, hj, ← Category.assoc,
    maxProjection.naturality f]
  rfl

private theorem coneLabel_marks {X : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    (a b : D) (g : X ⟶ (a ⟶[SSet.{u}] b)) :
    rightMappingConeSource X ≫ coneLabel a b g = SSet.const ((coherentNerveVertexEquiv D).symm a) ∧
    rightMappingConeTarget X ≫ coneLabel a b g = SSet.const ((coherentNerveVertexEquiv D).symm b) := by
  let E := coherentNerveVertexEquiv D
  let M := coneLabelMarked a b g
  let F : MarkedEnrichedFunctor (vertex R v (pointBaseSource X)) (vertex R v (pointBaseTarget X))
      (E (E.symm a)) (E (E.symm b)) :=
    ⟨M.val, M.property.1.trans (E.apply_symm_apply a).symm, M.property.2.trans (E.apply_symm_apply b).symm⟩
  exact ((markedConeAdjunction X (E.symm a) (E.symm b)).symm F).prop

open HigherToposTheory.CoherentBoundaryHomotopy in
set_option backward.isDefEq.respectTransparency false in
private theorem primitive_leftJoyalHomotopy_of_pointCylinder {D : SmallSimplicialCategory.{u}}
    (a b : D) {f g : (P0 : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b)}
    {P : Precylinder (P0 : SSet.{u})} (H : P.LeftHomotopy f g)
    (hπ : simplicialGeometricWeakEquivalences P.π) :
    let F := conePointIso.inv ≫ coneLabel a b f
    let G := conePointIso.inv ≫ coneLabel a b g
    RelativeLeftHomotopy categoricalEquivalences (boundary 1).ι ((boundary 1).ι ≫ F) F G := by
  let C := coneFunctor.{u}
  let e := conePointIso.{u}
  let j₀ := e.inv ≫ C.map P.i₀
  let j₁ := e.inv ≫ C.map P.i₁
  let π := C.map P.π ≫ e.hom
  have hp₀ : j₀ ≫ π = 𝟙 _ := by
    change (e.inv ≫ C.map P.i₀) ≫ C.map P.π ≫ e.hom = 𝟙 _
    rw [Category.assoc, ← Category.assoc (C.map P.i₀), ← C.map_comp, P.i₀_π, C.map_id,
      Category.id_comp, e.inv_hom_id]
  have hp₁ : j₁ ≫ π = 𝟙 _ := by
    change (e.inv ≫ C.map P.i₁) ≫ C.map P.π ≫ e.hom = 𝟙 _
    rw [Category.assoc, ← Category.assoc (C.map P.i₁), ← C.map_comp, P.i₁_π, C.map_id,
      Category.id_comp, e.inv_hom_id]
  have hp : categoricalEquivalences π :=
    categoricalEquivalences.comp_mem _ _ (categorical_rightMappingConeMap P.π hπ)
      (categoricalEquivalences.of_isIso _)
  let T := coneLabel a b H.h
  have h₀ : j₀ ≫ T = e.inv ≫ coneLabel a b f := by
    change (e.inv ≫ rightMappingConeMap P.i₀) ≫ coneLabel a b H.h = _
    rw [Category.assoc, coneLabel_naturality, H.h₀]
  have h₁ : j₁ ≫ T = e.inv ≫ coneLabel a b g := by
    change (e.inv ≫ rightMappingConeMap P.i₁) ≫ coneLabel a b H.h = _
    rw [Category.assoc, coneLabel_naturality, H.h₁]
  have hB : (boundary 1).ι ≫ j₁ = (boundary 1).ι ≫ j₀ := by
    apply boundary.hom_ext
    intro i
    change boundary.ι i ≫ (boundary 1).ι ≫ e.inv ≫ rightMappingConeMap P.i₁ =
      boundary.ι i ≫ (boundary 1).ι ≫ e.inv ≫ rightMappingConeMap P.i₀
    rw [boundary.ι_ι_assoc]
    fin_cases i
    · change stdSimplex.δ 0 ≫ e.inv ≫ rightMappingConeMap P.i₁ =
        stdSimplex.δ 0 ≫ e.inv ≫ rightMappingConeMap P.i₀
      rw [conePointIso_target_assoc, conePointIso_target_assoc]
      exact (rightMappingConeTarget_map P.i₁).trans (rightMappingConeTarget_map P.i₀).symm
    · change stdSimplex.δ 1 ≫ e.inv ≫ rightMappingConeMap P.i₁ =
        stdSimplex.δ 1 ≫ e.inv ≫ rightMappingConeMap P.i₀
      rw [conePointIso_source_assoc, conePointIso_source_assoc]
      exact (rightMappingConeSource_map P.i₁).trans (rightMappingConeSource_map P.i₀).symm
  exact ⟨⟨_, j₀, j₁, π, hp₀, hp₁⟩, (boundary 1).ι ≫ j₀, ⟨T, h₀, h₁⟩, hp, rfl, hB,
    (Category.assoc _ _ _).trans (congrArg ((boundary 1).ι ≫ ·) h₀)⟩

open HigherToposTheory.CoherentBoundaryAttachment HigherToposTheory.CoherentBoundaryHomotopy
  HigherToposTheory.CoherentNerveBoundaryFillers HigherToposTheory.RealizedCoherentBoundary

private def cubeZeroTerminal : IsTerminal (simplicialCube.{u} 0) :=
  IsTerminal.ofUniqueHom (fun _ ↦ SSet.const (nerveEquiv.symm ∅)) (fun A f ↦ by
    apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro z
    exact ComposableArrows.ext (fun _ ↦ Set.ext (fun y ↦ Fin.elim0 y.down))
      (fun _ _ ↦ Subsingleton.elim _ _))

private abbrev pointCubeIso := stdSimplex.isTerminalObj₀.uniqueUpToIso cubeZeroTerminal.{u}

private theorem unitVertex_eq_vertex {X : SSet.{u}} (x : X _⦋0⦌) :
    EndpointChain.unitVertex x = vertex R v x := by
  have h := congrArg (fun z : X _⦋0⦌ ↦ ((v).inv.app X) z) (EndpointChain.unitVertex_eq x)
  exact (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app X)
    (EndpointChain.unitVertex x)).symm.trans h

set_option backward.isDefEq.respectTransparency false in
private theorem conePointIso_obj_source :
    ((R).map conePointIso.{u}.hom).obj (vertex R v (pointBaseSource P0)) =
      (inclusion 0).obj (boundaryFirst 0) := by
  rw [vertex_map, pointBaseSource, ← SSet.yonedaEquiv_comp]
  have h : rightMappingConeSource (P0 : SSet.{u}) ≫ conePointIso.hom = stdSimplex.δ 1 := by
    rw [← conePointIso_source, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  change vertex R v (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) =
    (inclusion 0).obj (boundaryVertex 0 (0 : Fin 2))
  rw [boundaryVertex_eq_unitVertex, unitVertex_eq_vertex, vertex_map]
  congr 1
  rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem conePointIso_obj_target :
    ((R).map conePointIso.{u}.hom).obj (vertex R v (pointBaseTarget P0)) =
      (inclusion 0).obj (boundaryLast 0) := by
  rw [vertex_map, pointBaseTarget, ← SSet.yonedaEquiv_comp]
  have h : rightMappingConeTarget (P0 : SSet.{u}) ≫ conePointIso.hom = stdSimplex.δ 0 := by
    rw [← conePointIso_target, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  change vertex R v (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))) =
    (inclusion 0).obj (boundaryVertex 0 (1 : Fin 2))
  rw [boundaryVertex_eq_unitVertex, unitVertex_eq_vertex, vertex_map]
  congr 1
  rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nerveFiller_eq_coneLabel {D : SmallSimplicialCategory.{u}}
    (f₀ : (∂Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (f : NerveFillers f₀) :
    coneLabel ((boundaryAdjunct f₀).obj (boundaryFirst 0)) ((boundaryAdjunct f₀).obj (boundaryLast 0))
      (pointCubeIso.hom ≫ (endpointFiller f₀ f).val) = conePointIso.hom ≫ f.val := by
  let a := (boundaryAdjunct f₀).obj (boundaryFirst 0)
  let b := (boundaryAdjunct f₀).obj (boundaryLast 0)
  let j := (R).map conePointIso.hom
  let G := realizationFiller f.val
  let w := adjunct_restrict f₀ f
  have w₀ : G.obj ((inclusion 0).obj (boundaryFirst 0)) = a :=
    congrArg (fun H : _ ⟶ D ↦ H.obj (boundaryFirst 0)) w
  have w₁ : G.obj ((inclusion 0).obj (boundaryLast 0)) = b :=
    congrArg (fun H : _ ⟶ D ↦ H.obj (boundaryLast 0)) w
  let F₀ := j ≫ G
  let F : MarkedEnrichedFunctor (vertex R v (pointBaseSource P0)) (vertex R v (pointBaseTarget P0)) a b :=
    ⟨F₀, (congrArg G.obj conePointIso_obj_source).trans w₀, (congrArg G.obj conePointIso_obj_target).trans w₁⟩
  have hF : homMap F.val F.property.1 F.property.2 =
      homMap j conePointIso_obj_source conePointIso_obj_target ≫ homMap G w₀ w₁ :=
    (homMap_comp (F := j) (G := G) (H := F.val) rfl
      conePointIso_obj_source conePointIso_obj_target w₀ w₁ F.property.1 F.property.2).symm
  have hQ : pointBaseStraighteningComparison (P0 : SSet.{u}) ≫
      homMap j conePointIso_obj_source conePointIso_obj_target ≫ (simplexHomIso 0).hom =
      maxProjection.app (P0 : SSet.{u}) ≫ pointCubeIso.hom := cubeZeroTerminal.hom_ext _ _
  have hQ' := congrArg (· ≫ (simplexHomIso 0).inv ≫ homMap G w₀ w₁) hQ
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at hQ'
  have hf : (endpointFiller f₀ f).val = (simplexHomIso 0).inv ≫ homMap G w₀ w₁ :=
    realizationFiller_eq f₀ f w
  have eF : conePointIso.hom ≫ f.val = coherentRealizationAdjunction.homEquiv _ _ F.val := by
    change conePointIso.hom ≫ f.val = coherentRealizationAdjunction.homEquiv _ _ ((R).map conePointIso.hom ≫ G)
    rw [coherentRealizationAdjunction.homEquiv_naturality_left]
    exact congrArg (conePointIso.hom ≫ ·) (Equiv.apply_symm_apply _ _).symm
  change coherentRealizationAdjunction.homEquiv _ _ (coneLabelMarked a b _).val = _
  rw [eF]
  apply congrArg (coherentRealizationAdjunction.homEquiv _ _)
  suffices coneLabelMarked a b (pointCubeIso.hom ≫ (endpointFiller f₀ f).val) = F from congrArg Subtype.val this
  apply (pointBaseMarkedFunctorEquiv (P0 : SSet.{u}) a b).injective
  rw [coneLabelMarked, Equiv.apply_symm_apply, pointBaseMarkedFunctorEquiv_apply, hF, hf]
  simpa only [Category.assoc] using hQ'.symm

set_option backward.isDefEq.respectTransparency false in
private theorem raw_nerve_edge_relativeLeftHomotopy_iff_endpoint {D : SmallSimplicialCategory.{u}}
    (f₀ : (∂Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (f g : NerveFillers f₀) :
    RelativeLeftHomotopy categoricalEquivalences (boundary 1).ι f₀ f.val g.val ↔
    RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary 0).ι
        (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val := by
  refine ⟨endpoint_relativeLeftHomotopy_of_nerve f₀ f g, ?_⟩
  rintro ⟨P, _, H, hπ, _, _, _⟩
  let e := pointCubeIso.{u}
  let P' : Precylinder (P0 : SSet.{u}) := ⟨P.I, e.hom ≫ P.i₀, e.hom ≫ P.i₁, P.π ≫ e.inv,
    by rw [Category.assoc, ← Category.assoc P.i₀, P.i₀_π, Category.id_comp, e.hom_inv_id],
    by rw [Category.assoc, ← Category.assoc P.i₁, P.i₁_π, Category.id_comp, e.hom_inv_id]⟩
  have h' : P'.LeftHomotopy (e.hom ≫ (endpointFiller f₀ f).val) (e.hom ≫ (endpointFiller f₀ g).val) :=
    ⟨H.h, by rw [Category.assoc, H.h₀], by rw [Category.assoc, H.h₁]⟩
  have hπ' : simplicialGeometricWeakEquivalences P'.π :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hπ (simplicialGeometricWeakEquivalences.of_isIso _)
  have hh := primitive_leftJoyalHomotopy_of_pointCylinder
    ((boundaryAdjunct f₀).obj (boundaryFirst 0)) ((boundaryAdjunct f₀).obj (boundaryLast 0)) h' hπ'
  dsimp only at hh
  rw [nerveFiller_eq_coneLabel f₀ f, nerveFiller_eq_coneLabel f₀ g, Iso.inv_hom_id_assoc] at hh
  simpa only [f.prop, Iso.inv_hom_id_assoc] using hh

end
end RawEdgeCone
