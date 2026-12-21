module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanSquare
public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanSquare
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

abbrev ArrowInterval := ULift.{u} (Fin 2)
abbrev ArrowCubeIndex := SquarePoset.{u} × ArrowInterval.{u}
private abbrev Lift := SSet.uliftFunctor.{u + 1, u}
private abbrev I := (Δ[1] : SSet.{u + 1})

@[expose] def cubeProdHom {x y : SquarePoset.{u}} {l r : ArrowInterval.{u}}
    (f : x ⟶ y) (g : l ⟶ r) : ((x, l) : ArrowCubeIndex.{u}) ⟶ (y, r) := (f,g)

abbrev cubeIntervalArrow : (ULift.up (0 : Fin 2) : ArrowInterval.{u}) ⟶ ULift.up 1 :=
  homOfLE (by decide)

@[expose] def kanCubeArrow (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (x : SquarePoset.{u}) :
    Arrow SSet.{u} :=
  Arrow.mk (F.map (cubeProdHom (𝟙 x) cubeIntervalArrow))

@[expose] def kanCubeArrowMap (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) {x y : SquarePoset.{u}}
    (b : x ⟶ y) : kanCubeArrow F x ⟶ kanCubeArrow F y :=
  Arrow.homMk (F.map (cubeProdHom b (𝟙 (ULift.up 0)))) (F.map (cubeProdHom b (𝟙 (ULift.up 1)))) (by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))

/-- The strict diagram of arrows obtained from the last direction of a cube. -/
@[expose] def kanCubeArrowDiagram (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) :
    SquarePoset.{u} ⥤ Arrow SSet.{u} where
  obj := kanCubeArrow F
  map := kanCubeArrowMap F
  map_id x :=
    Arrow.hom_ext _ _ (F.map_id (x, ULift.up 0)) (F.map_id (x, ULift.up 1))
  map_comp {x y z} b d := by
    refine Arrow.hom_ext _ _ ?_ ?_
    · change F.map (cubeProdHom (b ≫ d) (𝟙 (ULift.up 0))) =
        F.map (cubeProdHom b (𝟙 (ULift.up 0))) ≫ F.map (cubeProdHom d (𝟙 (ULift.up 0)))
      rw [← F.map_comp]
      exact congrArg F.map (Prod.ext rfl (Category.id_comp _).symm)
    · change F.map (cubeProdHom (b ≫ d) (𝟙 (ULift.up 1))) =
        F.map (cubeProdHom b (𝟙 (ULift.up 1))) ≫ F.map (cubeProdHom d (𝟙 (ULift.up 1)))
      rw [← F.map_comp]
      exact congrArg F.map (Prod.ext rfl (Category.id_comp _).symm)

private def intervalPosetDown : ArrowInterval.{u+1} ⥤ ArrowInterval.{u} :=
  (show Monotone (fun x : ArrowInterval.{u+1} ↦ (ULift.up x.down : ArrowInterval.{u}))
    from fun _ _ h ↦ h).functor

private def intervalLift : nerve ArrowInterval.{u+1} ⟶ Lift.obj (nerve ArrowInterval.{u}) where
  app _ := ↾fun σ ↦ ULift.up (σ ⋙ intervalPosetDown)
  naturality _ _ _ := rfl

private def liftedNerveProd (C D : Type u) [SmallCategory C] [SmallCategory D] :
    Lift.obj (nerve C) ⊗ Lift.obj (nerve D) ⟶ Lift.obj (nerve (C × D)) where
  app _ := ↾fun x ↦ ULift.up (x.1.down.prod' x.2.down)
  naturality _ _ _ := rfl

/-- Identify the original three simplicial coordinates with the nerve of
the small ordinary cube. -/
def kanCubeIndexChart :
    (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1]) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve ArrowCubeIndex.{u}) :=
  (kanSquareIndexChart ⊗ₘ ((stdSimplex.isoNerve 1).hom ≫ intervalLift)) ≫ liftedNerveProd _ _

private def intervalPosetUp : ArrowInterval.{u} ⥤ ArrowInterval.{u+1} :=
  (show Monotone (fun x : ArrowInterval.{u} ↦ (ULift.up x.down : ArrowInterval.{u+1}))
    from fun _ _ h ↦ h).functor

private def intervalLower : Lift.obj (nerve ArrowInterval.{u}) ⟶ nerve ArrowInterval.{u+1} where
  app _ := ↾fun σ ↦ σ.down ⋙ intervalPosetUp
  naturality _ _ _ := rfl

private instance : IsIso intervalLift.{u} where
  out := ⟨intervalLower, by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _), by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact ULift.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _))⟩

private def liftedNerveProjections (C D : Type u) [SmallCategory C] [SmallCategory D] :
    Lift.obj (nerve (C × D)) ⟶ Lift.obj (nerve C) ⊗ Lift.obj (nerve D) where
  app _ := ↾fun x ↦ (ULift.up (x.down ⋙ CategoryTheory.Prod.fst C D),
    ULift.up (x.down ⋙ CategoryTheory.Prod.snd C D))
  naturality _ _ _ := rfl

private instance (C D : Type u) [SmallCategory C] [SmallCategory D] :
    IsIso (liftedNerveProd C D) where
  out := ⟨liftedNerveProjections C D, by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x⟩, ⟨y⟩⟩
    rfl, by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x⟩
    apply ULift.ext
    apply CategoryTheory.Functor.ext (fun _ ↦ rfl)⟩

theorem isIso_kanCubeIndexChart : IsIso kanCubeIndexChart.{u} := by
  let : IsIso squareNerveLift.{u} :=
    ⟨⟨squareNerveLower, squareNerveLift_lower, squareNerveLower_lift⟩⟩
  change IsIso (((squareIsoNerve.hom ≫ squareNerveLift) ⊗ₘ
      ((stdSimplex.isoNerve 1).hom ≫ intervalLift)) ≫ liftedNerveProd _ _)
  infer_instance

/-- The coherent square in the actual arrow infinity-category of the strict
cube of Kan complexes. -/
def kanCubeNerve (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex) :
    SpaceArrowSquare.{u} :=
  horizontalArrowDiagram (kanCubeIndexChart ≫ strictKanDiagramNerve F hF)

@[expose] def axisInclusion (vertical : Bool) (i : Fin 2) :
    (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  if vertical then OriginalArrowSquare.vertical i else OriginalArrowSquare.horizontal i

/-- The corresponding edge in the ordinary square poset. -/
@[expose] def squareAxis (vertical : Bool) (i : Fin 2) : ArrowInterval.{u} ⥤ SquarePoset.{u} :=
  (show Monotone (fun k : ArrowInterval.{u} ↦
    (⟨if vertical then (i,k.down) else (k.down,i)⟩ : SquarePoset.{u}))
    from fun _ _ h ↦ by
      cases vertical
      · exact ⟨h, le_rfl⟩
      · exact ⟨le_rfl, h⟩).functor

/-- The given cube restricted to a fixed vertex of its arrow coordinate. -/
@[expose] def kanCubeEndpoint (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (i : Fin 2) :
    SquarePoset.{u} ⥤ SSet.{u} :=
  ((𝟭 SquarePoset.{u}).prod' ((Functor.const _).obj (ULift.up i))) ⋙ F

theorem kanCubeEndpoint_zero (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) :
    kanCubeEndpoint F 0 = kanCubeArrowDiagram F ⋙ Arrow.leftFunc := rfl

theorem kanCubeEndpoint_one (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) :
    kanCubeEndpoint F 1 = kanCubeArrowDiagram F ⋙ Arrow.rightFunc := rfl

@[expose] def squareAsIntervalProduct : SquarePoset.{u} ⥤ ArrowInterval.{u} × ArrowInterval.{u} where
  obj s := (ULift.up s.down.1, ULift.up s.down.2)
  map f := (homOfLE (leOfHom f).1, homOfLE (leOfHom f).2)
  map_id _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

private def liftedSquareAsIntervalProduct :
    Lift.obj (nerve SquarePoset.{u}) ⟶ Lift.obj (nerve (ArrowInterval.{u} × ArrowInterval.{u})) :=
  Lift.map (nerveMap squareAsIntervalProduct)

set_option backward.isDefEq.respectTransparency false in
private theorem kanCubeIndexChart_endpoint (i : Fin 2) :
    CartesianMonoidalCategory.lift (𝟙 (I.{u} ⊗ I.{u}))
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ kanCubeIndexChart =
    kanSquareIndexChart ≫ Lift.map
      (nerveMap ((𝟭 SquarePoset.{u}).prod' ((Functor.const _).obj (ULift.up i)))) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun _ ↦ ?_) (fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem kanCubeNerve_endpoint (F : ArrowCubeIndex.{u} ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).KanComplex) (i : Fin 2) :
    kanCubeNerve F hF ≫ arrowEndpoint spaces.{u} i =
      kanSquareDiagramNerve (kanCubeEndpoint F i) (fun _ ↦ hF _) := by
  have eval (k : Fin 2) :
      evalAtVertex (stdSimplex.obj₀Equiv.symm k : I.{u} _⦋0⦌) spaces.{u} =
      arrowEndpoint spaces.{u} k := rfl
  rw [← eval, comp_evalAtVertex]
  change CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
    uncurry (horizontalArrowDiagram (kanCubeIndexChart ≫ strictKanDiagramNerve F hF)) = _
  let point : (I.{u} ⊗ I.{u}) ⟶ I.{u} := SSet.const (stdSimplex.obj₀Equiv.symm i)
  have h : CartesianMonoidalCategory.lift point (𝟙 _) =
      CartesianMonoidalCategory.lift (𝟙 _) point ≫ (β_ (I.{u} ⊗ I.{u}) I.{u}).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.braiding_hom_fst, CartesianMonoidalCategory.lift_snd]
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.braiding_hom_snd, CartesianMonoidalCategory.lift_fst]
  rw [h, Category.assoc, uncurry_horizontalArrowDiagram, ← Category.assoc,
    kanCubeIndexChart_endpoint, Category.assoc, strictKanDiagramNerve_restrict]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem kanCubeIndexChart_face (vertical : Bool) (i : Fin 2) :
    (axisInclusion vertical i ▷ I.{u}) ≫ kanCubeIndexChart =
      kanSquareIndexChart ≫ liftedSquareAsIntervalProduct ≫
        Lift.map (nerveMap ((squareAxis vertical i).prod (𝟭 ArrowInterval.{u}))) := by
  cases vertical <;>
    (apply NatTrans.ext
     funext d
     apply ConcreteCategory.hom_ext
     intro x
     apply ULift.ext
     refine CategoryTheory.Functor.ext (fun _ ↦ ?_) (fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
     rfl)

/-- Restriction to one ordinary face of the strict cube. -/
@[expose] def kanCubeFace (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (vertical : Bool) (i : Fin 2) :
    SquarePoset.{u} ⥤ SSet.{u} :=
  squareAsIntervalProduct ⋙ (squareAxis vertical i).prod (𝟭 ArrowInterval.{u}) ⋙ F

set_option backward.isDefEq.respectTransparency false in
theorem kanCubeNerve_face (F : ArrowCubeIndex.{u} ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).KanComplex) (vertical : Bool) (i : Fin 2) :
    axisInclusion vertical i ≫ kanCubeNerve F hF =
      horizontalArrowDiagram (kanSquareDiagramNerve (kanCubeFace F vertical i) (fun _ ↦ hF _)) := by
  change axisInclusion vertical i ≫ horizontalArrowDiagram (kanCubeIndexChart ≫
    strictKanDiagramNerve F hF) = _
  rw [← horizontalArrowDiagram_comp, ← Category.assoc, kanCubeIndexChart_face]
  simp only [Category.assoc]
  rw [strictKanDiagramNerve_restrict]
  change horizontalArrowDiagram (kanSquareIndexChart ≫ Lift.map (nerveMap squareAsIntervalProduct) ≫
    strictKanDiagramNerve _ _) = _
  rw [strictKanDiagramNerve_restrict]
  rfl

end
end HigherToposTheory
