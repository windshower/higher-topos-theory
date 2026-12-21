module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanCube
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanCube
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

abbrev squareInitial : SquarePoset.{u} := ⟨(0, 0)⟩
abbrev squareHorizontal : SquarePoset.{u} := ⟨(1, 0)⟩
abbrev squareVertical : SquarePoset.{u} := ⟨(0, 1)⟩

abbrev squareNorth : squareInitial.{u} ⟶ squareHorizontal :=
  homOfLE (ULift.up_le.2 (by decide))
abbrev squareWest : squareInitial.{u} ⟶ squareVertical :=
  homOfLE (ULift.up_le.2 (by decide))
abbrev squareEast : squareHorizontal.{u} ⟶ squareTop :=
  homOfLE (ULift.up_le.2 (by decide))
abbrev squareSouth : squareVertical.{u} ⟶ squareTop :=
  homOfLE (ULift.up_le.2 (by decide))

theorem squarePath (H : SquarePoset.{u} ⥤ SSet.{u}) :
    H.map squareNorth ≫ H.map squareEast = H.map squareWest ≫ H.map squareSouth := by
  rw [← H.map_comp, ← H.map_comp]
  exact congrArg H.map (Subsingleton.elim _ _)

private theorem square_no_morphism {x y : SquarePoset.{u}} (f : x ⟶ y)
    (h : ¬ x.down ≤ y.down) : False :=
  h (ULift.up_le.1 (leOfHom f))

set_option backward.isDefEq.respectTransparency false in
private theorem reconstruct_strictSquareDiagram (H : SquarePoset.{u} ⥤ SSet.{u}) :
    strictSquareDiagram (H.map squareNorth) (H.map squareWest)
      (H.map squareEast) (H.map squareSouth) (squarePath H) = H := by
  let G := strictSquareDiagram (H.map squareNorth) (H.map squareWest)
    (H.map squareEast) (H.map squareSouth) (squarePath H)
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · rcases x with ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b <;> rfl
  · rcases x with ⟨⟨a, b⟩⟩
    rcases y with ⟨⟨c, d⟩⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    all_goals first
      | exact (square_no_morphism f (by decide)).elim
      | change G.map f = (𝟙 _) ≫ H.map f ≫ (𝟙 _)
        rw [Category.id_comp, Category.comp_id]
    · rw [show f = 𝟙 _ from Subsingleton.elim _ _, G.map_id, H.map_id]
      rfl
    · exact (strictSquareDiagram_map₂ _ _ _ _ _ f).trans (congrArg H.map (Subsingleton.elim _ _))
    · exact (strictSquareDiagram_map₁ _ _ _ _ _ f).trans (congrArg H.map (Subsingleton.elim _ _))
    · rw [show f = squareNorth ≫ squareEast from Subsingleton.elim _ _, G.map_comp, H.map_comp]
      exact congrArg₂ (· ≫ ·) (strictSquareDiagram_map₁ _ _ _ _ _ _)
        (strictSquareDiagram_map₃ _ _ _ _ _ _)
    · rw [show f = 𝟙 _ from Subsingleton.elim _ _, G.map_id, H.map_id]
      rfl
    · exact (strictSquareDiagram_map₄ _ _ _ _ _ f).trans (congrArg H.map (Subsingleton.elim _ _))
    · rw [show f = 𝟙 _ from Subsingleton.elim _ _, G.map_id, H.map_id]
      rfl
    · exact (strictSquareDiagram_map₃ _ _ _ _ _ f).trans (congrArg H.map (Subsingleton.elim _ _))
    · rw [show f = 𝟙 _ from Subsingleton.elim _ _, G.map_id, H.map_id]
      rfl

theorem kanSquareDiagramNerve_eq_strictSquareNerve
    (G : SquarePoset.{u} ⥤ SSet.{u}) (hG : ∀ x, (G.obj x).KanComplex) :
    let := hG squareInitial; letI := hG squareHorizontal
    let := hG squareVertical; letI := hG squareTop
    kanSquareDiagramNerve G hG =
      strictKanSquareNerve (G.map squareNorth) (G.map squareWest)
        (G.map squareEast) (G.map squareSouth) (squarePath G) := by
  let : (G.obj squareInitial).KanComplex := hG squareInitial
  let : (G.obj squareHorizontal).KanComplex := hG squareHorizontal
  let : (G.obj squareVertical).KanComplex := hG squareVertical
  let : (G.obj squareTop).KanComplex := hG squareTop
  change kanSquareDiagramNerve G hG = strictKanSquareNerve (G.map squareNorth) (G.map squareWest)
    (G.map squareEast) (G.map squareSouth) (squarePath G)
  have h := reconstruct_strictSquareDiagram G
  exact (congrArg (kanSquareIndexChart ≫ ·) (strictKanDiagramNerve_congr _ _ h.symm)).trans
    (kanSquareDiagramNerve_strictSquare (G.map squareNorth) (G.map squareWest)
      (G.map squareEast) (G.map squareSouth) (squarePath G))

set_option backward.isDefEq.respectTransparency false in
/-- Every edge of the coherent cube chart is the strict Kan square of
the corresponding model arrow morphism. -/
theorem kanCubeNerve_face_strictSquare
    (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex)
    (vertical : Bool) (i : Fin 2) :
    let H := kanCubeArrowDiagram F
    let a := H.map ((squareAxis vertical i).map (homOfLE (by decide :
      (ULift.up 0 : ArrowInterval.{u}) ≤ ULift.up 1)))
    letI : (H.obj ((squareAxis vertical i).obj (ULift.up 0))).left.KanComplex := hF (_, ULift.up 0)
    letI : (H.obj ((squareAxis vertical i).obj (ULift.up 0))).right.KanComplex := hF (_, ULift.up 1)
    letI : (H.obj ((squareAxis vertical i).obj (ULift.up 1))).left.KanComplex := hF (_, ULift.up 0)
    letI : (H.obj ((squareAxis vertical i).obj (ULift.up 1))).right.KanComplex := hF (_, ULift.up 1)
    axisInclusion vertical i ≫ kanCubeNerve F hF =
      horizontalArrowDiagram (strictKanSquareNerve a.left
        (H.obj ((squareAxis vertical i).obj (ULift.up 0))).hom
        (H.obj ((squareAxis vertical i).obj (ULift.up 1))).hom a.right (Arrow.w a)) := by
  exact (kanCubeNerve_face F hF vertical i).trans
    (congrArg horizontalArrowDiagram
      (kanSquareDiagramNerve_eq_strictSquareNerve (kanCubeFace F vertical i) (fun _ ↦ hF _)))

/-- The ordinary nerve edge of an actual Kan structure map, read in the
original coherent nerve of the simplicial category of Kan complexes. -/
def kanArrowStructureEdge {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  SSet.yonedaEquiv.symm (ordinaryChainSimplex (ComposableArrows.mk₁
    (ObjectProperty.homMk f : KanCat.of A ⟶ KanCat.of B)))

private theorem leftCylinderEndpoint_one_edge :
    SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1})) =
      squareTensorEdge 1 0 1 1 (by decide) (by decide) := by
  change (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1})).app (op ⦋1⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) = _
  apply Prod.ext
  · apply stdSimplex.objEquiv.injective
    ext k
    fin_cases k <;> rfl
  · apply stdSimplex.objEquiv.injective
    ext k
    fin_cases k <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem strictKanSquareNerve_rightStructureEdge
    {P Q R M : SSet.{u}} [P.KanComplex] [Q.KanComplex] [R.KanComplex] [M.KanComplex]
    (f : P ⟶ Q) (g : P ⟶ R) (i : Q ⟶ M) (j : R ⟶ M) (w : f ≫ i = g ≫ j) :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) ≫ strictKanSquareNerve f g i j w =
      kanArrowStructureEdge i := by
  apply (SSet.yonedaEquiv (X := spaces.{u}) (n := ⦋1⦌)).injective
  rw [SSet.yonedaEquiv_comp, leftCylinderEndpoint_one_edge,
    strictKanSquareNerve_edge₃ f g i j w squareEast, kanArrowStructureEdge, Equiv.apply_symm_apply]
  change ordinaryChainSimplex _ = ordinaryChainSimplex _
  apply congrArg ordinaryChainSimplex
  change ComposableArrows.mk₁ squareEast ⋙
      strictKanDiagram (strictSquareDiagram f g i j w) (strictSquareDiagram_kanComplex f g i j w) =
        ComposableArrows.mk₁ (ObjectProperty.homMk i : KanCat.of Q ⟶ KanCat.of M)
  refine ComposableArrows.ext₁ (by rfl) (by rfl) ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (strictKanDiagram (strictSquareDiagram f g i j w)
    (strictSquareDiagram_kanComplex f g i j w)).map squareEast = ObjectProperty.homMk i
  apply ObjectProperty.hom_ext
  exact strictSquareDiagram_map₃ f g i j w squareEast

set_option backward.isDefEq.respectTransparency false in
private theorem apex_eq_target_of_rightEdge {s : SpaceArrowSquare.{u}}
    (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
    (h : OriginalArrowSquare.vertical 1 ≫ s = horizontalArrowDiagram σ) :
    arrowVertexEquiv spaces.{u} (SSet.yonedaEquiv
      ((SSet.const (squareTensorVertex 1 1) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ s)) =
      leftCylinderEndpoint 1 Δ[1] ≫ σ := by
  have hapex : (SSet.const (squareTensorVertex 1 1) : (Δ[0] : SSet.{u + 1}) ⟶ _) =
      stdSimplex.δ (0 : Fin 2) ≫ OriginalArrowSquare.vertical 1 := by
    apply SSet.yonedaEquiv.injective
    have hv : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) = stdSimplex.obj₀Equiv.symm 1 := by decide
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, hv]
    rfl
  rw [hapex, Category.assoc, h]
  exact horizontalArrowDiagram_finish σ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The literal apex probe of a strict cube names its model arrow, including
the structure map and both of its endpoints. -/
theorem kanCubeNerve_apex (F : ArrowCubeIndex.{u} ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).KanComplex) :
    let M := (kanCubeArrowDiagram F).obj squareTop
    letI : M.left.KanComplex := hF (squareTop, ULift.up 0)
    letI : M.right.KanComplex := hF (squareTop, ULift.up 1)
    arrowVertexEquiv spaces.{u}
      (SSet.yonedaEquiv ((SSet.const (squareTensorVertex 1 1) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
        kanCubeNerve F hF)) = kanArrowStructureEdge M.hom := by
  let H := kanCubeArrowDiagram F
  let A := H.obj squareHorizontal
  let M := H.obj squareTop
  let a : A ⟶ M := H.map squareEast
  let : A.left.KanComplex := hF (squareHorizontal, ULift.up 0)
  let : A.right.KanComplex := hF (squareHorizontal, ULift.up 1)
  let : M.left.KanComplex := hF (squareTop, ULift.up 0)
  let : M.right.KanComplex := hF (squareTop, ULift.up 1)
  let σ := strictKanSquareNerve a.left A.hom M.hom a.right (Arrow.w a)
  have hface : OriginalArrowSquare.vertical 1 ≫ kanCubeNerve F hF = horizontalArrowDiagram σ :=
    kanCubeNerve_face_strictSquare F hF true 1
  exact (apex_eq_target_of_rightEdge σ hface).trans
    (strictKanSquareNerve_rightStructureEdge a.left A.hom M.hom a.right (Arrow.w a))

end
end HigherToposTheory
