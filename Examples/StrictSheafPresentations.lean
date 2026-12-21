module

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter7.StrictSheafPresentations
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# A coherent diagram which is not strict

Let `J` be a contractible Kan complex with two distinct vertices `a` and `b`. The maps
`a : * ⟶ J`, `𝟙 : J ⟶ J` and `b : * ⟶ J` form a triangle in `spaces`, since `a` and `b` are
homotopic. It is a diagram on a chain of three elements. It is not the diagram of a presheaf of
simplicial sets on the chain, since `b` is not the composite of `a` with the identity. By the
theorem, it is equivalent to such a diagram.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.Examples.StrictSheafPresentations

private instance : (SSet.coherentIso.{0}).KanComplex := coherentIso_kanComplex

private abbrev J : KanCat.{0} := KanCat.of SSet.coherentIso.{0}

private abbrev pt : KanCat.{0} := KanCat.of ((SimplicialObject.const Type).obj PUnit)

private def vertexMap (v : SSet.coherentIso.{0} _⦋0⦌) : pt ⟶ J :=
  ObjectProperty.homMk (SSet.const v)

private theorem vertexMap_ne : vertexMap SSet.coherentIso.x₀ ≠ vertexMap SSet.coherentIso.x₁ := by
  intro h
  exact coherentIso_x₀_ne_x₁
    (congrArg (fun f : pt ⟶ J ↦ f.hom.app (op ⦋0⦌) (show (pt.obj _⦋0⦌ : Type) from PUnit.unit)) h)

/-- The contractible space `J` is terminal in the homotopy category of spaces. -/
private theorem homMk_eq {x : spaces.{0} _⦋0⦌}
    (f g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (spaces.ofKan J)) : f = g := by
  have h : IsTruncatedObject (-2) (spaces.ofKan J) :=
    (isTruncatedObject_spaces_iff _ _).2 (by
      simpa [IsHomotopyTruncated] using coherentIso_isWeaklyContractible)
  obtain ⟨t⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 h).isTerminal_homotopyCategory
  exact t.hom_ext f g

/-- The triangle with edges `a`, `𝟙` and `b`. -/
private theorem nonempty_triangle : Nonempty (Edge.CompStruct
    (spacesEdgeOfHom (vertexMap SSet.coherentIso.x₀)) (spacesEdgeOfHom (𝟙 J))
    (spacesEdgeOfHom (vertexMap SSet.coherentIso.x₁))) :=
  LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (homMk_eq _ _)

/-- An edge of the nerve of `KanCat` is determined by its image in `spaces`. -/
private theorem ordinary_edge_injective {c d : ComposableArrows KanCat.{0} 1}
    (h : (ordinaryToSimplicialNerve KanCat.{0}).app (op ⦋1⦌) c =
      (ordinaryToSimplicialNerve KanCat.{0}).app (op ⦋1⦌) d) : c = d := by
  have key (c : ComposableArrows KanCat.{0} 1) : ComposableArrows.mk₁ (simplicialNerveEdgeHom
      ((ordinaryToSimplicialNerve KanCat.{0}).app (op ⦋1⦌) c)) = c := by
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective c
    exact congrArg ComposableArrows.mk₁ (simplicialNerveEdgeHom_ordinaryToSimplicialNerve f)
  rw [← key c, ← key d, h]

/-- If a triangle in `spaces` comes from a composable pair of maps, then it commutes strictly. -/
private theorem comp_eq_of_ordinary {X Y Z : KanCat.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (T : Edge.CompStruct (spacesEdgeOfHom f) (spacesEdgeOfHom g) (spacesEdgeOfHom h))
    {c : ComposableArrows KanCat.{0} 2}
    (hc : T.simplex = (ordinaryToSimplicialNerve KanCat.{0}).app (op ⦋2⦌) c) : f ≫ g = h := by
  have face (i : Fin 3) : (ordinaryToSimplicialNerve KanCat.{0}).app (op ⦋1⦌)
      ((nerve KanCat.{0}).δ i c) = spaces.{0}.δ i T.simplex := by
    rw [hc]
    exact (ordinaryToSimplicialNerve KanCat.{0}).naturality_apply (SimplexCategory.δ i).op c
  exact (nerve.nonempty_compStruct_iff f g h).1 ⟨Edge.CompStruct.mk (X := nerve KanCat.{0}) c
    (ordinary_edge_injective ((face 2).trans T.d₂))
    (ordinary_edge_injective ((face 0).trans T.d₀))
    (ordinary_edge_injective ((face 1).trans T.d₁))⟩

/-- A chain of three elements, ordered such that restriction goes from `0` to `2`. -/
private abbrev Chain : Type := (Fin 3)ᵒᵈ

private abbrev LiftedChain : Type 1 := ULift.{1} Chain

private abbrev chainIso : LiftedChain ≃o Chain := ULift.orderIso

private def toFin : LiftedChainᵒᵖ ⥤ ULift.{1} (Fin 3) where
  obj x := ⟨OrderDual.ofDual x.unop.down⟩
  map f := homOfLE (leOfHom f.unop)

private def ofFin : ULift.{1} (Fin 3) ⥤ LiftedChainᵒᵖ where
  obj x := op ⟨OrderDual.toDual x.down⟩
  map f := (homOfLE (leOfHom f)).op

/-- The coherent diagram on the chain given by the triangle. -/
private def triangleDiagram : nerve LiftedChainᵒᵖ ⟶ spaces.{0} :=
  nerveMap toFin ≫ (stdSimplex.isoNerve 2).inv ≫
    SSet.yonedaEquiv.symm nonempty_triangle.some.simplex

/-- The long chain in the index of the diagram. -/
private def longChain : ComposableArrows LiftedChainᵒᵖ 2 :=
  (show ComposableArrows (ULift.{1} (Fin 3)) 2 from
    (stdSimplex.isoNerve 2).hom.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 _))) ⋙ ofFin

private theorem triangleDiagram_longChain :
    triangleDiagram.app (op ⦋2⦌) longChain = nonempty_triangle.some.simplex := by
  have h : (stdSimplex.isoNerve 2).inv.app (op ⦋2⦌) ((nerveMap toFin).app (op ⦋2⦌) longChain) =
      stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) :=
    ConcreteCategory.congr_hom ((stdSimplex.isoNerve.{1} 2).hom_inv_id_app (op ⦋2⦌))
      (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  change (SSet.yonedaEquiv.symm nonempty_triangle.some.simplex).app (op ⦋2⦌)
    ((stdSimplex.isoNerve 2).inv.app (op ⦋2⦌) ((nerveMap toFin).app (op ⦋2⦌) longChain)) = _
  rw [h]
  exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans
    (ConcreteCategory.congr_hom (spaces.{0}.map_id (op ⦋2⦌)) _)

/-- The diagram is not given by a presheaf of Kan complexes on the chain. -/
private theorem triangleDiagram_not_strict (G : Chainᵒᵖ ⥤ SSet.{0})
    (hG : ∀ V, (G.obj V).KanComplex) : triangleDiagram ≠ strictPresheafDiagram chainIso G hG := by
  intro h
  refine vertexMap_ne (comp_eq_of_ordinary (g := 𝟙 J) nonempty_triangle.some
    (c := (longChain ⋙ chainIso.monotone.functor.op) ⋙ strictKanDiagram G hG) ?_)
  rw [← triangleDiagram_longChain, h]
  rfl

-- The diagram is equivalent to the diagram of a presheaf of Kan complexes, but not equal to it.
example : ∃ (G : Chainᵒᵖ ⥤ SSet.{0}) (hG : ∀ V, (G.obj V).KanComplex),
    AreHomotopic triangleDiagram (strictPresheafDiagram chainIso G hG) ∧
      triangleDiagram ≠ strictPresheafDiagram chainIso G hG := by
  obtain ⟨G, hG, h⟩ := exists_strictPresheafDiagram_areHomotopic chainIso triangleDiagram
  exact ⟨G, hG, h, triangleDiagram_not_strict G hG⟩

end HigherToposTheory.Examples.StrictSheafPresentations

end
