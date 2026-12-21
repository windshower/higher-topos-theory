module

public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
public import HigherToposTheory.Chapter3.SimplicialPresheafSimplexAction
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening

/-!
# Notation for marked straightening

This module checks the notation of
[HTT §3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=188)
(April 9, 2017, printed pp. 170–172) against the marked straightening built in
`MarkedCoherentStraightening` and `MarkedCoherentUnstraightening`.

* Notation 3.2.1.1. Translating a pair of `n`-simplices is the degree-`n` component of the
  enriched action. An edge `f` of the probe determines a morphism `F` of the target category
  through the coherent realization of `p ∘ f` and `φ`. The joined triangle of `f` sends its
  vertices to the two labels of `f` and the apex. Its first edge is the image of `F`, and
  its other two edges are the joined vertices of the endpoints of `f`. The joined edge `f̃`
  starts at the joined vertex `c̃` of the source of `f` and ends at the translate `F^* d̃` of
  the joined vertex of its target.
* Remark 3.2.1.3. The marking of every value is the least family of edge sets that contains
  the joined edges of the marked input edges and is closed under translation by the edges of
  the Homs of the base. Functoriality in the probe is `coherentMarkedStraighteningFunctor`.
* Notation 3.2.1.6. At the identity of the coherent realization of `S` we name the marked
  straightening functor, its right adjoint and their adjunction.

As in the rest of the Book, the target `B` of `φ` is the category written `Cᵒᵖ` in the
source, so a straightened value is a presheaf on `B`.
-/

open CategoryTheory Limits Opposite SSet
open CategoryTheory.EnrichedCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories.RightMappingComparison
open SimplicialThickening
open scoped Simplicial MonoidalCategory

public section

universe u

noncomputable section

namespace HigherToposTheory

variable {X S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

namespace SimplicialPresheaf

/-- HTT Notation 3.2.1.1. Under the Yoneda correspondence, translating an `n`-simplex `a`
of the value at `y` by an `n`-simplex `g` of the Hom from `x` to `y` is the degree-`n`
component of the enriched action. Translation is the parameter-family action of
`SimplicialPresheafSimplexAction`, so this is `yonedaEquiv_actionOnFamilies`. -/
theorem yonedaEquiv_translateSimplex (F : SimplicialPresheaf B) {n : ℕ} {x y : B}
    (g : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (a : (Δ[n] : SSet.{u}) ⟶ F.value y) :
    SSet.yonedaEquiv (F.translateSimplex g a) =
      (F.action x y).app (op ⦋n⦌) (SSet.yonedaEquiv g, SSet.yonedaEquiv a) := by
  rw [translateSimplex_eq]
  exact F.yonedaEquiv_actionOnFamilies g a

end SimplicialPresheaf

/-- The label of the target vertex of an input edge. -/
abbrev straighteningEdgeTargetLabel (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) : B :=
  straighteningLabel p φ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f))

private abbrev edgeDiagram (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) : cosimplicialThickening.obj ⦋1⦌ ⟶ B :=
  coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫ coherentRealization.map (f ≫ p) ≫ φ

private theorem intervalVertex_eq (i : Fin 2) :
    (coherentRealizationStdSimplexIso.inv.app ⦋1⦌).obj (intervalOrdinalVertex.{u} i) =
      standardVertex 1 i := by
  have hi := congrArg
    (fun g : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ cosimplicialThickening.{u}.obj ⦋1⦌ ↦
      g.obj (intervalOrdinalVertex i))
    (coherentRealizationStdSimplexIso.{u}.app ⦋1⦌).inv_hom_id
  have h := coherentRealizationObjectsIso_stdSimplex ⦋1⦌
    ((coherentRealizationStdSimplexIso.inv.app ⦋1⦌).obj (intervalOrdinalVertex.{u} i))
  change _ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌
    ((coherentRealizationStdSimplexIso.hom.app ⦋1⦌).obj
      ((coherentRealizationStdSimplexIso.inv.app ⦋1⦌).obj (intervalOrdinalVertex i))).as.down) at h
  change (coherentRealizationStdSimplexIso.hom.app ⦋1⦌).obj
    ((coherentRealizationStdSimplexIso.inv.app ⦋1⦌).obj (intervalOrdinalVertex i)) =
      intervalOrdinalVertex i at hi
  rw [hi] at h
  exact (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app _) _).symm.trans
    (congrArg (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{u})) h)

set_option backward.isDefEq.respectTransparency false in
private theorem edgeDiagram_obj (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) (a : ⦋0⦌ ⟶ ⦋1⦌)
    (ha : SimplexCategory.const ⦋0⦌ ⦋1⦌ i = a) :
    (edgeDiagram p φ f).obj (intervalOrdinalVertex i) =
      straighteningLabel p φ (SSet.yonedaEquiv (stdSimplex.map a ≫ f)) := by
  subst a
  change φ.obj ((coherentRealization.map (f ≫ p)).obj
    ((coherentRealizationStdSimplexIso.inv.app ⦋1⦌).obj (intervalOrdinalVertex i))) = _
  rw [intervalVertex_eq, standardVertex, vertex_map, straighteningLabel_eq,
    ← SSet.yonedaEquiv_map, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc]

/-- The realized interval of an input edge, followed by `φ`, sends its first vertex to the
source label. -/
theorem straighteningEdgeMorphism_source_label (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫ coherentRealization.map (f ≫ p) ≫ φ).obj
      ⟨⟨0⟩⟩ = straighteningEdgeLabel p φ f :=
  edgeDiagram_obj p φ f 0 _ SimplexCategory.δ_one_eq_const.symm

/-- The realized interval of an input edge, followed by `φ`, sends its last vertex to the
target label. -/
theorem straighteningEdgeMorphism_target_label (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫ coherentRealization.map (f ≫ p) ≫ φ).obj
      ⟨⟨1⟩⟩ = straighteningEdgeTargetLabel p φ f :=
  edgeDiagram_obj p φ f 1 _ SimplexCategory.δ_zero_eq_const.symm

/-- HTT Notation 3.2.1.1. The morphism `F` from the source label to the target label of an
input edge `f`: the image of the unique morphism `0 → 1` of `C[Δ¹]`, a vertex of its Hom,
under the coherent realization of `p ∘ f` followed by `φ`. -/
def straighteningEdgeMorphism (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶
      (straighteningEdgeLabel p φ f ⟶[SSet.{u}] straighteningEdgeTargetLabel p φ f) :=
  thickeningVertexOfPath intervalDirectPath ≫
    homMap (edgeDiagram p φ f) (straighteningEdgeMorphism_source_label p φ f)
      (straighteningEdgeMorphism_target_label p φ f)

/-- The edge morphism is computed by the realized interval, `p ∘ f` and `φ`. -/
theorem straighteningEdgeMorphism_eq (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    straighteningEdgeMorphism p φ f =
      thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩) ≫
      homMap (coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫ coherentRealization.map (f ≫ p) ≫ φ)
        (straighteningEdgeMorphism_source_label p φ f)
        (straighteningEdgeMorphism_target_label p φ f) := by
  unfold straighteningEdgeMorphism
  rfl

private theorem simplexVertexAt_zero (f : (Δ[1] : SSet.{u}) ⟶ X) :
    simplexVertexAt f 0 = stdSimplex.δ (1 : Fin 2) ≫ f := by
  rw [simplexVertexAt, ← SimplexCategory.δ_one_eq_const]
  rfl

private theorem simplexVertexAt_one (f : (Δ[1] : SSet.{u}) ⟶ X) :
    simplexVertexAt f 1 = stdSimplex.δ (0 : Fin 2) ≫ f := by
  rw [simplexVertexAt, ← SimplexCategory.δ_zero_eq_const]
  rfl

private theorem joinedOrdinal_old_of_eq (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) (s : (Δ[0] : SSet.{u}) ⟶ X)
    (e : simplexVertexAt f i = s) :
    (straighteningJoinedOrdinalSimplex p φ f).obj (joinedOldOrdinalVertex i) =
      (coherentRelativeConeBase p φ).obj (straighteningLabel p φ (SSet.yonedaEquiv s)) := by
  subst e
  exact joinedOrdinal_old p φ f i

private theorem joinedOrdinal_direct_step_of_eq (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) (s : (Δ[0] : SSet.{u}) ⟶ X)
    (e : simplexVertexAt f i = s)
    (h : (straighteningJoinedOrdinalSimplex p φ f).obj (joinedOldOrdinalVertex i) =
      (coherentRelativeConeBase p φ).obj (straighteningLabel p φ (SSet.yonedaEquiv s))) :
    thickeningVertexOfPath (thickeningEndpointPath _ _
      (show (joinedOldOrdinalVertex.{u} i).as ≤ (joinedLastOrdinalVertex.{u} 1).as from
        (Fin.castSucc_lt_last i).le) : joinedOldOrdinalVertex i ⟶ joinedLastOrdinalVertex 1) ≫
      homMap (straighteningJoinedOrdinalSimplex p φ f) h (joinedOrdinal_last p φ f) =
        straighteningJoinedVertex p φ s := by
  subst e
  exact joinedOrdinal_direct_step p φ f i

/-- The middle vertex of the joined triangle of an input edge is the target label in the
relative cone. -/
theorem straighteningJoinedEdge_obj_middle (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (straighteningJoinedSimplex p φ f).obj (coherentTriangleVertex 1) =
      (coherentRelativeConeBase p φ).obj (straighteningEdgeTargetLabel p φ f) :=
  joinedOrdinal_old_of_eq p φ f 1 _ (simplexVertexAt_one f)

/-- HTT Notation 3.2.1.1. The direct edge of the joined triangle of `f` is the joined
vertex `c̃` of the source of `f`. -/
theorem straighteningJoinedTriangle_direct (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide) :
        triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 2) ≫
      homMap (straighteningJoinedOrdinalSimplex p φ f) (straighteningJoinedEdge_obj_source p φ f)
        (straighteningJoinedEdge_obj_target p φ f) =
      straighteningJoinedVertex p φ (stdSimplex.δ (1 : Fin 2) ≫ f) :=
  joinedOrdinal_direct_step_of_eq p φ f 0 _ (simplexVertexAt_zero f) _

/-- HTT Notation 3.2.1.1. The second edge of the joined triangle of `f` is the joined
vertex `d̃` of the target of `f`. -/
theorem straighteningJoinedTriangle_second (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    thickeningVertexOfPath (thickeningEndpointPath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide) :
        triangleOrdinalVertex 1 ⟶ triangleOrdinalVertex 2) ≫
      homMap (straighteningJoinedOrdinalSimplex p φ f) (straighteningJoinedEdge_obj_middle p φ f)
        (straighteningJoinedEdge_obj_target p φ f) =
      straighteningJoinedVertex p φ (stdSimplex.δ (0 : Fin 2) ≫ f) :=
  joinedOrdinal_direct_step_of_eq p φ f 1 _ (simplexVertexAt_one f) _

set_option backward.isDefEq.respectTransparency false in
/-- HTT Notation 3.2.1.1. The first edge of the joined triangle of `f` is the image of the
edge morphism `F` under the inclusion of the base in the relative cone. -/
theorem straighteningJoinedTriangle_first (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide) :
        triangleOrdinalVertex 0 ⟶ triangleOrdinalVertex 1) ≫
      homMap (straighteningJoinedOrdinalSimplex p φ f) (straighteningJoinedEdge_obj_source p φ f)
        (straighteningJoinedEdge_obj_middle p φ f) =
      straighteningEdgeMorphism p φ f ≫ (coherentRelativeConeBase p φ).map _ _ := by
  let j : ⦋1⦌ ⟶ ⦋2⦌ := AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌
  let K := coherentRelativeConeBase p φ
  have e : cosimplicialThickening.map j ≫ straighteningJoinedOrdinalSimplex p φ f =
      edgeDiagram p φ f ≫ K := by
    unfold straighteningJoinedOrdinalSimplex
    rw [← Category.assoc, coherentRealizationStdSimplexIso.inv.naturality, Category.assoc]
    change _ ≫ coherentRealization.map (stdSimplex.map j) ≫ _ = _
    rw [straighteningJoinedSimplex_oldFace]
    rfl
  have hx : (cosimplicialThickening.map j).obj (intervalOrdinalVertex.{u} 0) =
      triangleOrdinalVertex 0 := rfl
  have hy : (cosimplicialThickening.map j).obj (intervalOrdinalVertex.{u} 1) =
      triangleOrdinalVertex 1 := rfl
  have h₀ := straighteningEdgeMorphism_source_label p φ f
  have h₁ := straighteningEdgeMorphism_target_label p φ f
  have c₁ := homMap_comp e hx hy (straighteningJoinedEdge_obj_source p φ f)
    (straighteningJoinedEdge_obj_middle p φ f) (congrArg K.obj h₀) (congrArg K.obj h₁)
  have c₂ := homMap_comp (rfl : edgeDiagram p φ f ≫ K = _) h₀ h₁ rfl rfl
    (congrArg K.obj h₀) (congrArg K.obj h₁)
  have hp := endpointPath_homMap j hx hy (by decide) (by decide)
  refine (congrArg (· ≫ homMap (straighteningJoinedOrdinalSimplex p φ f)
    (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_middle p φ f))
      hp.symm).trans ?_
  rw [Category.assoc, c₁, ← c₂, ← Category.assoc]
  unfold straighteningEdgeMorphism
  simp only [homMap, eqToHom_refl, Category.comp_id]
  rfl

/-- HTT Notation 3.2.1.1. The joined edge `f̃` starts at the joined vertex `c̃` of the source
of `f`. -/
theorem straighteningJoinedEdge_source_eq_joinedVertex (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ straighteningJoinedEdge p φ f =
      straighteningJoinedVertex p φ (stdSimplex.δ (1 : Fin 2) ≫ f) :=
  (straighteningJoinedEdge_source p φ f).trans (straighteningJoinedTriangle_direct p φ f)

set_option backward.isDefEq.respectTransparency false in
/-- HTT Notation 3.2.1.1. The joined edge `f̃` ends at `F^* d̃`, the translate along the edge
morphism `F` of the joined vertex `d̃` of the target of `f`. -/
theorem straighteningJoinedEdge_target_eq_translate (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ straighteningJoinedEdge p φ f =
      (coherentStraighteningPresheaf p φ).translateSimplex (straighteningEdgeMorphism p φ f)
        (straighteningJoinedVertex p φ (stdSimplex.δ (0 : Fin 2) ≫ f)) := by
  rw [straighteningJoinedEdge_target, ← thickeningVertexOfPath_comp, Category.assoc,
    transported_homMap_comp (straighteningJoinedOrdinalSimplex p φ f)
      (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_middle p φ f)
      (straighteningJoinedEdge_obj_target p φ f),
    lift_map_assoc, straighteningJoinedTriangle_first, straighteningJoinedTriangle_second,
    SimplicialPresheaf.translateSimplex_eq, enrichedHomPresheaf_action, ← Category.assoc]
  exact congrArg (· ≫ eComp SSet.{u} _ _ _) (lift_whiskerRight _ _ _).symm

/-! ### Remark 3.2.1.3 -/

/-- HTT Remark 3.2.1.3. The underlying diagram of marked straightening is the unmarked
straightening presheaf. -/
theorem coherentMarkedStraightening_diagram (M : MarkedSSet.{u}) (p : M.obj ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) :
    (coherentMarkedStraightening M p φ).diagram = ⟨coherentStraighteningPresheaf p φ⟩ :=
  rfl

/-- HTT Remark 3.2.1.3. Each value of marked straightening carries the translated-edge
marking. -/
theorem coherentMarkedStraightening_marked (M : MarkedSSet.{u}) (p : M.obj ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (x : B) :
    (coherentMarkedStraightening M p φ).marked x = straighteningTranslatedEdges M p φ x :=
  rfl

/-- HTT Remark 3.2.1.3. The translated-edge marking is the least family of edge sets in the
straightening values that contains the joined edge of every marked input edge and is closed
under translation by every edge of the Homs of the base. -/
theorem straighteningTranslatedEdges_isLeast (M : MarkedSSet.{u}) (p : M.obj ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) :
    IsLeast (Set.ofPred fun T : ∀ x : B,
        Set ((Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x) ↦
        (∀ ⦃f : (Δ[1] : SSet.{u}) ⟶ M.obj⦄, f ∈ M.marked →
          straighteningJoinedEdge p φ f ∈ T (straighteningEdgeLabel p φ f)) ∧
        ∀ ⦃x y : B⦄ (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
          ⦃a : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value y⦄, a ∈ T y →
            (coherentStraighteningPresheaf p φ).translateSimplex g a ∈ T x)
      (straighteningTranslatedEdges M p φ) :=
  ⟨⟨fun _ hf ↦ straighteningJoinedEdge_mem M p φ hf,
      fun _ _ g _ ha ↦ straighteningTranslatedEdges_action M p φ g ha⟩,
    fun T hT ↦ straighteningTranslatedEdges_le M p φ T hT.1 hT.2⟩

/-! ### Notation 3.2.1.6 -/

/-- HTT Notation 3.2.1.6. The marked straightening functor `St⁺_S`, taken at the identity of
the coherent realization of `S`. -/
abbrev markedStraightening (S : SSet.{u}) :
    MarkedSSetOver S ⥤ MarkedSimplicialPresheafDiagram (coherentRealization.obj S) :=
  coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S))

/-- HTT Notation 3.2.1.6. The marked unstraightening functor `Un⁺_S`, taken at the identity of
the coherent realization of `S`. -/
abbrev markedUnstraightening (S : SSet.{u}) :
    MarkedSimplicialPresheafDiagram (coherentRealization.obj S) ⥤ MarkedSSetOver S :=
  coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))

/-- HTT Notation 3.2.1.6 with Corollary 3.2.1.5. `St⁺_S` is left adjoint to `Un⁺_S`. -/
abbrev markedStraighteningAdjunction (S : SSet.{u}) :
    markedStraightening S ⊣ markedUnstraightening S :=
  coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj S))

end HigherToposTheory
