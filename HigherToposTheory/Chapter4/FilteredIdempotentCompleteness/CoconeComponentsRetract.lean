module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.CoconeRetract
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteComponentsReindex
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.CoconeRetract
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
public import HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers

public section

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}

set_option backward.isDefEq.respectTransparency false in
private theorem ambientOppositeHomVertexMap_lift {x y : ambientOppositeQuasicategories.{u}}
    (a : (x ⟶[SSet.{u+1}] y) _⦋0⦌) :
    U.map (ambientOppositeHomVertexMap a) =
      (λ_ (ambientMarkedValue y).obj).inv ≫
        (SSet.unitHomEquiv _).symm a ▷ (ambientMarkedValue y).obj ≫ eval x y := by
  unfold ambientOppositeHomVertexMap
  rw [fullyFaithfulSSetULift.map_preimage, eval_eq]
  rw [braiding_naturality_left_assoc, ← uncurry_natural_left]
  simp only [J, MarkedSSet.sharpHomInclusion, ← Category.assoc]
  rw [leftUnitor_inv_braiding]

private theorem eComp_extension {x y z : ambientOppositeQuasicategories.{u}}
    (a : (x ⟶[SSet.{u+1}] y) _⦋0⦌) (b : (y ⟶[SSet.{u+1}] z) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) :
    ((SSet.unitHomEquiv _).symm (enrichedCompositionVertex a b)).app n PUnit.unit =
      (eComp SSet.{u+1} x y z).app n
        (((SSet.unitHomEquiv _).symm a).app n PUnit.unit,
          ((SSet.unitHomEquiv _).symm b).app n PUnit.unit) := by
  let d := (SimplexCategory.const n.unop ⦋0⦌ 0).op
  change (x ⟶[SSet.{u+1}] z).map d ((eComp SSet.{u+1} x y z).app _ (a, b)) = _
  let input : ((x ⟶[SSet.{u+1}] y) ⊗ (y ⟶[SSet.{u+1}] z)) _⦋0⦌ := (a, b)
  exact ((eComp SSet.{u+1} x y z).naturality_apply d input).symm

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the composite enriched vertex is the composite of the
original small functors in the opposite order. -/
theorem ambientOppositeHomVertexMap_comp {x y z : ambientOppositeQuasicategories.{u}}
    (a : (x ⟶[SSet.{u+1}] y) _⦋0⦌) (b : (y ⟶[SSet.{u+1}] z) _⦋0⦌) :
    ambientOppositeHomVertexMap (enrichedCompositionVertex a b) =
      ambientOppositeHomVertexMap b ≫ ambientOppositeHomVertexMap a := by
  apply fullyFaithfulSSetULift.map_injective
  rw [Functor.map_comp, ambientOppositeHomVertexMap_lift, ambientOppositeHomVertexMap_lift,
    ambientOppositeHomVertexMap_lift]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  let A := ((SSet.unitHomEquiv _).symm a).app n PUnit.unit
  let B := ((SSet.unitHomEquiv _).symm b).app n PUnit.unit
  let input : ((x ⟶[SSet.{u+1}] y) ⊗ ((y ⟶[SSet.{u+1}] z) ⊗
    (ambientMarkedValue z).obj)).obj n := (A, (B, v))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (eval_comp x y z) n) input
  change (eval x z).app n
      (((SSet.unitHomEquiv _).symm (enrichedCompositionVertex a b)).app n PUnit.unit, v) =
    (eval x y).app n (A, (eval y z).app n (B, v))
  rw [eComp_extension]
  exact h

open LeanFormalizations.Quasicategories.RightMappingComparison in
set_option backward.isDefEq.respectTransparency false in
private theorem underlyingMap_as_morphismPoint
    {x y : ambientOppositeCatInfinity.{u} _⦋0⦌} (e : Edge x y)
    (h₀ : e.edge.obj (node 0) = coherentNerveVertexEquiv _ x)
    (h₁ : e.edge.obj (node 1) = coherentNerveVertexEquiv _ y) :
    catInfinityUnderlyingMap e =
      ambientOppositeHomVertexMap (coherentNerveMorphismPoint e.edge h₀ h₁) := by
  let v := SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)
  have he : v = e.edge := Equiv.apply_symm_apply _ _
  have hx : v.obj (node 0) = coherentNerveVertexEquiv _ x :=
    (congrArg (fun w : ambientOppositeCatInfinity.{u} _⦋1⦌ ↦ w.obj (node 0)) he).trans h₀
  have hy : v.obj (node 1) = coherentNerveVertexEquiv _ y :=
    (congrArg (fun w : ambientOppositeCatInfinity.{u} _⦋1⦌ ↦ w.obj (node 1)) he).trans h₁
  dsimp only [catInfinityUnderlyingMap]
  rw [coherentNerveEdgeEquiv_apply]
  have H := coherentNerveMorphismPoint_transport he hx hy h₀ h₁ rfl rfl
  rw [eqToHom_refl, NatTrans.id_app] at H
  have H' : coherentNerveMorphismPoint v hx hy = coherentNerveMorphismPoint e.edge h₀ h₁ := H
  rw [← H']
  unfold coherentNerveMorphismPoint
  simp only [homMap, coherentIntervalPathIso_hom]
  congr 1
  let M := (v.map (node 0) (node 1) ≫ eqToHom
    (congrArg₂ (fun a b : ambientOppositeQuasicategories.{u} ↦ a ⟶[SSet.{u+1}] b) hx hy))
  change M.app (op ⦋0⦌)
    ((SimplicialThickening.pathVertex (i := node 0) (j := node 1) (by decide)).app (op ⦋0⦌) PUnit.unit) = _
  congr 1
  apply (nerveEquiv (C := (node.{u+1} (0 : Fin 2) ⟶ node 1))).injective
  exact intervalPathSubsingleton.{u+1}.elim _ _

private theorem edgeObject {x y : ambientOppositeCatInfinity.{u} _⦋0⦌}
    (e : Edge x y) (k : Fin 2) :
    e.edge.obj (node k) = coherentNerveVertexEquiv _ (if k = 0 then x else y) := by
  let f := SSet.yonedaEquiv.symm e.edge
  fin_cases k
  · change e.edge.obj coherentIntervalSource = coherentNerveVertexEquiv _ x
    have h := coherentNerveEdge_source f
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    change (coherentNerveVertexEquiv _)
      (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)) = _
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.src_eq]
  · change e.edge.obj coherentIntervalTarget = coherentNerveVertexEquiv _ y
    have h := coherentNerveEdge_target f
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    change (coherentNerveVertexEquiv _)
      (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)) = _
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.tgt_eq]

private theorem map_enrichedCompositionVertex_transport
    {D : SmallSimplicialCategory.{u}} {a b c a' b' c' : D}
    (h₀ : a = a') (h₁ : b = b') (h₂ : c = c')
    (f : (a ⟶[SSet.{u}] b) _⦋0⦌) (g : (b ⟶[SSet.{u}] c) _⦋0⦌) :
    (eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) h₀ h₂)).app (op ⦋0⦌)
        (enrichedCompositionVertex f g) =
      enrichedCompositionVertex
        ((eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) h₀ h₁)).app (op ⦋0⦌) f)
        ((eqToHom (congrArg₂ (fun v w : D ↦ v ⟶[SSet.{u}] w) h₁ h₂)).app (op ⦋0⦌) g) := by
  subst a' b' c'
  rfl

open CoherentNerveBoundaryFillers in
set_option backward.isDefEq.respectTransparency false in
/-- An actual triangle of the ambient coherent nerve identifies the class of
the long underlying functor with the composite of the two short functors. -/
theorem catInfinityUnderlyingMap_class_comp {x y z : ambientOppositeCatInfinity.{u} _⦋0⦌}
    (e : Edge x y) (f : Edge y z) (g : Edge x z) (s : Edge.CompStruct e f g) :
    functionSpaceIsoClass (catInfinityUnderlyingMap g) =
      functionSpaceIsoClass (catInfinityUnderlyingMap f ≫ catInfinityUnderlyingMap e) := by
  let R := ambientOppositeQuasicategories.{u}
  let X := coherentNerveVertexEquiv R x
  let Y := coherentNerveVertexEquiv R y
  let Z := coherentNerveVertexEquiv R z
  let q := SSet.yonedaEquiv.symm s.simplex
  let B := (boundary 2).ι ≫ q
  let t : NerveFillers B := ⟨q, rfl⟩
  have hFace (i : Fin 3) :
      SSet.yonedaEquiv (boundary.ι i ≫ B) = (ambientOppositeCatInfinity.{u}).δ i s.simplex := by
    rw [← Category.assoc, boundary.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  have he : SSet.yonedaEquiv (boundary.ι (2 : Fin 3) ≫ B) = e.edge := (hFace 2).trans s.d₂
  have hf : SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ B) = f.edge := (hFace 0).trans s.d₀
  have hg : SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ B) = g.edge := (hFace 1).trans s.d₁
  have bx : boundaryObj B 0 = X := (boundaryFaceObjEq B (2 : Fin 3) 0).symm.trans
    ((congrArg (fun v : ambientOppositeCatInfinity.{u} _⦋1⦌ ↦ v.obj (node 0)) he).trans (edgeObject e 0))
  have by' : boundaryObj B 1 = Y := (boundaryFaceObjEq B (2 : Fin 3) 1).symm.trans
    ((congrArg (fun v : ambientOppositeCatInfinity.{u} _⦋1⦌ ↦ v.obj (node 1)) he).trans (edgeObject e 1))
  have bz : boundaryObj B 2 = Z := (boundaryFaceObjEq B (0 : Fin 3) 1).symm.trans
    ((congrArg (fun v : ambientOppositeCatInfinity.{u} _⦋1⦌ ↦ v.obj (node 1)) hf).trans (edgeObject f 1))
  let move {a b a' b' : R} (ha : a = a') (hb : b = b') :=
    eqToHom (congrArg₂ (fun v w : R ↦ v ⟶[SSet.{u+1}] w) ha hb)
  let a := coherentNerveMorphismPoint e.edge (edgeObject e 0) (edgeObject e 1)
  let b := coherentNerveMorphismPoint f.edge (edgeObject f 0) (edgeObject f 1)
  let d := coherentNerveMorphismPoint g.edge (edgeObject g 0) (edgeObject g 1)
  have ha : (move bx by').app (op ⦋0⦌) (triangleBoundaryEdgePoint B 2) = a := by
    rw [triangleBoundaryEdgePoint_eq]
    exact coherentNerveMorphismPoint_transport he _ _ _ _ bx by'
  have hb : (move by' bz).app (op ⦋0⦌) (triangleBoundaryEdgePoint B 0) = b := by
    rw [triangleBoundaryEdgePoint_eq]
    exact coherentNerveMorphismPoint_transport hf _ _ _ _ by' bz
  have hd : (move bx bz).app (op ⦋0⦌) (triangleBoundaryEdgePoint B 1) = d := by
    rw [triangleBoundaryEdgePoint_eq]
    exact coherentNerveMorphismPoint_transport hg _ _ _ _ bx bz
  let path := (coherentNerveTriangleEdge B t).map (move bx bz)
  have hstart : (move bx bz).app (op ⦋0⦌) (coherentNerveTriangleEndpoint B 1) = d := by
    rw [coherentNerveTriangleEndpoint_eq, ite_eq_left rfl]
    exact hd
  have hstop : (move bx bz).app (op ⦋0⦌) (coherentNerveTriangleEndpoint B 0) =
      enrichedCompositionVertex a b := by
    rw [coherentNerveTriangleEndpoint_eq, ite_eq_right (by decide)]
    exact (map_enrichedCompositionVertex_transport bx by' bz _ _).trans (congrArg₂ _ ha hb)
  rw [underlyingMap_as_morphismPoint e (edgeObject e 0) (edgeObject e 1),
    underlyingMap_as_morphismPoint f (edgeObject f 0) (edgeObject f 1),
    underlyingMap_as_morphismPoint g (edgeObject g 0) (edgeObject g 1), ← ambientOppositeHomVertexMap_comp]
  exact ambientOppositeHomVertexMap_isoClass_eq_of_edge
    (Edge.mk path.edge (path.src_eq.trans hstart) (path.tgt_eq.trans hstop))

set_option backward.isDefEq.respectTransparency false in
private theorem ambientOppositeHomVertexMap_id (x : ambientOppositeQuasicategories.{u}) :
    ambientOppositeHomVertexMap ((SSet.unitHomEquiv _) (eId SSet.{u+1} x)) = 𝟙 _ := by
  apply fullyFaithfulSSetULift.map_injective
  rw [CategoryTheory.Functor.map_id U, ambientOppositeHomVertexMap_lift, Equiv.symm_apply_apply]
  exact eval_id x

set_option backward.isDefEq.respectTransparency false in
theorem catInfinityUnderlyingMap_id (x : ambientOppositeCatInfinity.{u} _⦋0⦌) :
    catInfinityUnderlyingMap (Edge.id x) = 𝟙 _ := by
  let D := ambientOppositeQuasicategories.{u}
  let X := coherentNerveVertexEquiv D x
  let K := SimplicialThickening.functor (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap
  have h₀ : (Edge.id x).edge.obj (node 0) = X := edgeObject (Edge.id x) 0
  have h₁ : (Edge.id x).edge.obj (node 1) = X := edgeObject (Edge.id x) 1
  rw [underlyingMap_as_morphismPoint _ h₀ h₁, ← ambientOppositeHomVertexMap_id X]
  congr 1
  let z := node.{u+1} (n := 0) 0
  have hx : x.obj z = X := (coherentNerveVertexEquiv_eval x).symm
  have hmap : K.map (node 0) (node 1) =
      coherentIntervalPathIso.inv ≫ eId SSet.{u+1} z := by
    let k : (node.{u+1} (0 : Fin 2) ⟶[SSet.{u+1}] node 1) ⟶
      (z ⟶[SSet.{u+1}] z) := K.map (node 0) (node 1)
    exact SimplicialThickening.hom_ext_of_subsingleton (i := z) (j := z) k _
  have h₀' : (Edge.id x).edge.obj (node 0) = x.obj z := rfl
  have h₁' : (Edge.id x).edge.obj (node 1) = x.obj z := rfl
  have hpoint : coherentNerveMorphismPoint (Edge.id x).edge h₀' h₁' =
      (SSet.unitHomEquiv _) (eId SSet.{u+1} (x.obj z)) := by
    unfold coherentNerveMorphismPoint
    simp only [eqToHom_refl, Category.comp_id]
    change (K.map (node 0) (node 1) ≫ x.map z z).app _ _ = _
    rw [hmap, Category.assoc, x.map_id]
    rfl
  have h := coherentNerveMorphismPoint_transport (s := (Edge.id x).edge) rfl h₀' h₁' h₀ h₁ hx hx
  rw [← h, hpoint]
  have hid {V W : D} (h : V = W) :
      (eqToHom (congrArg₂ (fun a b : D ↦ a ⟶[SSet.{u+1}] b) h h)).app (op ⦋0⦌)
        ((SSet.unitHomEquiv _) (eId SSet.{u+1} V)) =
      (SSet.unitHomEquiv _) (eId SSet.{u+1} W) := by
    subst W
    rw [eqToHom_refl, NatTrans.id_app]
    rfl
  exact hid hx


set_option backward.isDefEq.respectTransparency false in
/-- An actual morphism from a comparison cocone to the chosen colimit
transfers joint surjectivity along the original legs. -/
theorem CatInfinityCoconeComponents.of_comparison
    {J : SSet.{u+1}} {A : SSet.{u}} (p : J ⟶ ambientOppositeCatInfinity.{u})
    {c d : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u}}
    (hc : simplicialLeftConeDiagram.app J ≫ c = p)
    (hd : simplicialLeftConeDiagram.app J ≫ d = p)
    (hcol : IsInfinityLimit p (leftConeVertex p c hc))
    (e : (simplicialOvercategory p).Edge (leftConeVertex p c hc) (leftConeVertex p d hd))
    (htrial : CatInfinityCoconeComponents A d) : CatInfinityCoconeComponents A c := by
  let : ambientOppositeCatInfinity.{u}.Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u+1} ambientOppositeQuasicategories.{u}) _ _
      ambientOppositeQuasicategories_kanComplex
  obtain ⟨r, ⟨h⟩⟩ := exists_section_of_limitCone_edge p hcol e
  let E := catInfinityConeComparisonApexEdge p c d hc hd e
  let R := catInfinityConeComparisonApexEdge p d c hd hc r
  let P := simplicialOvercategoryProjection p
  let s := h.map P
  have hs : Edge.CompStruct E R (Edge.id (catInfinityCoconeApex c)) := by
    refine Edge.CompStruct.mk s.simplex s.d₂ s.d₀ ?_
    rw [s.d₁, Edge.map_edge, Edge.id_edge, Edge.id_edge]
    rw [SimplicialObject.σ, SimplicialObject.σ,
      P.naturality_apply (SimplexCategory.σ (0 : Fin 1)).op]
    exact congrArg (ambientOppositeCatInfinity.{u}.map (SimplexCategory.σ (0 : Fin 1)).op)
      (leftConeVertex_projection p c hc)
  have hcomp : functionSpaceIsoClass (catInfinityUnderlyingMap R ≫ catInfinityUnderlyingMap E) =
      functionSpaceIsoClass (𝟙 (catInfinityUnderlying (catInfinityCoconeApex c))) := by
    rw [← catInfinityUnderlyingMap_class_comp E R _ hs, catInfinityUnderlyingMap_id]
  intro f
  obtain ⟨j, g, hg⟩ := htrial (f ≫ catInfinityUnderlyingMap R)
  let dc := (simplicialLeftConeDiagram.app J ≫ c).app (op ⦋0⦌) j
  let dd := (simplicialLeftConeDiagram.app J ≫ d).app (op ⦋0⦌) j
  have hdc : dc = p.app (op ⦋0⦌) j := congrArg (fun f ↦ f.app (op ⦋0⦌) j) hc
  have hdd : dd = p.app (op ⦋0⦌) j := congrArg (fun f ↦ f.app (op ⦋0⦌) j) hd
  let ec := catInfinityCoconeEdge c j
  let ed := catInfinityCoconeEdge d j
  let Ec := Edge.mk ec.edge ec.src_eq (ec.tgt_eq.trans hdc)
  let Ed := Edge.mk ed.edge ed.src_eq (ed.tgt_eq.trans hdd)
  have hEc := underlyingMap_transport rfl hdc ec Ec rfl
  have hEd := underlyingMap_transport rfl hdd ed Ed rfl
  rw [eqToHom_refl, Category.comp_id] at hEc hEd
  have he : functionSpaceIsoClass (catInfinityUnderlyingMap Ec) =
      functionSpaceIsoClass (catInfinityUnderlyingMap Ed ≫ catInfinityUnderlyingMap E) :=
    catInfinityUnderlyingMap_class_comp E Ed Ec (catInfinityConeComparisonLegTriangle p c d hc hd e j)
  let gP := g ≫ eqToHom (congrArg catInfinityUnderlying hdd)
  have hcl : (g ≫ eqToHom (congrArg catInfinityUnderlying (hdd.trans hdc.symm))) ≫
      catInfinityUnderlyingMap ec = gP ≫ catInfinityUnderlyingMap Ec := by
    rw [hEc, Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans]
    exact (Category.assoc _ _ _).symm
  have hdl : gP ≫ catInfinityUnderlyingMap Ed = g ≫ catInfinityCoconeLeg d j := by
    rw [Category.assoc, ← hEd]
  refine ⟨j, g ≫ eqToHom (congrArg catInfinityUnderlying (hdd.trans hdc.symm)), ?_⟩
  change functionSpaceIsoClass (_ ≫ catInfinityUnderlyingMap ec) = functionSpaceIsoClass f
  calc
    _ = functionSpaceIsoClass (gP ≫ catInfinityUnderlyingMap Ec) := congrArg functionSpaceIsoClass hcl
    _ = functionSpaceIsoClass (gP ≫ (catInfinityUnderlyingMap Ed ≫ catInfinityUnderlyingMap E)) := by
      rw [← pre_functionSpaceIsoClass, he, pre_functionSpaceIsoClass]
    _ = functionSpaceIsoClass (f ≫ (catInfinityUnderlyingMap R ≫ catInfinityUnderlyingMap E)) := by
      rw [← Category.assoc, hdl, ← post_functionSpaceIsoClass, hg,
        post_functionSpaceIsoClass, Category.assoc]
    _ = functionSpaceIsoClass f := by
      rw [← pre_functionSpaceIsoClass, hcomp, pre_functionSpaceIsoClass, Category.comp_id]

end

end HigherToposTheory
