module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory

/-!
# Tensors of strongly saturated arrows

[HTT Remark 5.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=495)
(April 2017, printed p. 477). The tensor of an arrow by a simplicial set is
the colimit of the constant diagram on that arrow in the arrow quasicategory.
Evaluation at either endpoint gives the corresponding tensor of an object.
This is the operation used with the simplicial sphere in Proposition 5.5.4.15.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.LocalEquivalences

private abbrev ArrowSpace (C : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj C

variable {C K : SSet.{u}}

/-- The actual edge at the apex of a cone in the arrow quasicategory. For a colimit cone
on the constant diagram at `f`, this is the tensor of `f` by the indexing shape. -/
@[expose] noncomputable def spaceTensorEdge (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))

private theorem arrowEndpoint_arrowVertex (f : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) :
    (arrowEndpoint C i).app (op ⦋0⦌) (arrowVertex f) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  let p := (SSet.const (arrowVertex f) : (Δ[0] : SSet.{u}) ⟶ ArrowSpace C)
  have hp : p = curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫ f) := by
    dsimp only [p]
    rw [← SSet.yonedaEquiv_symm_zero, arrowVertex, Equiv.symm_apply_apply]
  have he : p ≫ arrowEndpoint C i = SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    rw [hp, curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint, lift_fst]
    exact SSet.const_comp _ _
  simpa only [p, SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv he

/-- The apex of an evaluated tensor cone is the chosen endpoint of its actual tensor edge. -/
theorem spaceTensorEdge_endpoint (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (i : Fin 2) :
    (q ≫ arrowEndpoint C i).app (op ⦋0⦌) (simplicialRightConeVertex K) =
      (spaceTensorEdge q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  rw [NatTrans.comp_app, comp_apply, ← arrowEndpoint_arrowVertex, spaceTensorEdge,
    arrowVertex_edgeOfArrowVertex]

/-- An endpoint of a cone over the constant arrow diagram restricts to the corresponding
constant object diagram, using the original evaluation along `Δ[0] ⟶ Δ[1]`. -/
theorem spaceTensorEdge_endpoint_base {f : (Δ[1] : SSet.{u}) ⟶ C}
    {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : simplicialRightConeDiagram.app K ≫ q = SSet.const (arrowVertex f)) (i : Fin 2) :
    simplicialRightConeDiagram.app K ≫ q ≫ arrowEndpoint C i =
      SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
  rw [← Category.assoc, hq, SSet.const_comp, arrowEndpoint_arrowVertex]

/-- **HTT Remark 5.5.4.8.** Every choice of colimit of the constant diagram on an original
arrow in a strongly saturated class has its actual tensor edge in that class. -/
theorem IsStronglySaturated.spaceTensorEdge_mem {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : IsStronglySaturated.{u,w} S) (hK : FunctorToTypes.Small.{w} K)
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : f ∈ S)
    {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : simplicialRightConeDiagram.app K ≫ q = SSet.const (arrowVertex f))
    (hcolimit : IsColimitDiagram q) : spaceTensorEdge q ∈ S := by
  apply hS.colimit hK hcolimit
  intro x
  rw [hq]
  change edgeOfArrowVertex (arrowVertex f) ∈ S
  simpa only [edgeOfArrowVertex_arrowVertex] using hf

/-- The tensor of the original arrow exists as soon as the original target quasicategory admits
colimits of this shape. The same cone realizes both endpoint tensors and its apex is in `S`. -/
theorem IsStronglySaturated.exists_spaceTensorEdge [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u,w} S)
    (hK : FunctorToTypes.Small.{w} K)
    (hC : ∀ p : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c)
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : f ∈ S) :
    ∃ q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      simplicialRightConeDiagram.app K ≫ q = SSet.const (arrowVertex f) ∧
      IsColimitDiagram q ∧ (∀ i, IsColimitDiagram (q ≫ arrowEndpoint C i)) ∧
      spaceTensorEdge q ∈ S := by
  let p : K ⟶ ArrowSpace C := SSet.const (arrowVertex f)
  obtain ⟨q, hq, hcolimit⟩ := exists_colimitDiagram_functorSimplicialSet p
    (fun s ↦ hC (p ≫ evalAtVertex s C))
  refine ⟨q, hq, hcolimit, ?_, hS.spaceTensorEdge_mem hK hf hq hcolimit⟩
  have he := (isColimitDiagram_functorSimplicialSet_iff q (fun s ↦ hC _)).1 hcolimit
  exact fun i ↦ he (stdSimplex.obj₀Equiv.symm i)

/-- The comparison of two choices of tensor comes from the isomorphism between the two
initial objects in the undercategory of the exact same constant arrow diagram. -/
theorem spaceTensorEdge_iso [C.Quasicategory] {f : (Δ[1] : SSet.{u}) ⟶ C}
    {q r : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : simplicialRightConeDiagram.app K ≫ q = SSet.const (arrowVertex f))
    (hr : simplicialRightConeDiagram.app K ≫ r = SSet.const (arrowVertex f))
    (hq' : IsColimitDiagram q) (hr' : IsColimitDiagram r) :
    Nonempty (SSet.HomotopyCategory.mk (arrowVertex (spaceTensorEdge q)) ≅
      SSet.HomotopyCategory.mk (arrowVertex (spaceTensorEdge r))) := by
  let p : K ⟶ ArrowSpace C := SSet.const (arrowVertex f)
  let : (ArrowSpace C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩
  let d := (simplicialUndercategoryVertexEquiv p).symm ⟨r, hr⟩
  have hc : IsInfinityColimit p c := (isInfinityColimit_iff_isColimitDiagram p c).2 (by
    simpa only [c, Equiv.apply_symm_apply] using hq')
  have hd : IsInfinityColimit p d := (isInfinityColimit_iff_isColimitDiagram p d).2 (by
    simpa only [d, Equiv.apply_symm_apply] using hr')
  obtain ⟨e⟩ := colimit_iso p hc hd
  have hApex (s : simplicialRightCone K ⟶ ArrowSpace C)
      (hs : simplicialRightConeDiagram.app K ≫ s = p) :
      (simplicialUndercategoryProjection p).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv p).symm ⟨s, hs⟩) =
          arrowVertex (spaceTensorEdge s) := by
    rw [spaceTensorEdge, arrowVertex_edgeOfArrowVertex, ← cone_apex]
    let v := (simplicialUndercategoryVertexEquiv p).symm ⟨s, hs⟩
    change Apex p v = rightConePoint s
    rw [← vertex_apex p v]
    change rightConePoint ((simplicialUndercategoryVertexEquiv p
      ((simplicialUndercategoryVertexEquiv p).symm ⟨s, hs⟩)).val) = rightConePoint s
    rw [Equiv.apply_symm_apply]
  let e' := (SSet.mapHomotopyCategory (simplicialUndercategoryProjection p)).mapIso e
  change SSet.HomotopyCategory.mk (Apex p c) ≅ SSet.HomotopyCategory.mk (Apex p d) at e'
  exact ⟨by simpa only [Apex, c, d, hApex q hq, hApex r hr] using e'⟩

end HigherToposTheory.LocalEquivalences
