module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.TruncatedMorphisms

import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.RightMappingSpaces
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.KanHomotopyCategory

/-!
# Homotopic edges of spaces induce the same map on components

Every edge of the ∞-category `spaces` between Kan complexes `X` and `Y` is `spacesEdge f` for a
unique map `f : X ⟶ Y` (`spacesEdge_bijective`). This file shows that the class of
`spacesEdge f` in the homotopy category of `spaces` determines the map `f` induces on path
components (`mapπ₀_eq_of_homMk_spacesEdge_eq`). The Book uses this to read off components from
relations in the homotopy category of `spaces`, for HTT Example 6.1.6.2.

## Route

Two parallel edges of a quasicategory have the same class exactly when a `2`-simplex joins them
over the degenerate edge at the source (`homotopic_iff_homMk_eq`). Such a `2`-simplex is an
edge of the right mapping space (`rightMappingSpaceStdSimplexEquiv`), so the vertices of the
right mapping space that represent the two edges lie in one path component. The vertex of
`spacesEdge f` is the image of `f` under the comparison `spacesInternalHomToRightMapping` from
the lifted internal hom, which has a simplicial homotopy inverse and so is injective on
components. Evaluating the internal hom at a vertex of `X` then takes the component of `f` to the
component of its value.

The module also records that an edge of `spaces` is an equivalence exactly when its map is a
simplicial homotopy equivalence (`isEquivalenceEdge_spacesEdge_iff`), the case `k = -2` of
Remark 5.5.6.9.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section RightMappingVertex

variable {C : SSet.{u}} {x y : C _⦋0⦌}

/-- The edge represented by a vertex of the Book right mapping space. -/
private def rightMappingVertexEdge (w : (rightMappingSpace x y) _⦋0⦌) : Edge x y :=
  LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y
    ((rightMappingSpaceIso x y).hom.app (op ⦋0⦌) w)

private theorem rightMappingVertexEdge_injective :
    Function.Injective (rightMappingVertexEdge (x := x) (y := y)) := by
  intro w w' h
  have h' := congrArg ((rightMappingSpaceIso x y).inv.app (op ⦋0⦌))
    ((LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).injective h)
  have hinv (z : (rightMappingSpace x y) _⦋0⦌) :
      (rightMappingSpaceIso x y).inv.app (op ⦋0⦌)
        ((rightMappingSpaceIso x y).hom.app (op ⦋0⦌) z) = z :=
    ConcreteCategory.congr_hom (congr_app (rightMappingSpaceIso x y).hom_inv_id (op ⦋0⦌)) z
  rwa [hinv, hinv] at h'

/-- The edge of a vertex of the right mapping space is its `1`-simplex in the standard
simplex description. -/
private theorem rightMappingVertexEdge_edge (g : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y) :
    (rightMappingVertexEdge (yonedaEquiv g)).edge =
      yonedaEquiv (rightMappingSpaceStdSimplexEquiv x y 0 g).val := by
  let s := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let a := (rightMappingSpaceIso x y).hom.app (op ⦋0⦌) (yonedaEquiv g)
  have ha : yonedaEquiv.symm a = g ≫ (rightMappingSpaceIso x y).hom := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
  have h₁ := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val x y a
  rw [ha, rightMappingSpaceIso_probe, rightMappingSpaceHomEquiv_val] at h₁
  have h₂ : yonedaEquiv.symm (rightMappingVertexEdge (yonedaEquiv g)).edge =
      (rightMappingSpaceStdSimplexEquiv x y 0 g).val := by
    rw [rightMappingSpaceStdSimplexEquiv_val, h₁]
    exact (Iso.inv_hom_id_assoc s _).symm
  rw [← h₂, Equiv.apply_symm_apply]

private theorem tensorHomOf_δ_eq (i : Fin 2) :
    AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
  fin_cases i <;> ext k : 3 <;> fin_cases k <;> rfl

/-- A `2`-simplex joining two parallel edges over the degenerate edge at the source puts the
vertices of the right mapping space that represent them in one path component. -/
private theorem π₀_mk_eq_of_compStruct {e e' : Edge x y} (σ : Edge.CompStruct (Edge.id x) e e')
    {w w' : (rightMappingSpace x y) _⦋0⦌} (hw : rightMappingVertexEdge w = e)
    (hw' : rightMappingVertexEdge w' = e') : π₀.mk w' = π₀.mk w := by
  let a : (Δ[2] : SSet.{u}) ⟶ C := yonedaEquiv.symm σ.simplex
  have h₁ : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ a = SSet.const x := by
    have hi : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
      ext i : 3
      fin_cases i <;> rfl
    rw [hi]
    change stdSimplex.δ 2 ≫ yonedaEquiv.symm σ.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂, Edge.id_edge,
      ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const]
  have h₂ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ a = SSet.const y := by
    have hi : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      ext i : 3
      fin_cases i
      rfl
    rw [hi, Functor.map_comp, Category.assoc]
    change stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ yonedaEquiv.symm σ.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀, e.δ_zero_yonedaEquiv_symm,
      yonedaEquiv_symm_zero]
  let g := (rightMappingSpaceStdSimplexEquiv x y 1).symm ⟨a, h₁, h₂⟩
  have hg : (rightMappingSpaceStdSimplexEquiv x y 1 g).val = a :=
    congrArg Subtype.val ((rightMappingSpaceStdSimplexEquiv x y 1).apply_symm_apply _)
  have hface (i : Fin 2) :
      (rightMappingVertexEdge (yonedaEquiv (stdSimplex.δ i ≫ g))).edge =
        C.δ i.castSucc σ.simplex := by
    rw [rightMappingVertexEdge_edge]
    change yonedaEquiv (rightMappingSpaceStdSimplexEquiv x y 0
      (stdSimplex.map (SimplexCategory.δ i) ≫ g)).val = _
    rw [rightMappingSpaceStdSimplexEquiv_naturality, hg, tensorHomOf_δ_eq]
    exact (stdSimplex.yonedaEquiv_δ_comp a i.castSucc).trans (by rw [Equiv.apply_symm_apply])
  have h₀ : yonedaEquiv (stdSimplex.δ 0 ≫ g) = w :=
    rightMappingVertexEdge_injective (Edge.ext ((hface 0).trans (σ.d₀.trans (by rw [hw]))))
  have h₁ : yonedaEquiv (stdSimplex.δ 1 ≫ g) = w' :=
    rightMappingVertexEdge_injective (Edge.ext ((hface 1).trans (σ.d₁.trans (by rw [hw']))))
  exact π₀.sound (Edge.mk (yonedaEquiv g) ((stdSimplex.yonedaEquiv_δ_comp g 1).symm.trans h₁)
    ((stdSimplex.yonedaEquiv_δ_comp g 0).symm.trans h₀))

end RightMappingVertex

/-- Components of a universe lift are the components of the original simplicial set. -/
private theorem π₀_mk_eq_of_ulift {K : SSet.{u}} {a b : K _⦋0⦌}
    (h : π₀.mk (X := (SSet.uliftFunctor.{v, u}).obj K) (ULift.up a) = π₀.mk (ULift.up b)) :
    π₀.mk a = π₀.mk b := by
  let F : π₀ ((SSet.uliftFunctor.{v, u}).obj K) → π₀ K :=
    π₀.lift (fun z ↦ π₀.mk z.down) (fun _ _ e ↦ π₀.sound
      (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))
  exact congrArg F h

/-- Evaluation of the internal hom at a vertex sends the vertex of a map to its value. -/
private theorem ihomEvaluation_app {X Y : SSet.{u}} (x₀ : X _⦋0⦌) (k : X ⟶ Y) :
    (lift (SSet.const x₀) (𝟙 _) ≫ (ihom.ev X).app Y).app (op ⦋0⦌)
      (yonedaEquiv (curry (fst X (Δ[0] : SSet.{u}) ≫ k))) = k.app (op ⦋0⦌) x₀ := by
  rw [← yonedaEquiv_comp, ← Category.assoc, CartesianMonoidalCategory.comp_lift, comp_const,
    Category.comp_id, ← Category.id_comp (curry (fst X (Δ[0] : SSet.{u}) ≫ k)),
    ← CartesianMonoidalCategory.lift_whiskerLeft, Category.assoc, ← uncurry_eq, uncurry_curry,
    CartesianMonoidalCategory.lift_fst_assoc, yonedaEquiv_comp, yonedaEquiv_const]

/-- **Homotopic edges of spaces induce the same map on components.** If two maps of Kan
complexes give the same morphism of the homotopy category of `spaces`, they induce the same map
on path components. -/
theorem mapπ₀_eq_of_homMk_spacesEdge_eq {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {f f' : X ⟶ Y}
    (h : HomotopyCategory.homMk (spacesEdge f) = HomotopyCategory.homMk (spacesEdge f')) :
    mapπ₀ f = mapπ₀ f' := by
  obtain ⟨σ⟩ := (LeanFormalizations.Quasicategories.homotopic_iff_homMk_eq _ _).2 h
  let Ψ := spacesInternalHomToRightMapping (KanCat.of X) (KanCat.of Y)
  let vtx (k : X ⟶ Y) : ((ihom X).obj Y) _⦋0⦌ :=
    yonedaEquiv (curry (fst X (Δ[0] : SSet.{u}) ≫ k))
  have hv (k : X ⟶ Y) :
      rightMappingVertexEdge (Ψ.app (op ⦋0⦌) (ULift.up (vtx k))) = spacesEdge k := rfl
  have hc := π₀_mk_eq_of_compStruct σ (hv f) (hv f')
  have : ((ihom X).obj Y).KanComplex := KanCat.kanComplex_sHom (KanCat.of X) (KanCat.of Y)
  have : ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom X).obj Y)).KanComplex :=
    inferInstanceAs ((SSet.uliftFunctor.{u + 1, u}).obj _).KanComplex
  have : (rightMappingSpace (spaces.ofKan (KanCat.of X))
      (spaces.ofKan (KanCat.of Y))).KanComplex := rightMappingSpace_kanComplex _ _
  have hΨ : Function.Injective (mapπ₀ Ψ) :=
    (bijective_mapπ₀_of_localized_isIso
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u + 1} Ψ
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan Ψ).2
        (spacesInternalHomToRightMapping_homotopyInverse _ _))).1
  have hcomp : π₀.mk (vtx f') = π₀.mk (vtx f) :=
    π₀_mk_eq_of_ulift.{u, u + 1}
      (@hΨ (π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X).obj Y)) (ULift.up (vtx f')))
        (π₀.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X).obj Y)) (ULift.up (vtx f))) hc)
  funext c
  induction c using π₀.rec with
  | mk x₀ =>
    let ev : (ihom X).obj Y ⟶ Y := lift (SSet.const x₀) (𝟙 _) ≫ (ihom.ev X).app Y
    have he := congrArg (mapπ₀ ev) hcomp
    rw [mapπ₀_mk, mapπ₀_mk, ihomEvaluation_app, ihomEvaluation_app] at he
    rw [mapπ₀_mk, mapπ₀_mk]
    exact he.symm

/-- `IsIso` of the class of an edge depends only on its underlying simplex. -/
private theorem isIso_homMk_mk'_iff {C : SSet.{u}} {a b : C _⦋0⦌} (e : SSet.Edge a b) :
    IsIso (HomotopyCategory.homMk (Edge.mk' e.edge)) ↔ IsIso (HomotopyCategory.homMk e) := by
  obtain ⟨edge, rfl, rfl⟩ := e
  rfl

/-- **Equivalences of spaces are homotopy equivalences.** The edge of `spaces` given by a map of
Kan complexes is an equivalence exactly when the map is a simplicial homotopy equivalence. This
is the case `k = -2` of Remark 5.5.6.9 (`isTruncatedMorphism_spacesEdge_iff`), with
Example 5.5.6.13 (`isTruncatedMorphism_neg_two_iff_isIso`). -/
theorem isEquivalenceEdge_spacesEdge_iff {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (g : X ⟶ Y) :
    IsEquivalenceEdge (yonedaEquiv.symm (spacesEdge g).edge) ↔
      HasSimplicialHomotopyInverse g := by
  rw [IsEquivalenceEdge, Equiv.apply_symm_apply, isIso_homMk_mk'_iff,
    ← isTruncatedMorphism_neg_two_iff_isIso, isTruncatedMorphism_spacesEdge_iff,
    isTruncatedKanMap_neg_two_iff]

end

end HigherToposTheory
