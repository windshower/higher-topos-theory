module

import HigherToposTheory.Chapter5.EnrichedProductReflection
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sigma

/-! A moving simplicial example of the enriched finite-product reflection. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.EnrichedCategory Opposite
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.EnrichedProductReflection.Examples

/-- The simplicial set whose simplices are arbitrary tuples of vertices. -/
private def vertices (A : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → A
  map f := ↾fun v i ↦ v (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

local instance : EnrichedCategory SSet.{0} ℕ where
  Hom x y := vertices (Fin x → Fin y)
  id _ := { app _ := ↾fun _ _ ↦ id, naturality _ _ _ := rfl }
  comp _ _ _ := { app _ := ↾fun p i ↦ p.2 i ∘ p.1 i, naturality _ _ _ := rfl }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

private abbrev C : SmallSimplicialCategory.{0} := EnrichedCat.of SSet.{0} ℕ

private def indices (X : Family C) : Fin (Fintype.card (Σ i, Fin (X.obj i))) ≃
    (Σ i, Fin (X.obj i)) := (Fintype.equivFin _).symm

private def P : Products C where
  obj X := Fintype.card (Σ i, Fin (X.obj i))
  ι X i := { app _ := ↾fun _ _ j ↦ (indices X).symm ⟨i, j⟩, naturality _ _ _ := rfl }
  bijective X d n := by
    constructor
    · intro f g h
      funext v j
      let p := indices X j
      have e := congrFun (congrFun (congrFun h p.1) v) p.2
      change f v ((indices X).symm (indices X j)) = g v ((indices X).symm (indices X j)) at e
      simpa only [Equiv.symm_apply_apply] using e
    · intro f
      refine ⟨fun v j ↦ f ((indices X) j).1 v ((indices X) j).2, ?_⟩
      funext i v j
      have e := (indices X).apply_symm_apply ⟨i, j⟩
      exact congrArg (fun p : Σ i, Fin (X.obj i) ↦ f p.1 v p.2) e

/-- The enriched representable at the two-element object. -/
private def G : SimplicialPresheafDiagram C :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ (x ⟶[SSet.{0}] (show C from (2 : ℕ))))
    (fun _ _ ↦ eComp SSet.{0} _ _ _) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)⟩

private theorem G_act {x y : C} {n : SimplexCategoryᵒᵖ}
    (a : (x ⟶[SSet.{0}] y).obj n) (v : (G.presheaf.value y).obj n) :
    Diagram.act G a v = fun j ↦ v j ∘ a j := by
  have h : G.presheaf.action x y = eComp SSet.{0} x y (show C from (2 : ℕ)) := by
    unfold G
    rw [SimplicialPresheaf.ofAction_action]
  change (G.presheaf.action x y).app n ⟨a, v⟩ = _
  rw [h]
  rfl

private theorem G_preserves : Diagram.PreservesProducts P G := by
  apply (Diagram.preservesProducts_iff P G).mpr
  intro X n
  have h : (fun v : (G.presheaf.value (P.obj X)).obj n ↦
      fun i ↦ Diagram.act G (P.leg X i n) v) =
      fun v i ↦ comp (P.leg X i n) v := by
    funext v i
    exact G_act _ _
  rw [h]
  exact P.bijective X (show C from (2 : ℕ)) n

private abbrev pair : Family C := ⟨2, fun _ ↦ (1 : ℕ)⟩

private abbrev empty : Family C := ⟨0, Fin.elim0⟩

private def edge : (G.presheaf.value (show C from (1 : ℕ))).obj (op ⦋1⦌) :=
  fun t _ ↦ t

private def pairEdge (i : Fin 2) : (G.presheaf.value (pair.obj i)).obj (op ⦋1⦌) :=
  fun t _ ↦ if i = 0 then t else 1

/-- The actual image of a coend generator under the first projection comes from
the moving edge via the specified singleton unit. -/
example :
    let x := Diagram.plusMk P G pair (identity (P.obj pair) (op ⦋1⦌)) pairEdge
    ((Diagram.productComparison P (Diagram.LPlus P G) pair).app (op ⦋1⦌) x) 0 =
      (SimplicialPresheafDiagram.component (Diagram.unit P G) (show C from (1 : ℕ))).app (op ⦋1⦌) edge := by
  dsimp only
  change Diagram.act (Diagram.LPlus P G) (P.leg pair 0 (op ⦋1⦌)) _ = _
  rw [Diagram.plusMk_act, comp_identity, Diagram.plusMk_leg_single]
  rfl

/-- The actual empty-family projection has a unique simplex over the empty tuple. -/
example (n : SimplexCategoryᵒᵖ) :
    Unique (((Diagram.LPlus P G).presheaf.value (P.obj empty)).obj n) := by
  let h := (Diagram.preservesProducts_iff P (Diagram.LPlus P G)).mp
    (Diagram.LPlus_preservesProducts P G) empty n
  let e := Equiv.ofBijective _ h
  exact {
    default := e.symm (fun i ↦ Fin.elim0 i)
    uniq := fun v ↦ e.injective (by
      funext i
      exact Fin.elim0 i) }

private def moving : Diagram.Param (Δ[1] : SSet.{0}) G G :=
  Diagram.Param.ofDegreewise (fun _ _ a _ j _ ↦ (SSet.stdSimplex.objEquiv a).toOrderHom j)
    (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ h a _ ↦ G_act h (fun j _ ↦ (SSet.stdSimplex.objEquiv a).toOrderHom j))

/-- Precomposition by the specified unit recovers the moving map at both
vertices of its parameter edge. -/
example (i : Fin 2) :
    let lifted := Diagram.extendParam P G_preserves moving
    let projected := (Diagram.mappingPrecomp (G := G) (Diagram.unit P G)).app (op ⦋1⦌) lifted
    Diagram.Param.evaluate projected (show C from (1 : ℕ)) (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) edge i 0 = i := by
  -- Evaluate the projection formula for the singleton representative of the actual unit.
  have h := Diagram.extendParam_precomp P G_preserves moving
  change Diagram.Param.evaluate (Diagram.Param.precomp (Diagram.unit P G)
    (Diagram.extendParam P G_preserves moving)) (show C from (1 : ℕ)) (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) edge i 0 = i
  rw [h]
  rfl

end HigherToposTheory.EnrichedProductReflection.Examples
