module

import all Examples.UniversalColimits
import all Examples.ColimitTransformations
import HigherToposTheory.Chapter6.CoproductSubobjects

/-! Witnesses for HTT Remark 6.2.3.9 and Corollary 6.2.3.11.

- In any quasicategory with pullbacks and for any diagram on a set `A`, the map
  `θ : Sub(∐ X_a) → ∏ Sub(X_a)` sends the largest subobject to the family of largest subobjects.
- The terminal quasicategory `Δ[0]` has pullbacks, universal colimits and colimits of every shape
  (private helpers of `Examples/ColimitTransformations` and `Examples/UniversalColimits`, reached
  through `import all`), and every diagram in it is a colimit diagram. So for coproducts indexed
  by the two-element set `Bool` all hypotheses of Remark 6.2.3.9 and Corollary 6.2.3.11 are met:
  monomorphisms into the coproduct decompose, `θ` is an order embedding, coproduct diagrams with
  prescribed summands exist, the induced map of two coproducts exists and is an effective
  epimorphism, the identity of the coproduct satisfies the homotopy-category form of the
  corollary, and every transformation onto a coproduct diagram (its components are equivalences,
  hence effective epimorphisms) has an effective epimorphism at the cone point. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-- In any quasicategory with pullbacks, `θ ⊤ = ⊤`: pulling the largest subobject back to each
summand gives the largest subobject. -/
example {C : SSet.{0}} [C.Quasicategory] (hp : IsCartesianFibration (arrowEndpoint C 1))
    {A : Type} (d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{0}) ⟶ C) :
    InfinitySubobject.pullbackSummands hp d ⊤ = ⊤ :=
  funext fun _ ↦ InfinitySubobject.pullback_top hp _

/-- Every diagram `N(A) ⋆ Δ⁰ ⟶ Δ[0]` is a coproduct diagram. -/
private theorem isCoproductDiagram_point {A : Type}
    (d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{0}) ⟶ Δ[0]) : IsCoproductDiagram d :=
  isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ d

/-- Remark 6.2.3.9 in `Δ[0]`, for a coproduct of two objects: a monomorphism into the coproduct
is the coproduct of monomorphisms into the summands. -/
example (d : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0])
    (m : InfinityMonoOver (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))) :
    ∃ β : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶
        (ihom (Δ[1] : SSet.{0})).obj Δ[0],
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint Δ[0] 1 = d ∧
        (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ β))).edge = m.hom.edge ∧
        IsColimitDiagram (β ≫ arrowEndpoint Δ[0] 0) ∧
        ∀ k, IsMonomorphism (arrowVertexEdge ((simplicialJoinInl _ Δ[0] ≫ β).app (op ⦋0⦌) k)) :=
  exists_isCartesianTransformation_of_isMonomorphism (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (isCoproductDiagram_point d) m

/-- Remark 6.2.3.9 in `Δ[0]`, for a coproduct of two objects: `θ` is an order embedding. -/
example (d : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0])
    (S S' : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))) :
    InfinitySubobject.pullbackSummandsEmbedding (hasUniversalColimitsOfShape_point _)
        exists_isInfinityColimit_point (isCoproductDiagram_point d) S ≤
      InfinitySubobject.pullbackSummandsEmbedding (hasUniversalColimitsOfShape_point _)
        exists_isInfinityColimit_point (isCoproductDiagram_point d) S' ↔ S ≤ S' :=
  OrderEmbedding.le_iff_le _

/-- Any two vertices of `Δ[0]` are equal. -/
private theorem point_eq (x y : (Δ[0] : SSet.{0}) _⦋0⦌) : x = y :=
  stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- Corollary 6.2.3.11 in `Δ[0]`, as printed, for coproducts of two objects: the summands are
joined by equivalences, so the induced map of coproducts exists and is an effective
epimorphism. -/
example (dX dY : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    ∃ φ : SSet.Edge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ dX))
      (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ dY)), IsEffectiveEpimorphism φ :=
  (exists_coproductMap_isEffectiveEpimorphism (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (isCoproductDiagram_point dX) (isCoproductDiagram_point dY)
    (fun _ ↦ (SSet.Edge.id _).ofEq rfl (point_eq _ _))
    fun _ ↦ isEffectiveEpimorphism_of_isIso _ (isIso_homMk_point _)).imp fun _ h ↦ h.2

/-- In `Δ[0]`, every family indexed by `Bool` has a coproduct diagram with those summands. -/
example (X : Bool → (Δ[0] : SSet.{0}) _⦋0⦌) :
    ∃ d : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0],
      simplicialJoinInl _ Δ[0] ≫ d = discreteDiagram X ∧ IsCoproductDiagram d ∧
      ∀ a, (simplicialJoinInl _ Δ[0] ≫ d).app _ (SSet.yonedaEquiv (discreteNerveVertex Bool a)) =
        X a :=
  exists_isCoproductDiagram exists_isInfinityColimit_point X

/-- Corollary 6.2.3.11 in `Δ[0]`, in the homotopy-category form, for a coproduct of two objects:
the identity of the coproduct restricts on each summand to the inclusion after the identity, an
effective epimorphism. -/
example (q : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    IsEffectiveEpimorphism (SSet.Edge.id (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ q))) :=
  isEffectiveEpimorphism_of_isCoproductDiagram (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (isCoproductDiagram_point q) _ _ (fun _ ↦ SSet.Edge.id _)
    (fun _ ↦ isEffectiveEpimorphism_id _)
    (fun _ ↦ SSet.HomotopyCategory.homMk (joinConeLeg q _)) fun _ ↦ by
      rw [SSet.HomotopyCategory.homMk_id, SSet.HomotopyCategory.homMk_id, Category.comp_id,
        Category.id_comp]

/-- Corollary 6.2.3.11 in `Δ[0]`, for a transformation onto a coproduct of two objects. -/
example (α : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶
    (ihom (Δ[1] : SSet.{0})).obj Δ[0]) :
    IsEffectiveEpimorphism
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ α))) :=
  isEffectiveEpimorphism_apex_of_isCoproductDiagram (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point α (isCoproductDiagram_point _)
    fun _ ↦ isEffectiveEpimorphism_of_isIso _ (isIso_homMk_point _)

end

end HigherToposTheory.Examples
