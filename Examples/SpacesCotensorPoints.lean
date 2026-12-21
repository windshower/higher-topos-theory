module

import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter5.SpacesCotensorPoints
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Free loops in a space with two elements in its fundamental group

Let `Y` be the nerve of the group `ℤ/2`, and let `a` be the limit in `spaces` of the constant
diagram with value `Y` on the circle `∂Δ[2]`. We give two points of `a` in different path components
which have the same image under every leg of the limit cone. One corresponds to a constant map
`∂Δ[2] ⟶ Y`. The other corresponds to the map `loop` which is the generator of `ℤ/2` on the edge
from `0` to `2` and trivial on the other two edges, and which does not extend to `Δ[2]`.

So the components of the limit are not determined by the components of the values of the diagram.
-/

open CategoryTheory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace SpacesCotensorPointsExample

/-- The group `ℤ/2` as a category with one object. -/
abbrev G := SingleObj (Multiplicative (ZMod 2))

/-- The loop is nontrivial on the edge from `0` to `2`. -/
def weight (i j : Fin 3) : ZMod 2 := if i = 0 ∧ j = 2 then 1 else 0

theorem weight_self (i : Fin 3) : weight i i = 0 := by
  revert i
  decide

theorem weight_add : ∀ i j k : Fin 3, i ≤ j → j ≤ k → ¬ (i = 0 ∧ j = 1 ∧ k = 2) →
    weight i k = weight j k + weight i j := by
  decide

/-- The value of the loop on a simplex of `Δ[2]` which misses a vertex. -/
def loopChain {n : ℕ} (s : Fin (n + 1) →o Fin 3) (hs : ¬ Function.Surjective s) :
    ComposableArrows G n where
  obj _ := SingleObj.star _
  map {i j} _ := (Multiplicative.ofAdd (weight (s i) (s j)) : Multiplicative (ZMod 2))
  map_id i := congrArg Multiplicative.ofAdd (weight_self (s i))
  map_comp {i j k} f g := by
    refine congrArg Multiplicative.ofAdd
      (weight_add _ _ _ (s.monotone (leOfHom f)) (s.monotone (leOfHom g)) fun h ↦ hs fun l ↦ ?_)
    fin_cases l
    · exact ⟨i, h.1⟩
    · exact ⟨j, h.2.1⟩
    · exact ⟨k, h.2.2⟩

/-- The loop in the nerve of `ℤ/2`. -/
def loop : (∂Δ[2] : SSet.{0}) ⟶ nerve G where
  app _ := ↾fun s ↦ loopChain (stdSimplex.asOrderHom s.1) s.2
  naturality _ _ _ := rfl

theorem loop_not_extends (h : Δ[2] ⟶ nerve G) : (boundary 2).ι ≫ h ≠ loop := by
  intro hh
  let F : ComposableArrows G 2 := yonedaEquiv h
  -- The arrows of `F` are the values of the loop on the edges of the boundary.
  have key (α : ⦋1⦌ ⟶ ⦋2⦌) (hα : ¬ Function.Surjective α.toOrderHom) :
      (nerve G).map α.op F = loopChain α.toOrderHom hα := by
    let s : (∂Δ[2] : SSet.{0}) _⦋1⦌ := ⟨stdSimplex.objEquiv.symm α, hα⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app hh (op ⦋1⦌)) s)
    refine (yonedaEquiv_naturality α h).trans ((yonedaEquiv_comp _ _).trans ?_)
    refine congrArg (h.app (op ⦋1⦌)) (stdSimplex.ext _ _ fun i ↦ ?_)
    rfl
  let value (c : ComposableArrows G 1) : Multiplicative (ZMod 2) := c.map (homOfLE (Fin.zero_le 1))
  have h₂ : F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = Multiplicative.ofAdd (0 : ZMod 2) :=
    congrArg value (key (SimplexCategory.δ 2) (by decide))
  have h₀ : F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = Multiplicative.ofAdd (0 : ZMod 2) :=
    congrArg value (key (SimplexCategory.δ 0) (by decide))
  have h₁ : F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
    congrArg value (key (SimplexCategory.δ 1) (by decide))
  have h := F.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))
  rw [h₂, h₀] at h
  have h' : Multiplicative.ofAdd (1 : ZMod 2) =
      Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd (0 : ZMod 2) := h₁.symm.trans h
  exact absurd h' (by decide)

instance : (nerve G).KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid _).2 ⟨inferInstance, ⟨fun f ↦ ?_⟩⟩
  let E : (nerve G).HomotopyCategory ≌ G :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of G))
  have : IsIso (E.functor.map f) := inferInstance
  exact isIso_of_fully_faithful E.functor f

/-- The nerve of `ℤ/2`, as a space. -/
abbrev Y : KanCat.{0} := KanCat.of (nerve G)

/-- There are two path components of the limit of the constant diagram with value `Y` on the circle,
which have the same image under all legs of the cone. The first has the class of the loop, and the
second has the class of a constant map. -/
example : ∃ (a : spaces.{0} _⦋0⦌) (q : simplicialLeftCone (∂Δ[2] : SSet.{1}) ⟶ spaces.{0})
    (ha : simplicialLeftConePoint.app _ ≫ q = SSet.const a)
    (hy : simplicialLeftConeDiagram.app _ ≫ q = SSet.const (spaces.ofKan Y)),
    IsLimitDiagram q ∧ ∃ c c' : π₀ (spaces.vertexEquiv a).obj, c ≠ c' ∧
      conePointClass (boundaryULiftIso 2) q ha hy c = simplicialMapClass loop ∧
      (∃ y : (nerve G) _⦋0⦌,
        conePointClass (boundaryULiftIso 2) q ha hy c' = simplicialMapClass (SSet.const y)) ∧
      ∀ (s : (∂Δ[2] : SSet.{0}) _⦋0⦌) (e : Edge a (spaces.ofKan Y)),
        SSet.yonedaEquiv.symm e.edge =
          simplicialLeftConeLeg ((boundaryULiftIso 2).hom.app (op ⦋0⦌) (ULift.up s)) ≫ q →
        mapπ₀ (spacesHom e).hom c = mapπ₀ (spacesHom e).hom c' := by
  obtain ⟨q, hy, ha, hq⟩ := exists_limitDiagram_spaces
    (SSet.const (spaces.ofKan Y) : (∂Δ[2] : SSet.{1}) ⟶ spaces.{0})
  let y : (nerve G) _⦋0⦌ := nerveEquiv.symm (SingleObj.star _)
  have hb := conePointClass_bijective (boundaryULiftIso 2) q ha hy hq
  obtain ⟨c, hc⟩ := hb.2 (simplicialMapClass loop)
  obtain ⟨c', hc'⟩ := hb.2 (simplicialMapClass (SSet.const y))
  refine ⟨_, q, ha, hy, hq, c, c', ?_, hc, ⟨y, hc'⟩, fun s e he ↦ ?_⟩
  · rintro rfl
    obtain ⟨h, hh⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const loop).2
      ⟨y, hc.symm.trans hc'⟩
    exact loop_not_extends h hh
  · rw [← mapπ₀_eval_conePointClass (boundaryULiftIso 2) q ha hy s e he, hc,
      ← mapπ₀_eval_conePointClass (boundaryULiftIso 2) q ha hy s e he, hc']
    -- The space `Y` has one vertex.
    have h : loop.app (op ⦋0⦌) s = y :=
      nerveEquiv.injective (Subsingleton.elim (α := PUnit) _ _)
    have h' : (SSet.const y : (∂Δ[2] : SSet.{0}) ⟶ nerve G).app (op ⦋0⦌) s = y :=
      nerveEquiv.injective (Subsingleton.elim (α := PUnit) _ _)
    exact (mapπ₀_eval_simplicialMapClass loop s).trans ((congrArg π₀.mk (h.trans h'.symm)).trans
      (mapπ₀_eval_simplicialMapClass (SSet.const y) s).symm)

end SpacesCotensorPointsExample
