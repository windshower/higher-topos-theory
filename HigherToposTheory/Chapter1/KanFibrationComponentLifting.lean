module

public import LeanFormalizations.Quasicategories.SimplicialComponentCategory
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
# Vertex lifting in a specified component

The two 1-horns let a lift follow an edge in either direction while preserving
the component of the original lift. This gives vertex lifting in a specified
component over an arbitrary base and supplies the component comparison for
Bergner's equivalence-lifting condition.
-/

public section

open CategoryTheory Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- Lifting either endpoint of the prescribed edge retains its component in the source. -/
theorem liftEndpointInComponent {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (e : Y _⦋1⦌) (i j : Fin 2) (x : X _⦋0⦌) (h : p.app (op ⦋0⦌) x = Y.δ i e) :
    ∃ y : X _⦋0⦌, p.app (op ⦋0⦌) y = Y.δ j e ∧ π₀.mk y = π₀.mk x := by
  let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  let b : (Δ[1] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm e
  have face {Z : SSet.{u}} (k : Fin 2) (t : (Δ[1] : SSet.{u}) ⟶ Z) :
      SSet.yonedaEquiv (stdSimplex.δ k ≫ t) = Z.δ k (SSet.yonedaEquiv t) := by
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ k) ≫ t) = _
    exact (SSet.yonedaEquiv_naturality _ _).symm
  let sq : CommSq a (stdSimplex.δ i) p b := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, face]
    simpa only [a, b, Equiv.apply_symm_apply] using h⟩
  have hi : anodyneExtensions (stdSimplex.δ.{u} i) := by
    fin_cases i
    · exact rightAnodyneExtensions_le_anodyneExtensions _ rightAnodyneExtensions_terminalEndpoint
    · exact leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_initialEndpoint
  have hl := hi p (HomotopicalAlgebra.mem_fibrations p)
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  let z := SSet.yonedaEquiv l.l
  refine ⟨X.δ j z, ?_, ?_⟩
  · rw [← face j, ← SSet.yonedaEquiv_comp, Category.assoc, l.fac_right, face]
    exact congrArg (Y.δ j) (Equiv.apply_symm_apply _ _)
  have hx : X.δ i z = x := by
    rw [← face i, l.fac_left]
    exact Equiv.apply_symm_apply _ _
  have hclass := π₀.sound (Edge.mk' z)
  rw [← hx]
  fin_cases i <;> fin_cases j
  · rfl
  · exact hclass
  · exact hclass.symm
  · rfl

/-- A Kan fibration lifts a prescribed vertex in any specified source component over its class. -/
theorem liftVertexInComponent {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (x : π₀ X) {y : Y _⦋0⦌} (h : mapπ₀ p x = π₀.mk y) :
    ∃ v : X _⦋0⦌, p.app (op ⦋0⦌) v = y ∧ π₀.mk v = x := by
  let inImage : π₀ Y → Prop := π₀.lift
    (fun y ↦ ∃ z, p.app (op ⦋0⦌) z = y ∧ π₀.mk z = x) (by
      intro a b e
      apply propext
      constructor
      · rintro ⟨z, hz, hzx⟩
        obtain ⟨v, hv, hvz⟩ := liftEndpointInComponent p e.edge 1 0 z (hz.trans e.src_eq.symm)
        exact ⟨v, hv.trans e.tgt_eq, hvz.trans hzx⟩
      · rintro ⟨z, hz, hzx⟩
        obtain ⟨v, hv, hvz⟩ := liftEndpointInComponent p e.edge 0 1 z (hz.trans e.tgt_eq.symm)
        exact ⟨v, hv.trans e.src_eq, hvz.trans hzx⟩)
  have hm : inImage (mapπ₀ p x) := by
    obtain ⟨z, rfl⟩ := π₀.mk_surjective x
    rw [mapπ₀_mk]
    exact ⟨z, rfl, rfl⟩
  rw [h] at hm
  exact hm

end HigherToposTheory
