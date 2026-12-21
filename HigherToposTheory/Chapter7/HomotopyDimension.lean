module

public import HigherToposTheory.Chapter6.SliceConnectivity
public import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Homotopy dimension and the trivial ∞-topos

[HTT Definition 7.2.1.1 and Example 7.2.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=735),
April 9, 2017, printed p. 717. The dimension predicate uses the original section
test at a supplied final vertex. Universality of empty colimits gives strict
initiality for the characterization of dimension at most −1.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.SimplicialMap
open LeanFormalizations.Quasicategories (IsFinal IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Homotopy dimension at most `n` at a chosen final vertex `t` (HTT 7.2.1.1).
An object is tested by its actual connective arrow into `t`. -/
@[expose] def HasHomotopyDimensionLE (C : SSet.{u}) (t : C _⦋0⦌) (n : WithBot ℕ) : Prop :=
  ∀ (x : C _⦋0⦌) (f : Edge x t),
    IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f → Nonempty (Edge t x)

/-- Finite homotopy dimension means that there is a nonnegative bound. -/
@[expose] def HasFiniteHomotopyDimension (C : SSet.{u}) (t : C _⦋0⦌) : Prop :=
  ∃ n : ℕ, HasHomotopyDimensionLE C t n

/-- Every edge has connectivity at least −1. -/
theorem isNConnective_bot {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    IsNConnective ⊥ f := by
  simp [IsNConnective]

/-- At degree −1 every object must admit an actual section from the final vertex. -/
theorem hasHomotopyDimensionLE_bot_iff {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    HasHomotopyDimensionLE C t ⊥ ↔ ∀ x : C _⦋0⦌, Nonempty (Edge t x) := by
  constructor
  · intro h x
    obtain ⟨g, hSource, hTarget⟩ := IsFinal.exists_hom ht x
    let f := Edge.mk g hSource hTarget
    exact h x f (isNConnective_bot f)
  · intro h x _ _
    exact h x

private theorem collapse_categoricalEquivalences_of_allInitial {C : SSet.{u}} {i : C _⦋0⦌}
    (h : ∀ x : C _⦋0⦌, IsInitial C x) :
    categoricalEquivalences (stdSimplex.isTerminalObj₀.from C) := by
  have hFinal (x : C.op _⦋0⦌) : IsFinal C.op x := by
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    exact (isInitial_iff_isFinal_op x).1 (h x)
  have hTop : fullSubcategory C.op (stronglyFinal C.op) = ⊤ := by
    apply top_unique
    intro d x _
    exact (mem_fullSubcategory_obj _ _).2 fun v ↦
      (stronglyFinal_iff_isFinal _).2 (hFinal (C.op.map v.op x))
  let e := Subcomplex.eqToIso hTop ≪≫ Subcomplex.topIso C.op
  have hTriv := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm i),
      (stronglyFinal_iff_isFinal _).2 (hFinal _)⟩).2
  let terminalOp := SSet.opFunctor.map (terminal.from C)
  let tOp := Limits.IsTerminal.isTerminalObj SSet.opEquivalence.{u}.functor _
    (terminalIsTerminal (C := SSet.{u}))
  let arr : Arrow.mk (terminal.from (fullSubcategory C.op (stronglyFinal C.op) : SSet.{u})) ≅
      Arrow.mk terminalOp :=
    Arrow.isoMk e (terminalIsTerminal.uniqueUpToIso tOp) (tOp.hom_ext _ _)
  have hTrivOp := (trivialKanFibrations.arrow_mk_iso_iff arr).1 hTriv
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTrivOp
  have hc := categoricalEquivalence_of_rlp_monomorphisms
    ((LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff (terminal.from C)).1 hTrivOp)
  let ePoint := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  have hEq : terminal.from C ≫ ePoint.hom = stdSimplex.isTerminalObj₀.from C :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hEq]
  exact categoricalEquivalences.comp_mem _ _ hc (categoricalEquivalences.of_isIso _)

/-- A categorical equivalence to the standard point gives a section from the
final vertex to each object. -/
theorem hasHomotopyDimensionLE_bot_of_isCategoricalEquivalence {C : SSet.{u}}
    [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t)
    (h : IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from C)) :
    HasHomotopyDimensionLE C t ⊥ := by
  apply (hasHomotopyDimensionLE_bot_iff ht).2
  intro x
  let p := stdSimplex.isTerminalObj₀.from C
  let F := mapHomotopyCategory p
  have : F.IsEquivalence := h.isEquivalence_mapHomotopyCategory
  have hVertex : p.app (op ⦋0⦌) t = p.app (op ⦋0⦌) x :=
    stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  let g : F.obj (SSet.HomotopyCategory.mk t) ⟶ F.obj (SSet.HomotopyCategory.mk x) :=
    eqToHom (congrArg SSet.HomotopyCategory.mk hVertex)
  obtain ⟨f, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (F.preimage g)
  exact ⟨f⟩

/-- **HTT Example 7.2.1.2.** In an ∞-topos, homotopy dimension at most −1 is
equivalent to the canonical map to the trivial ∞-category being a categorical
equivalence. The proof needs only an initial and a final vertex and universality
of empty colimits. -/
theorem hasHomotopyDimensionLE_bot_iff_isCategoricalEquivalence {C : SSet.{u}}
    [C.Quasicategory] (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    {i t : C _⦋0⦌} (hi : IsInitial C i) (ht : IsFinal C t) :
    HasHomotopyDimensionLE C t ⊥ ↔
      IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from C) := by
  refine ⟨fun h ↦ ?_, hasHomotopyDimensionLE_bot_of_isCategoricalEquivalence ht⟩
  have hSections := (hasHomotopyDimensionLE_bot_iff ht).1 h
  have allInitial (x : C _⦋0⦌) : IsInitial C x := by
    obtain ⟨e, hSource, hTarget⟩ := IsFinal.exists_hom ht x
    let toInitial := (Edge.mk e hSource hTarget).comp (hSections i).some
    let f := SSet.yonedaEquiv.symm toInitial.edge
    have hSrc : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
      rw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
        ← stdSimplex.δ_one_eq_const, CosimplicialObject.δ, SSet.yonedaEquiv_map]
      dsimp only [f]
      rw [yonedaEquiv_symm_app_objEquiv_symm]
      exact toInitial.src_eq
    have hTgt : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = i := by
      rw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)),
        ← stdSimplex.δ_zero_eq_const, CosimplicialObject.δ, SSet.yonedaEquiv_map]
      dsimp only [f]
      rw [yonedaEquiv_symm_app_objEquiv_symm]
      exact toInitial.tgt_eq
    rw [← hSrc]
    exact isInitial_of_edge_to_isInitial hUniv f (hTgt.symm ▸ hi)
  exact (isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (collapse_categoricalEquivalences_of_allInitial (i := i) allInitial)

end HigherToposTheory
