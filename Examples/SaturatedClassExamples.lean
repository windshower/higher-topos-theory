module

import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.SaturatedClassExamples
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.RightFibrationEdgeFiberTransport
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.Data.Fintype.Order

/-!
# Two proper saturated classes

* In `Δ[2]`, inverting the edge `0 → 1` gives a strongly saturated class. It is saturated,
  contains the nonequivalence `0 → 1` and omits `1 → 2`.
* In `Δ[1] ⊗ Δ[1]`, the coCartesian edges of the first projection are the left class of a
  factorization system. They form a saturated class which contains a nonequivalence and omits
  the edge `(1, 0) → (1, 1)`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial

namespace HigherToposTheory.Examples.SaturatedClassExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})

/-- The nerve of a finite lattice admits small colimits. -/
private theorem admitsSmallColimits {P : Type} [Fintype P] [Lattice P] [BoundedOrder P]
    {C : SSet.{0}} [C.Quasicategory] (e : C ≅ nerve P) :
    PresheafAmbient.AdmitsSmallColimits.{0, 0} C := by
  intro K _ p
  have hP : HasSmallColimits (nerve P) := hasSmallColimits_nerve_iff.2 fun s ↦
    let := Fintype.toCompleteLattice P
    ⟨sSup s, isLUB_sSup s⟩
  obtain ⟨q, hq, hColim⟩ := hP K (p ≫ e.hom)
  refine ⟨q ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) q).2 hColim⟩
  change simplicialJoinInl K Δ[0] ≫ q ≫ e.inv = p
  rw [← Category.assoc, hq, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- A map into a simplicial set without vertices is an isomorphism. -/
private theorem isIso_of_isEmpty_zero {X Y : SSet.{0}} (m : X ⟶ Y) (hY : IsEmpty (Y _⦋0⦌)) :
    IsIso m := by
  have hX : IsEmpty (X _⦋0⦌) := ⟨fun x ↦ hY.false (m.app _ x)⟩
  exact isIso_of_isInitial (nonempty_isInitial_iff_isEmpty.2 hX).some
    (nonempty_isInitial_iff_isEmpty.2 hY).some m

/-! ### Inverting the first edge of a triangle -/

section Triangle

private abbrev T := (Δ[2] : SSet.{0})
private local instance : T.Quasicategory := quasicategory_stdSimplex 2

private abbrev vertex (i : Fin 3) : T _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The edge `0 → 1`. -/
private abbrev first : I ⟶ T := stdSimplex.δ 2
/-- The edge `1 → 2`. -/
private abbrev second : I ⟶ T := stdSimplex.δ 0

private abbrev sliceProjection (z : T _⦋0⦌) :=
  leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z)

private theorem fiber_eq (z : T _⦋0⦌) {f : I ⟶ T} {i : Fin 2} {a : Fin 3}
    (h : stdSimplex.δ i ≫ f = SSet.const (vertex a)) :
    pullback (sliceProjection z) (stdSimplex.δ i ≫ f) =
      LeanFormalizations.Quasicategories.rightMappingSpace (vertex a) z :=
  congrArg (fun t : (Δ[0] : SSet.{0}) ⟶ T ↦ pullback (sliceProjection z) t) h

/-- Precomposition with an edge `a → b` into `c` is invertible exactly when `a ≤ c` implies
`b ≤ c`. Each mapping space is empty or a point. -/
private theorem isIso_precomposition_iff {f : I ⟶ T} {a b : Fin 3} (c : Fin 3) (hab : a ≤ b)
    (hs : stdSimplex.δ 1 ≫ f = SSet.const (vertex a))
    (ht : stdSimplex.δ 0 ≫ f = SSet.const (vertex b)) :
    IsIso (nativePrecomposition (vertex c) f) ↔ (a ≤ c → b ≤ c) := by
  let p := sliceProjection (vertex c)
  let hp := rightFibrations_leftJoinExtensionsProjection (SSet.const (X := Δ[0]) (vertex c))
  obtain ⟨s, h, -⟩ := exists_rightFibrationEdgeFiberTransportHomotopy p hp f
  rw [nativePrecomposition, reverseEdgeTransport_eq_of_terminalSection p hp f s h]
  let m := s ≫ edgeSectionEvaluation p f 1
  let A := rightVertexFiber p hp (stdSimplex.δ 0 ≫ f)
  let B := rightVertexFiber p hp (stdSimplex.δ 1 ≫ f)
  constructor
  · intro hi hac
    obtain ⟨g, -, -⟩ := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 hi
    obtain ⟨x⟩ := (nonempty_rightMappingSpace_stdSimplex_vertices_iff.{0} a c).2 hac
    exact (nonempty_rightMappingSpace_stdSimplex_vertices_iff.{0} b c).1
      ⟨(eqToHom (fiber_eq _ hs).symm ≫ g ≫ eqToHom (fiber_eq _ ht)).app (op ⦋0⦌) x⟩
  · intro h
    have hm : IsIso m := by
      by_cases hbc : b ≤ c
      · exact isIso_of_isTerminal
          ((isTerminal_rightMappingSpace_stdSimplex.{0} hbc).ofIso (eqToIso (fiber_eq _ ht).symm))
          ((isTerminal_rightMappingSpace_stdSimplex.{0} (hab.trans hbc)).ofIso
            (eqToIso (fiber_eq _ hs).symm)) _
      · have hB : IsEmpty ((pullback p (stdSimplex.δ 1 ≫ f)) _⦋0⦌) := ⟨fun x ↦ hbc <| h <|
          (nonempty_rightMappingSpace_stdSimplex_vertices_iff.{0} a c).1
            ⟨(eqToHom (fiber_eq _ hs)).app (op ⦋0⦌) x⟩⟩
        exact isIso_of_isEmpty_zero m hB
    exact @isIso_kanHomotopyClass_of_isIso A B m hm

private theorem first_ends : stdSimplex.δ 1 ≫ first = SSet.const (vertex 0) ∧
    stdSimplex.δ 0 ≫ first = SSet.const (vertex 1) := by
  constructor <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
    intro i <;> fin_cases i <;> rfl

private theorem second_ends : stdSimplex.δ 1 ≫ second = SSet.const (vertex 1) ∧
    stdSimplex.δ 0 ≫ second = SSet.const (vertex 2) := by
  constructor <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
    intro i <;> fin_cases i <;> rfl

/-- The arrows inverted together with `0 → 1` form a saturated class in the quasicategory
`Δ[2]`. It contains `0 → 1`, which is not an equivalence, and it does not contain `1 → 2`. -/
example :
    let W : Set (I ⟶ T) := {f | IsLocalEquivalence {first} f}
    IsSaturated.{0, 0} W ∧ first ∈ W ∧ ¬ IsEquivalenceEdge first ∧ second ∉ W := by
  intro W
  have hC : PresheafAmbient.AdmitsSmallColimits.{0, 0} T :=
    admitsSmallColimits (stdSimplex.isoNerve.{0} 2)
  have hInit := hasInitialObject_of_admitsSmallColimits hC
  have hW (S : Set (I ⟶ T)) : IsStronglySaturated.{0, 0} {f | IsLocalEquivalence S f} :=
    isStronglySaturated_isLocalEquivalence (fun K hK p ↦ let := hK; hC p) S
  refine ⟨(hW {first}).isSaturated hInit, ?_, ?_, ?_⟩
  · exact (isLocalEquivalence_iff_nativePrecomposition _ _).2 fun _ h ↦ h first rfl
  · intro h
    have h₀ := (isLocalEquivalence_iff_nativePrecomposition ∅ first).1
      ((hW ∅).mem_of_isEquivalenceEdge hInit h) (vertex 0) (fun _ hg ↦ hg.elim)
    exact absurd ((isIso_precomposition_iff 0 (by decide) first_ends.1 first_ends.2).1 h₀ le_rfl)
      (by decide)
  · intro h
    have h₁ := (isLocalEquivalence_iff_nativePrecomposition {first} second).1 h (vertex 1) (by
      rintro _ rfl
      exact (isIso_precomposition_iff 1 (by decide) first_ends.1 first_ends.2).2 fun _ ↦ le_rfl)
    exact absurd ((isIso_precomposition_iff 1 (by decide) second_ends.1 second_ends.2).1 h₁ le_rfl)
      (by decide)

end Triangle

/-! ### CoCartesian edges in a square -/

section Square

private abbrev Q := I ⊗ I
private abbrev p : Q ⟶ I := fst I I

private local instance : I.Quasicategory := quasicategory_stdSimplex 1
private local instance : Q.Quasicategory := quasicategory_tensorSquare I

private theorem projection_isPullback :
    IsPullback (snd I I) p (terminal.from I) (terminal.from I) :=
  (IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct I I) terminalIsTerminal).flip

private theorem projection_isCocartesianFibration : HigherToposTheory.IsCocartesianFibration p :=
  (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback projection_isPullback
      (cocartesianFibrations_of_isTerminal _ terminalIsTerminal))

/-- The edge `(0, 0) → (1, 0)`. -/
private def across : I ⟶ Q := lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
/-- The edge `(1, 0) → (1, 1)`. -/
private def along : I ⟶ Q := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 I)

private theorem across_isCocartesianEdge : HigherToposTheory.IsCocartesianEdge p across := by
  apply (isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback projection_isPullback
  rw [across, lift_snd]
  let q : I ⟶ (⊤_ SSet.{0}) := terminal.from I
  let : InnerFibration q := (quasicategory_iff_innerFibration I).1 inferInstance
  let : Quasicategory (⊤_ SSet.{0}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const q (stdSimplex.obj₀Equiv.symm 0)

private abbrev P := ULift.{0} (Fin 2 × Fin 2)

/-- The arrow of the square poset given by an inequality of pairs. -/
private def arrow {a b : Fin 2 × Fin 2} (hab : a ≤ b) : (ULift.up a : P) ⟶ ULift.up b := homOfLE hab

/-- In a poset, orthogonality of an arrow with itself forces its target below its source. -/
private theorem le_of_isOrthogonal_self {k : I ⟶ Q} {a b : Fin 2 × Fin 2} (hab : a ≤ b)
    (hk : k ≫ (prodStdSimplex.isoNerve.{0} 1 1).hom = nerveEdge (arrow hab))
    (h : IsOrthogonal k k) : b ≤ a := by
  have h' := (isOrthogonal_iff_of_iso (prodStdSimplex.isoNerve.{0} 1 1)).2 h
  rw [hk] at h'
  have hl := hasLiftingProperty_of_isOrthogonal_nerve h'
  have sq : CommSq (𝟙 _) (arrow hab) (arrow hab) (𝟙 _) := ⟨Subsingleton.elim _ _⟩
  obtain ⟨⟨l⟩⟩ := hl.sq_hasLift sq
  exact leOfHom l.l

private theorem across_nerve : across ≫ (prodStdSimplex.isoNerve.{0} 1 1).hom =
    nerveEdge (arrow (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)) := by
  apply SSet.yonedaEquiv.injective
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

private theorem along_nerve : along ≫ (prodStdSimplex.isoNerve.{0} 1 1).hom =
    nerveEdge (arrow (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide)) := by
  apply SSet.yonedaEquiv.injective
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

/-- The coCartesian edges of the first projection of a square form a saturated class. It
contains `(0, 0) → (1, 0)`, which is not an equivalence, and it does not contain
`(1, 0) → (1, 1)`. -/
example :
    let L : Set (I ⟶ Q) := Set.ofPred (HigherToposTheory.IsCocartesianEdge p)
    IsSaturated.{0, 0} L ∧ across ∈ L ∧ ¬ IsEquivalenceEdge across ∧ along ∉ L := by
  intro L
  have F := projection_isCocartesianFibration.factorizationSystem
  refine ⟨F.isSaturated_left (admitsSmallColimits (prodStdSimplex.isoNerve.{0} 1 1)),
    across_isCocartesianEdge, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact absurd (le_of_isOrthogonal_self _ across_nerve
      (isOrthogonal_of_isEquivalenceEdge_left h)) (by decide)
  · refine absurd (le_of_isOrthogonal_self _ along_nerve (F.orthogonal h ?_)) (by decide)
    change IsEquivalenceEdge (along ≫ p)
    rw [along, lift_fst]
    exact isEquivalenceEdge_const _

end Square

end

end HigherToposTheory.Examples.SaturatedClassExamples
