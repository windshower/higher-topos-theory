module

public import HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.Localizations
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
public import HigherToposTheory.Chapter5.SquareExtensionSpace
import all HigherToposTheory.Chapter5.SquareExtensionSpace
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import all LeanFormalizations.Quasicategories.CocartesianSectionEvaluation
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# The factorization-system restriction

[HTT Proposition 5.2.8.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=391),
April 2017, printed pp. 373–379.

The orthogonality part of the converse goes through
`isOrthogonal_of_contractible_squareExtensionFiber`, the direction of
[HTT Remark 5.2.8.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=388) from contractible
spaces of fillers to orthogonality. `Chapter5/OrthogonalityFillerSpaces` proves the other
direction.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SimplexCategory SSet LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option quotPrecheck false
local notation "I" => (Δ[1] : SSet)
local notation "T" => (Δ[2] : SSet)
local notation "W" => (I ⊗ I)
local notation:arg "FunSpace" A:arg C:arg => (ihom A).obj C
local notation:arg "Edges" C:arg => Set (I ⟶ C)

local notation:arg "face" i:arg => stdSimplex.δ (i : Fin 3)

private theorem vertexEquiv_pre {A B C : SSet.{u}} (i : A ⟶ B)
    (v : (FunSpace B C) _⦋0⦌) :
    (functionSpaceVertexEquiv A C).symm (((pre i).app C).app (op ⦋0⦌) v) =
      i ≫ (functionSpaceVertexEquiv B C).symm v := by
  apply (functionSpaceVertexEquiv A C).injective
  rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]

/-- The object predicate selecting triangles with left and right factors in the given classes. -/
@[expose] def factorizationTriangleObjects {C : SSet.{u}} (SL SR : Edges C) :
    ObjectProperty (FunSpace T C).HomotopyCategory := fun x ↦
  let σ := (functionSpaceVertexEquiv T C).symm (HomotopyCategory.objEquiv x)
  face 2 ≫ σ ∈ SL ∧ face 0 ≫ σ ∈ SR

/-- The full simplicial subcategory of the actual triangle diagram quasicategory. -/
abbrev factorizationTriangles {C : SSet.{u}} (SL SR : Edges C) :=
  fullSubcategory (FunSpace T C) (factorizationTriangleObjects SL SR)

/-- Restriction along the original long edge, parametrized by the coface `δ 1`. -/
@[expose] def factorizationLongEdge {C : SSet.{u}} (SL SR : Edges C) :
    (factorizationTriangles SL SR : SSet.{u}) ⟶ FunSpace I C :=
  (factorizationTriangles SL SR).ι ≫ (pre (face 1)).app C

/-- Stability under equivalence of edges, interpreted in the actual arrow quasicategory. -/
@[expose] def EdgeClassStableUnderEquivalence {C : SSet.{u}} (S : Edges C) : Prop :=
  ∀ ⦃f g : I ⟶ C⦄,
    Nonempty (HomotopyCategory.mk (arrowVertex f) ≅ HomotopyCategory.mk (arrowVertex g)) →
    f ∈ S → g ∈ S

@[simp] theorem factorizationTriangleObjects_mk {C : SSet.{u}} (SL SR : Edges C)
    (σ : T ⟶ C) :
    factorizationTriangleObjects SL SR (HomotopyCategory.mk (functionSpaceVertexEquiv T C σ)) ↔
      face 2 ≫ σ ∈ SL ∧ face 0 ≫ σ ∈ SR := by
  change (face 2 ≫ (functionSpaceVertexEquiv T C).symm (functionSpaceVertexEquiv T C σ) ∈ SL ∧
    face 0 ≫ (functionSpaceVertexEquiv T C).symm (functionSpaceVertexEquiv T C σ) ∈ SR) ↔ _
  rw [Equiv.symm_apply_apply]

local notation "squareLeft" => leftCylinderEndpoint 0 I
local notation "squareRight" => leftCylinderEndpoint 1 I
local notation "squareTop" => (SSet.ι₀ : I ⟶ W)
local notation "squareBottom" => (SSet.ι₁ : I ⟶ W)

open SimplicialSquareGluing

/-- The object predicate on squares whose top and right edges are factors and whose bottom
edge is an equivalence. -/
@[expose] def factorizationSquareObjects {C : SSet.{u}} (SL SR : Edges C) :
    ObjectProperty (FunSpace W C).HomotopyCategory := fun x ↦
  let σ := (functionSpaceVertexEquiv W C).symm (HomotopyCategory.objEquiv x)
  squareTop ≫ σ ∈ SL ∧ squareRight ≫ σ ∈ SR ∧ IsEquivalenceEdge (squareBottom ≫ σ)

/-- The full subcategory of partially degenerate factorization squares, allowing any
equivalence on the bottom edge. -/
abbrev factorizationSquares {C : SSet.{u}} (SL SR : Edges C) :=
  fullSubcategory (FunSpace W C) (factorizationSquareObjects SL SR)

/-- Restriction from a factorization square to its left vertical edge. -/
def factorizationSquareLeftEdge {C : SSet.{u}} (SL SR : Edges C) :
    (factorizationSquares SL SR : SSet.{u}) ⟶ FunSpace I C :=
  (factorizationSquares SL SR).ι ≫ (pre squareLeft).app C

private def collapseOrder : Fin 2 × Fin 2 →o Fin 3 where
  toFun x := if x.2 = 1 then 2 else x.1.castSucc
  monotone' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    exact (show ∀ a b c d : Fin 2, a ≤ c → b ≤ d →
      (if b = 1 then 2 else a.castSucc : Fin 3) ≤ (if d = 1 then 2 else c.castSucc) by decide)
      a b c d h.1 h.2

private def collapseSquare : (W : SSet.{u}) ⟶ T :=
  ordinalProductMap collapseOrder

private theorem squareTop_collapse : squareTop ≫ collapseSquare.{u} = face 2 := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem squareRight_collapse : squareRight ≫ collapseSquare.{u} = face 0 := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem squareLeft_collapse : squareLeft ≫ collapseSquare.{u} = face 1 := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem squareBottom_collapse :
    squareBottom ≫ collapseSquare.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem triangle10_collapse : triangle10.{u} ≫ collapseSquare.{u} = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

/-- The partially degenerate square associated to a factorization triangle.
Its bottom edge is the identity at the target of the triangle. -/
def factorizationTriangleToSquare {C : SSet.{u}} [C.Quasicategory] (SL SR : Edges C) :
    (factorizationTriangles SL SR : SSet.{u}) ⟶ factorizationSquares SL SR :=
  Subcomplex.lift ((factorizationTriangles SL SR).ι ≫ (pre collapseSquare).app C) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have h := (mem_fullSubcategory_obj_zero (factorizationTriangleObjects SL SR) v.val).1 v.property
    let σ := (functionSpaceVertexEquiv T C).symm v.val
    let τ := (functionSpaceVertexEquiv W C).symm
      (((pre collapseSquare).app C).app (op ⦋0⦌) v.val)
    change face 2 ≫ σ ∈ SL ∧ face 0 ≫ σ ∈ SR at h
    change squareTop ≫ τ ∈ SL ∧ squareRight ≫ τ ∈ SR ∧ IsEquivalenceEdge (squareBottom ≫ τ)
    have hτ : τ = collapseSquare ≫ σ := vertexEquiv_pre _ _
    rw [hτ, ← Category.assoc squareTop, ← Category.assoc squareRight,
      ← Category.assoc squareBottom, squareTop_collapse, squareRight_collapse,
      squareBottom_collapse, SSet.const_comp]
    exact ⟨h.1, h.2, isEquivalenceEdge_const _⟩)

/-- The original restriction factors literally through the partially degenerate square
and evaluation at its left edge. -/
theorem factorizationTriangleToSquare_comp_leftEdge {C : SSet.{u}} [C.Quasicategory]
    (SL SR : Edges C) :
    factorizationTriangleToSquare SL SR ≫ factorizationSquareLeftEdge SL SR =
      factorizationLongEdge SL SR := by
  rw [factorizationSquareLeftEdge, ← Category.assoc, factorizationTriangleToSquare,
    Subcomplex.lift_ι, Category.assoc, ← NatTrans.comp_app, ← pre_map, squareLeft_collapse]
  rfl

private theorem arrowVertex_eq_vertexEquiv {C : SSet.{u}} (f : I ⟶ C) :
    arrowVertex f = functionSpaceVertexEquiv I C f := by
  unfold arrowVertex functionSpaceVertexEquiv
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    curryHomEquiv'_apply, curry']
  congr 1

set_option maxHeartbeats 1000000 in
private theorem factorizationTriangleObjects_iso {C : SSet.{u}}
    {SL SR : Edges C} (hl : EdgeClassStableUnderEquivalence SL) (hr : EdgeClassStableUnderEquivalence SR)
    {v w : (FunSpace T C).HomotopyCategory} (e : v ≅ w)
    (hv : factorizationTriangleObjects SL SR v) : factorizationTriangleObjects SL SR w := by
  induction v using HomotopyCategory.rec with
  | mk v =>
    induction w using HomotopyCategory.rec with
    | mk w =>
      let τ := (functionSpaceVertexEquiv T C).symm v
      let σ := (functionSpaceVertexEquiv T C).symm w
      change face 2 ≫ τ ∈ SL ∧ face 0 ≫ τ ∈ SR at hv
      change face 2 ≫ σ ∈ SL ∧ face 0 ≫ σ ∈ SR
      have edgeIso (i : Fin 3) :
          HomotopyCategory.mk (arrowVertex (face i ≫ τ)) ≅
            HomotopyCategory.mk (arrowVertex (face i ≫ σ)) := by
        have preVertex (x : (FunSpace T C) _⦋0⦌) :
            ((pre (face i)).app C).app (op ⦋0⦌) x =
              arrowVertex (face i ≫ (functionSpaceVertexEquiv T C).symm x) := by
          rw [arrowVertex_eq_vertexEquiv, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
        have j := (mapHomotopyCategory ((pre (face i)).app C)).mapIso e
        change HomotopyCategory.mk (((pre (face i)).app C).app (op ⦋0⦌) v) ≅
          HomotopyCategory.mk (((pre (face i)).app C).app (op ⦋0⦌) w) at j
        rw [preVertex v, preVertex w] at j
        exact j
      exact ⟨hl ⟨edgeIso 2⟩ hv.1, hr ⟨edgeIso 0⟩ hv.2⟩

private theorem longEdge_surjective_exists_factorization {C : SSet.{u}} {SL SR : Edges C}
    (hp : Function.Surjective ((factorizationLongEdge SL SR).app (op ⦋0⦌)))
    (h : I ⟶ C) :
    ∃ σ : T ⟶ C, face 1 ≫ σ = h ∧ face 2 ≫ σ ∈ SL ∧ face 0 ≫ σ ∈ SR := by
  obtain ⟨v, hv⟩ := hp (functionSpaceVertexEquiv I C h)
  let σ := (functionSpaceVertexEquiv T C).symm v.val
  have hσ := (mem_fullSubcategory_obj_zero (factorizationTriangleObjects SL SR) v.val).1 v.property
  change (face 2 ≫ σ ∈ SL) ∧ (face 0 ≫ σ ∈ SR) at hσ
  change ((pre (face 1)).app C).app (op ⦋0⦌) v.val = _ at hv
  refine ⟨σ, ?_, hσ.1, hσ.2⟩
  rw [← vertexEquiv_pre, hv, Equiv.symm_apply_apply]

/-- Trivial Kan lifting on the original long edge gives a factorization of every original edge. -/
theorem exists_factorization_of_trivialKanFibrations_factorizationLongEdge {C : SSet.{u}}
    {SL SR : Edges C} (hp : trivialKanFibrations (factorizationLongEdge SL SR))
    (h : I ⟶ C) :
    ∃ σ : T ⟶ C, face 1 ≫ σ = h ∧ face 2 ≫ σ ∈ SL ∧ face 0 ≫ σ ∈ SR := by
  apply longEdge_surjective_exists_factorization _ h
  intro v
  let f := factorizationLongEdge SL SR
  have := (trivialKanFibrations_iff f).1 hp 0
  let iBot : IsInitial ((boundary 0 : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero.symm)
  let b := SSet.yonedaEquiv.symm v
  have sq : CommSq (iBot.to _) (boundary 0).ι f b := ⟨iBot.hom_ext _ _⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
  rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

private abbrev prism : SSet.{u} := T ⊗ I

private def prismChain : (Δ[3] : SSet.{u}) ⟶ prism :=
  lift (stdSimplex.σ (1 : Fin 3)) (stdSimplex.σ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2))

private def prismCollapse : prism.{u} ⟶ Δ[3] :=
  ordinalProductMap
    { toFun := fun x ↦ if x.2 = 0 then (if x.1 = 0 then 0 else 1)
        else (if x.1 = 2 then 3 else 2)
      monotone' := by
        rintro ⟨a, b⟩ ⟨c, d⟩ h
        exact (show ∀ a c : Fin 3, ∀ b d : Fin 2, a ≤ c → b ≤ d →
          (if b = 0 then (if a = 0 then 0 else 1) else (if a = 2 then 3 else 2) : Fin 4) ≤
            (if d = 0 then (if c = 0 then 0 else 1) else (if c = 2 then 3 else 2)) by decide)
          a c b d h.1 h.2 }

private theorem prismChain_collapse : prismChain.{u} ≫ prismCollapse = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem square_prismCollapse :
    (face 1 ▷ (I : SSet.{u})) ≫ prismCollapse =
      squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι := by
  apply SimplicialSquareGluing.isPushout.hom_ext
  · rw [triangle10_squareExtensionBoundaryIso]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  · rw [triangle01_squareExtensionBoundaryIso]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

private theorem leftPrism_collapse :
    (SSet.ι₀ : T ⟶ prism.{u}) ≫ prismCollapse =
      stdSimplex.σ (1 : Fin 2) ≫ squareTop ≫
        squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι := by
  rw [← square_prismCollapse]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem rightPrism_collapse :
    (SSet.ι₁ : T ⟶ prism.{u}) ≫ prismCollapse =
      stdSimplex.σ (0 : Fin 2) ≫ squareBottom ≫
        squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι := by
  rw [← square_prismCollapse]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private theorem degeneracy_one_edges {C : SSet.{u}} (f : I ⟶ C) :
    face 2 ≫ stdSimplex.σ (1 : Fin 2) ≫ f = f ∧
      face 0 ≫ stdSimplex.σ (1 : Fin 2) ≫ f = SSet.const (edgeTarget f) := by
  constructor
  · rw [← Category.assoc, show face 2 ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (I : SSet.{u}) from
      stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)), Category.id_comp]
  · have h : face 0 ≫ stdSimplex.σ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> (with_unfolding_all rfl)
    rw [← Category.assoc, h, SSet.const_comp]

private theorem degeneracy_zero_edges {C : SSet.{u}} (g : I ⟶ C) :
    face 2 ≫ stdSimplex.σ (0 : Fin 2) ≫ g = SSet.const (edgeSource g) ∧
      face 0 ≫ stdSimplex.σ (0 : Fin 2) ≫ g = g := by
  constructor
  · have h : face 2 ≫ stdSimplex.σ (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> (with_unfolding_all rfl)
    rw [← Category.assoc, h, SSet.const_comp]
  · rw [← Category.assoc, show face 0 ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (I : SSet.{u}) from
      stdSimplex.δ_comp_σ_self (i := (0 : Fin 2)), Category.id_comp]

private theorem categoricalFibrations_fullSubcategory {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    (hP : ∀ {v w}, (v ≅ w) → P v → P w) :
    categoricalFibrations (fullSubcategory C P).ι := by
  apply categoricalFibrations_of_quasicategoryIsofibrations
  rw [quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  refine ⟨innerFibration_fullSubcategory_ι P, ?_⟩
  intro a b hb he
  have hv : P (HomotopyCategory.mk (edgeSource b)) := by
    have j := congrArg SSet.yonedaEquiv hb
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const] at j
    change (SSet.yonedaEquiv a).val = edgeSource b at j
    rw [← j]
    exact (mem_fullSubcategory_obj_zero P _).1 (SSet.yonedaEquiv a).property
  obtain ⟨e⟩ := edgeIso_of_invStruct b he
  have hw := hP e hv
  have rangeB : Subcomplex.range b ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact hv
    · exact hw
  let l := Subcomplex.lift b rangeB
  have hl : l ≫ (fullSubcategory C P).ι = b := Subcomplex.lift_ι _ _
  refine ⟨l, (cancel_mono (fullSubcategory C P).ι).1 (by rw [Category.assoc, hl, hb]), hl, ?_⟩
  have hn : SimplicialMap.IsFullyFaithful (fullSubcategory C P).ι :=
    isFullyFaithful_fullSubcategory_ι P
  obtain ⟨ff⟩ := hn.ordinary
  let := ff.full
  let := ff.faithful
  apply (isIso_homMk_iff_nonempty_invStruct _).1
  have hl' := congrArg SSet.yonedaEquiv hl
  rw [SSet.yonedaEquiv_comp] at hl'
  have hi := (isIso_homMk_iff_nonempty_invStruct _).2 he
  have hm : IsIso ((mapHomotopyCategory (fullSubcategory C P).ι).map
      (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv l)))) := by
    change IsIso (HomotopyCategory.homMk
      ((Edge.mk' (SSet.yonedaEquiv l)).map (fullSubcategory C P).ι))
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv b))
      ((Edge.mk' (SSet.yonedaEquiv l)).map (fullSubcategory C P).ι) hl'.symm hi
  exact isIso_of_reflects_iso _ (mapHomotopyCategory (fullSubcategory C P).ι)

/-- Under stability of both classes under equivalence in the arrow quasicategory, the
original long-edge restriction is a categorical fibration. -/
theorem categoricalFibrations_factorizationLongEdge {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C} (hL : EdgeClassStableUnderEquivalence SL)
    (hR : EdgeClassStableUnderEquivalence SR) :
    categoricalFibrations (factorizationLongEdge SL SR) := by
  let : (FunSpace T C).Quasicategory := quasicategory_ihom T C
  apply categoricalFibrations.comp_mem
  · exact categoricalFibrations_fullSubcategory _ (fun e ↦ factorizationTriangleObjects_iso hL hR e)
  · exact categoricalFibrations_of_quasicategoryIsofibrations
      (quasicategoryIsofibrations_pre_of_mono (face 1) C)

/-! ## CoCartesian sections of the arrow localization -/

private def squareAsArrow {C : SSet.{u}} (σ : W ⟶ C) : I ⟶ FunSpace I C :=
  curry ((β_ I I).hom ≫ σ)

private theorem squareAsArrow_source {C : SSet.{u}} (σ : W ⟶ C) :
    edgeSource (squareAsArrow σ) = arrowVertex (squareLeft ≫ σ) := by
  dsimp only [squareAsArrow, edgeSource]
  rw [arrowVertex_eq_vertexEquiv, ← Equiv.symm_apply_eq, curry_vertex]
  rw [← Category.assoc, lift_braiding_hom]
  rfl

private theorem squareAsArrow_target {C : SSet.{u}} (σ : W ⟶ C) :
    edgeTarget (squareAsArrow σ) = arrowVertex (squareRight ≫ σ) := by
  dsimp only [squareAsArrow, edgeTarget]
  rw [arrowVertex_eq_vertexEquiv, ← Equiv.symm_apply_eq, curry_vertex]
  rw [← Category.assoc, lift_braiding_hom]
  rfl

private theorem squareAsArrow_endpoint_zero {C : SSet.{u}} (σ : W ⟶ C) :
    squareAsArrow σ ≫ arrowEndpoint C 0 = squareTop ≫ σ := by
  rw [squareAsArrow, curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint, lift_braiding_hom]
  rfl

private theorem squareAsArrow_endpoint_one {C : SSet.{u}} (σ : W ⟶ C) :
    squareAsArrow σ ≫ arrowEndpoint C 1 = squareBottom ≫ σ := by
  rw [squareAsArrow, curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint, lift_braiding_hom]
  rfl

/-- The square conditions are exactly the conditions for localization of its original
left vertical arrow into the right class. -/
theorem factorizationSquareObjects_iff_isLocalizationMorphism
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (F : IsFactorizationSystem SL SR) (σ : W ⟶ C) :
    factorizationSquareObjects SL SR (HomotopyCategory.mk (functionSpaceVertexEquiv W C σ)) ↔
      IsLocalizationMorphism (rightClassArrowObjects SR) (curry ((β_ I I).hom ≫ σ)) := by
  change _ ↔ IsLocalizationMorphism _ (squareAsArrow σ)
  rw [(F.rightClassLocalization).2, IsRightClassArrowSquare,
    squareAsArrow_target, rightClassArrowObjects_mk_arrowVertex,
    squareAsArrow_endpoint_zero, squareAsArrow_endpoint_one]
  change (squareTop ≫ (functionSpaceVertexEquiv W C).symm (functionSpaceVertexEquiv W C σ) ∈ SL ∧
    squareRight ≫ (functionSpaceVertexEquiv W C).symm (functionSpaceVertexEquiv W C σ) ∈ SR ∧
    IsEquivalenceEdge
      (squareBottom ≫ (functionSpaceVertexEquiv W C).symm (functionSpaceVertexEquiv W C σ))) ↔ _
  rw [Equiv.symm_apply_apply, and_left_comm]

private theorem triangle10_top :
    face 2 ≫ SimplicialSquareGluing.triangle10.{u} = squareTop := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

private theorem triangle10_right :
    face 0 ≫ SimplicialSquareGluing.triangle10.{u} = squareRight := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

/-- The triangle through the top and right edges of a factorization square. -/
def factorizationSquareToTriangle {C : SSet.{u}} (SL SR : Edges C) :
    (factorizationSquares SL SR : SSet.{u}) ⟶ factorizationTriangles SL SR :=
  Subcomplex.lift ((factorizationSquares SL SR).ι ≫ (pre triangle10).app C) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have h := (mem_fullSubcategory_obj_zero (factorizationSquareObjects SL SR) v.val).1 v.property
    let σ := (functionSpaceVertexEquiv W C).symm v.val
    let τ := (functionSpaceVertexEquiv T C).symm
      (((pre triangle10).app C).app (op ⦋0⦌) v.val)
    change squareTop ≫ σ ∈ SL ∧ squareRight ≫ σ ∈ SR ∧ _ at h
    change face 2 ≫ τ ∈ SL ∧ face 0 ≫ τ ∈ SR
    have hτ : τ = triangle10 ≫ σ := vertexEquiv_pre _ _
    rw [hτ, ← Category.assoc (face 2), ← Category.assoc (face 0), triangle10_top, triangle10_right]
    exact ⟨h.1, h.2.1⟩)

/-- The partially degenerate square restricts literally to the original triangle. -/
theorem factorizationTriangleToSquare_comp_toTriangle {C : SSet.{u}} [C.Quasicategory]
    (SL SR : Edges C) :
    factorizationTriangleToSquare SL SR ≫ factorizationSquareToTriangle SL SR = 𝟙 _ := by
  apply (cancel_mono (factorizationTriangles SL SR).ι).1
  rw [Category.assoc, factorizationSquareToTriangle, Subcomplex.lift_ι, ← Category.assoc,
    factorizationTriangleToSquare, Subcomplex.lift_ι, Category.assoc, ← NatTrans.comp_app,
    ← pre_map, triangle10_collapse, pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]

private def squareFamilyArrow {C K : SSet.{u}} (F : W ⊗ K ⟶ C) :
    I ⊗ K ⟶ FunSpace I C :=
  curry ((α_ I I K).inv ≫ (β_ I I).hom ▷ K ≫ F)

private def arrowFamilySquare {C K : SSet.{u}} (a : I ⊗ K ⟶ FunSpace I C) :
    W ⊗ K ⟶ C :=
  (β_ I I).inv ▷ K ≫ (α_ I I K).hom ≫ uncurry a

private theorem arrowFamilySquare_squareFamilyArrow {C K : SSet.{u}} (F : W ⊗ K ⟶ C) :
    arrowFamilySquare (squareFamilyArrow F) = F := by
  rw [arrowFamilySquare, squareFamilyArrow, uncurry_curry, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

private theorem squareFamilyArrow_arrowFamilySquare {C K : SSet.{u}}
    (a : I ⊗ K ⟶ FunSpace I C) :
    squareFamilyArrow (arrowFamilySquare a) = a := by
  rw [squareFamilyArrow, arrowFamilySquare, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, curry_uncurry]

private theorem arrowFamilySquare_naturality {C K L : SSet.{u}} (k : K ⟶ L)
    (a : I ⊗ L ⟶ FunSpace I C) :
    arrowFamilySquare ((I ◁ k) ≫ a) = W ◁ k ≫ arrowFamilySquare a := by
  simp only [arrowFamilySquare, uncurry_natural_left, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc]

private theorem squareFamilyArrow_vertex {C K : SSet.{u}} (F : W ⊗ K ⟶ C)
    (k : K _⦋0⦌) :
    lift (𝟙 I) (SSet.const k) ≫ squareFamilyArrow F =
      squareAsArrow (lift (𝟙 W) (SSet.const k) ≫ F) := by
  rw [squareFamilyArrow, squareAsArrow, ← curry_natural_left]
  apply congrArg curry
  suffices h : I ◁ lift (𝟙 I) (SSet.const k) ≫ (α_ I I K).inv ≫ (β_ I I).hom ▷ K =
      (β_ I I).hom ≫ lift (𝟙 W) (SSet.const k) by
    rw [← Category.assoc _ ((β_ I I).hom ▷ K), ← Category.assoc, h, Category.assoc]
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  · simp

private theorem squareFamilyArrow_source {C K : SSet.{u}} (F : W ⊗ K ⟶ C) :
    leftCylinderEndpoint 0 K ≫ squareFamilyArrow F = curry ((squareLeft ▷ K) ≫ F) := by
  rw [squareFamilyArrow, ← curry_natural_left]
  apply congrArg curry
  suffices h : I ◁ leftCylinderEndpoint 0 K ≫ (α_ I I K).inv ≫ (β_ I I).hom ▷ K =
      squareLeft ▷ K by
    rw [← Category.assoc _ ((β_ I I).hom ▷ K), ← Category.assoc, h]
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint]
    · simp [leftCylinderEndpoint]
  · simp [leftCylinderEndpoint]

private abbrev squareLocalizationProj {C : SSet.{u}} (SR : Edges C) :=
  localizationCorrespondenceProj (FunSpace I C) (rightClassArrowObjects SR)

private abbrev squareLocalizationInclusion {C : SSet.{u}} (SR : Edges C) :=
  (localizationCorrespondenceSubcomplex (FunSpace I C) (rightClassArrowObjects SR)).ι

private abbrev squareLocalizationFst {C : SSet.{u}} (SR : Edges C) :=
  squareLocalizationInclusion SR ≫ fst (FunSpace I C) I

private theorem squareFamilyArrow_isLoc {C K : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C} (F : IsFactorizationSystem SL SR)
    (a : K ⟶ factorizationSquares SL SR) (k : K _⦋0⦌) :
    IsLocalizationMorphism (rightClassArrowObjects SR)
      (lift (𝟙 I) (SSet.const k) ≫ squareFamilyArrow
        (uncurry (a ≫ (factorizationSquares SL SR).ι))) := by
  let f := a ≫ (factorizationSquares SL SR).ι
  let σ := lift (𝟙 W) (SSet.const k) ≫ uncurry f
  rw [squareFamilyArrow_vertex]
  apply (factorizationSquareObjects_iff_isLocalizationMorphism F σ).1
  have hσ : functionSpaceVertexEquiv W C σ = f.app (op ⦋0⦌) k := by
    have h := curry_vertex (uncurry f) k
    rw [curry_uncurry] at h
    exact (Equiv.eq_symm_apply _).1 h.symm
  rw [hσ]
  exact (mem_fullSubcategory_obj_zero _ _).1 (a.app (op ⦋0⦌) k).property

set_option maxHeartbeats 1200000 in
private def squareFamilySection {C K : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C} (F : IsFactorizationSystem SL SR)
    (a : K ⟶ factorizationSquares SL SR) :
    { t : I ⊗ K ⟶ localizationCorrespondenceTotal (FunSpace I C) (rightClassArrowObjects SR) //
      t ≫ squareLocalizationProj SR = fst I K } := by
  let f := uncurry (a ≫ (factorizationSquares SL SR).ι)
  let g := squareFamilyArrow f
  let b := lift g (fst I K)
  have hb : Subcomplex.range b ≤ localizationCorrespondenceSubcomplex _ (rightClassArrowObjects SR) := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨v,k⟩ hv
    change stdSimplex.obj₀Equiv v = 1 at hv
    obtain rfl : v = stdSimplex.obj₀Equiv.symm 1 := (Equiv.eq_symm_apply _).2 hv
    change rightClassArrowObjects SR
      (HomotopyCategory.mk (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, k)))
    have h := (squareFamilyArrow_isLoc F a k).1
    change rightClassArrowObjects SR (HomotopyCategory.mk
      ((lift (𝟙 I) (SSet.const k) ≫ g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) at h
    have hk : (lift (𝟙 I) (SSet.const k)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (stdSimplex.obj₀Equiv.symm 1, k) := by
      apply Prod.ext
      · exact ConcreteCategory.congr_hom (congr_app
          (lift_fst (𝟙 I) (SSet.const k)) (op ⦋0⦌)) _
      · have hLift := ConcreteCategory.congr_hom (congr_app
          (lift_snd (𝟙 I) (SSet.const k)) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
        change _ = (SSet.const k : I ⟶ K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) at hLift
        have hc := congrArg SSet.yonedaEquiv
          (SSet.comp_const (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ I) k)
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const,
          SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
        exact hLift.trans hc
    simpa only [NatTrans.comp_app, types_comp_apply, hk] using h
  let t := Subcomplex.lift b hb
  have ht : t ≫ squareLocalizationInclusion SR = b := Subcomplex.lift_ι _ _
  refine ⟨t, ?_⟩
  change t ≫ squareLocalizationInclusion SR ≫ snd (FunSpace I C) I = _
  rw [← Category.assoc, ht, lift_snd]

private theorem squareFamilySection_fst {C K : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C} (F : IsFactorizationSystem SL SR)
    (a : K ⟶ factorizationSquares SL SR) :
    (squareFamilySection F a).val ≫ squareLocalizationFst SR =
      squareFamilyArrow (uncurry (a ≫ (factorizationSquares SL SR).ι)) := by
  rw [← Category.assoc]
  dsimp only [squareFamilySection]
  rw [Subcomplex.lift_ι, lift_fst]

private theorem isLocalizationMorphism_iff_cocartesianSectionEdge {C : SSet.{u}}
    [C.Quasicategory] (SR : Edges C)
    (e : I ⟶ localizationCorrespondenceTotal (FunSpace I C) (rightClassArrowObjects SR))
    (he : e ≫ squareLocalizationProj SR = 𝟙 I) :
    IsLocalizationMorphism (rightClassArrowObjects SR) (e ≫ squareLocalizationFst SR) ↔
      IsCocartesianEdge (squareLocalizationProj SR) e := by
  let : (FunSpace I C).Quasicategory := quasicategory_ihom I C
  let a := e ≫ squareLocalizationFst SR
  let v := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have h := (mem_fullSubcategory_obj_zero _ v.val).1 v.property
  have hval : stdSimplex.obj₀Equiv v.val.2 = 1 := by
    have h' := ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    change v.val.2 = stdSimplex.obj₀Equiv.symm 1 at h'
    rw [h', Equiv.apply_symm_apply]
  have hv : rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget a)) := h hval
  have hh : e = liftLocalizationEdge (rightClassArrowObjects SR) a hv := by
    apply (cancel_mono (squareLocalizationInclusion SR)).1
    rw [liftLocalizationEdge_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
    · rw [Category.assoc, lift_snd]
      exact he
  change IsLocalizationMorphism (rightClassArrowObjects SR) a ↔ _
  rw [isLocalizationMorphism_iff_isCocartesianEdge _ a hv, ← hh]

private abbrev LocalizationSections {C : SSet.{u}} (SR : Edges C) :=
  cocartesianEdgeSections (squareLocalizationProj SR) (𝟙 I)

private def toLocalizationSections {C K : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (F : IsFactorizationSystem SL SR) (a : K ⟶ factorizationSquares SL SR) :
    K ⟶ LocalizationSections SR := by
  let E := sectionSpaceHomEquiv (squareLocalizationProj SR) (𝟙 I) K
  let t := squareFamilySection F a
  let s := E.symm ⟨t.val, by rw [Category.comp_id]; exact t.property⟩
  refine Subcomplex.lift s ?_
  rintro d v ⟨z,rfl⟩ w
  have e (k : K _⦋0⦌) : IsCocartesianEdge (squareLocalizationProj SR)
      (sectionEdge (squareLocalizationProj SR) (𝟙 I) (s.app (op ⦋0⦌) k)) := by
    rw [sectionEdge_vertex, show (E s).val = t.val from congrArg Subtype.val (E.apply_symm_apply _)]
    apply (isLocalizationMorphism_iff_cocartesianSectionEdge SR _ ?_).1
    · rw [Category.assoc, squareFamilySection_fst]
      exact squareFamilyArrow_isLoc F a k
    · rw [Category.assoc, t.property, lift_fst]
  rw [← NatTrans.naturality_apply]
  exact (isCocartesianEdge_iff_shared _ _).1 (e (K.map w.op z))

set_option backward.isDefEq.respectTransparency false in
private theorem toLocalizationSections_homEquiv {C K : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (F : IsFactorizationSystem SL SR) (a : K ⟶ factorizationSquares SL SR) :
    (sectionSpaceHomEquiv (squareLocalizationProj SR) (𝟙 I) K
      (toLocalizationSections F a ≫ (LocalizationSections SR).ι)).val ≫ squareLocalizationFst SR =
        squareFamilyArrow (uncurry (a ≫ (factorizationSquares SL SR).ι)) := by
  rw [toLocalizationSections, Subcomplex.lift_ι, Equiv.apply_symm_apply]
  exact squareFamilySection_fst F a

set_option maxHeartbeats 1300000 in
private def fromLocalizationSections {C K : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (F : IsFactorizationSystem SL SR) (a : K ⟶ LocalizationSections SR) :
    K ⟶ factorizationSquares SL SR := by
  let f := a ≫ (LocalizationSections SR).ι
  let t := sectionSpaceHomEquiv (squareLocalizationProj SR) (𝟙 I) K f
  let g := t.val ≫ squareLocalizationFst SR
  let D := arrowFamilySquare g
  refine Subcomplex.lift (curry D) (range_le_fullSubcategory_of_vertices _ _ ?_)
  intro k
  let σ := lift (𝟙 W) (SSet.const k) ≫ D
  have hk := curry_vertex D k
  have hσ : (curry D).app (op ⦋0⦌) k = functionSpaceVertexEquiv W C σ :=
    (Equiv.symm_apply_eq _).1 hk
  rw [hσ]
  apply (factorizationSquareObjects_iff_isLocalizationMorphism F σ).2
  change IsLocalizationMorphism (rightClassArrowObjects SR) (squareAsArrow σ)
  rw [← squareFamilyArrow_vertex, squareFamilyArrow_arrowFamilySquare, ← Category.assoc]
  apply (isLocalizationMorphism_iff_cocartesianSectionEdge SR _ ?_).2
  · rw [← sectionEdge_vertex]
    exact (isCocartesianEdge_iff_shared _ _).2
      ((mem_cocartesianEdgeSections_obj_zero _ _ _).1 (a.app (op ⦋0⦌) k).property)
  · rw [Category.assoc, t.property, Category.comp_id, lift_fst]

private theorem fromLocalizationSections_ι {C K : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (F : IsFactorizationSystem SL SR) (a : K ⟶ LocalizationSections SR) :
    fromLocalizationSections F a ≫ (factorizationSquares SL SR).ι =
      curry (arrowFamilySquare ((sectionSpaceHomEquiv (squareLocalizationProj SR) (𝟙 I) K
        (a ≫ (LocalizationSections SR).ι)).val ≫ squareLocalizationFst SR)) :=
  Subcomplex.lift_ι _ _

private theorem fromLocalizationSections_toLocalizationSections
    {C K : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (F : IsFactorizationSystem SL SR) (a : K ⟶ factorizationSquares SL SR) :
    fromLocalizationSections F (toLocalizationSections F a) = a := by
  apply (cancel_mono (factorizationSquares SL SR).ι).1
  rw [fromLocalizationSections_ι, toLocalizationSections_homEquiv,
    arrowFamilySquare_squareFamilyArrow, curry_uncurry]

private theorem fromLocalizationSections_naturality {C K L : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C} (F : IsFactorizationSystem SL SR) (k : K ⟶ L)
    (a : L ⟶ LocalizationSections SR) :
    fromLocalizationSections F (k ≫ a) = k ≫ fromLocalizationSections F a := by
  apply (cancel_mono (factorizationSquares SL SR).ι).1
  rw [Category.assoc, fromLocalizationSections_ι, fromLocalizationSections_ι,
    Category.assoc, sectionSpaceHomEquiv_comp_parameter, Category.assoc,
    arrowFamilySquare_naturality, curry_natural_left]

private abbrev localizationSourceProjection {C : SSet.{u}} (SR : Edges C) :
    pullback (squareLocalizationProj SR) (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 I) ⟶ FunSpace I C :=
  pullback.fst _ _ ≫ squareLocalizationFst SR

private theorem localizationSourceProjection_mono {C : SSet.{u}} (SR : Edges C) :
    Mono (localizationSourceProjection SR) := by
  constructor
  intro Z a b h
  apply pullback.hom_ext
  · apply (cancel_mono (squareLocalizationInclusion SR)).1
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc] using h
    · change a ≫ pullback.fst _ _ ≫ squareLocalizationProj SR =
        b ≫ pullback.fst _ _ ≫ squareLocalizationProj SR
      rw [pullback.condition, ← Category.assoc a, ← Category.assoc b,
        stdSimplex.isTerminalObj₀.hom_ext (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _)]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def liftToLocalizationSource {C K : SSet.{u}} (SR : Edges C) (a : K ⟶ FunSpace I C) :
    K ⟶ pullback (squareLocalizationProj SR) (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 I) := by
  let n := lift a (SSet.const (Y := I) (stdSimplex.obj₀Equiv.symm 0))
  have hn : Subcomplex.range n ≤ localizationCorrespondenceSubcomplex _ (rightClassArrowObjects SR) := by
    apply range_le_fullSubcategory_of_vertices
    intro k h
    change stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 0) = 1 at h
    exact (Fin.zero_ne_one (by simpa only [Equiv.apply_symm_apply] using h)).elim
  let t := Subcomplex.lift n hn
  have ht : t ≫ squareLocalizationInclusion SR = n := Subcomplex.lift_ι _ _
  refine pullback.lift t (stdSimplex.isTerminalObj₀.from K) ?_
  change t ≫ squareLocalizationInclusion SR ≫ snd (FunSpace I C) I = _
  rw [← Category.assoc, ht, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem liftToLocalizationSource_comp {C K : SSet.{u}} (SR : Edges C)
    (a : K ⟶ FunSpace I C) :
    liftToLocalizationSource SR a ≫ localizationSourceProjection SR = a := by
  rw [← Category.assoc, liftToLocalizationSource, pullback.lift_fst]
  exact Subcomplex.lift_ι_assoc _ _ _ |>.trans (lift_fst _ _)

private theorem sourceProjection_fromLocalizationSections {C K : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C} (F : IsFactorizationSystem SL SR) (a : K ⟶ LocalizationSections SR) :
    a ≫ cocartesianEdgeSectionSource (squareLocalizationProj SR) (𝟙 I) ≫
      localizationSourceProjection SR =
      fromLocalizationSections F a ≫ factorizationSquareLeftEdge SL SR := by
  let t := a ≫ (LocalizationSections SR).ι
  let h := sectionSpaceHomEquiv (squareLocalizationProj SR) (𝟙 I) K t
  let g := h.val ≫ squareLocalizationFst SR
  have hs : a ≫ cocartesianEdgeSectionSource (squareLocalizationProj SR) (𝟙 I) ≫
      localizationSourceProjection SR = leftCylinderEndpoint 0 K ≫ g := by
    have he := edgeSectionEvaluation_fst_eq_family (squareLocalizationProj SR) (𝟙 I) 1 t
    have hEndpoint : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        stdSimplex.δ (1 : Fin 2) ▷ K = leftCylinderEndpoint 0 K := by
      rw [lift_whiskerRight, SSet.const_comp, leftCylinderEndpoint]
      rfl
    rw [← Category.assoc (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)), hEndpoint] at he
    calc
      _ = ((t ≫ edgeSectionEvaluation (squareLocalizationProj SR) (𝟙 I) 1) ≫
          pullback.fst _ _) ≫ squareLocalizationFst SR := by
        unfold cocartesianEdgeSectionSource
        simp only [localizationSourceProjection, t, Category.assoc]
      _ = _ := by rw [Category.assoc t, he, Category.assoc]
  rw [hs, factorizationSquareLeftEdge, ← Category.assoc (fromLocalizationSections F a),
    fromLocalizationSections_ι, curry_pre_app, ← squareFamilyArrow_source,
    squareFamilyArrow_arrowFamilySquare]

set_option maxHeartbeats 1300000 in
/-- Evaluation at the left vertical edge of the original full subcategory of squares has
actual trivial Kan lifting. The localization test identifies its vertices with the coCartesian
sections of the arrow localization correspondence. -/
theorem IsFactorizationSystem.trivialKanFibrations_factorizationSquareLeftEdge
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C} (F : IsFactorizationSystem SL SR) :
    trivialKanFibrations (factorizationSquareLeftEdge SL SR) := by
  let A := FunSpace I C
  let : A.Quasicategory := quasicategory_ihom I C
  let P := rightClassArrowObjects SR
  let q := squareLocalizationProj SR
  have hq : IsCocartesianFibration q :=
    isCocartesianFibration_localizationCorrespondenceProj_of_forall_exists P fun v ↦ by
      obtain ⟨e, hs, ht, h0, h1⟩ := F.exists_rightClassArrowSquare v
      exact ⟨e, hs, (F.rightClassLocalization).2 e |>.2 ⟨ht, h0, h1⟩⟩
  have hp := rlp_monomorphisms_cocartesianEdgeSectionSource q
    ((isCocartesianFibration_iff_shared q).1 hq) (𝟙 I)
  let := localizationSourceProjection_mono SR
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro K L m hm
  refine ⟨fun {a b} sq ↦ ?_⟩
  let a' := toLocalizationSections F a
  let b' := liftToLocalizationSource SR b
  have sq' : CommSq a' m (cocartesianEdgeSectionSource q (𝟙 I)) b' := by
    constructor
    apply (cancel_mono (localizationSourceProjection SR)).1
    rw [Category.assoc, Category.assoc, liftToLocalizationSource_comp,
      sourceProjection_fromLocalizationSections F a', fromLocalizationSections_toLocalizationSections]
    exact sq.w
  obtain ⟨l⟩ := ((hp _ hm).sq_hasLift sq').exists_lift
  refine CommSq.HasLift.mk' ⟨fromLocalizationSections F l.l, ?_, ?_⟩
  · rw [← fromLocalizationSections_naturality, l.fac_left, fromLocalizationSections_toLocalizationSections]
  · rw [← sourceProjection_fromLocalizationSections F l.l, ← Category.assoc, l.fac_right,
      liftToLocalizationSource_comp]

/-- The left-edge restriction of the original factorization squares is a categorical
equivalence, as witnessed by coCartesian section evaluation on the same arrow localization. -/
theorem IsFactorizationSystem.categoricalEquivalences_factorizationSquareLeftEdge
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C} (F : IsFactorizationSystem SL SR) :
    categoricalEquivalences (factorizationSquareLeftEdge SL SR) :=
  categoricalEquivalence_of_rlp_monomorphisms
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ F.trivialKanFibrations_factorizationSquareLeftEdge)

/-! ## Deforming the original square onto its factorization triangle -/

private def deformationParameter {S D : SSet.{u}} (H : S ⊗ I ⟶ S) :
    S ⊗ (D ⊗ I) ⟶ S ⊗ D :=
  lift (lift (fst S (D ⊗ I)) (snd S (D ⊗ I) ≫ snd D I) ≫ H)
    (snd S (D ⊗ I) ≫ fst D I)

private def diagramDeformation {S C D : SSet.{u}} (d : D ⟶ FunSpace S C)
    (H : S ⊗ I ⟶ S) : D ⊗ I ⟶ FunSpace S C :=
  curry (deformationParameter H ≫ uncurry d)

private theorem deformationParameter_endpoint {S D : SSet.{u}} (H : S ⊗ I ⟶ S)
    (v : I _⦋0⦌) :
    S ◁ lift (𝟙 D) (SSet.const v) ≫ deformationParameter H =
      (lift (𝟙 S) (SSet.const v) ≫ H) ▷ D := by
  apply CartesianMonoidalCategory.hom_ext
  · have h : S ◁ lift (𝟙 D) (SSet.const v) ≫
        lift (fst S (D ⊗ I)) (snd S (D ⊗ I) ≫ snd D I) =
        fst S D ≫ lift (𝟙 S) (SSet.const v) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simp only [deformationParameter, Category.assoc, lift_fst, whiskerRight_fst]
    rw [← Category.assoc _ _ H, h, Category.assoc]
  · simp [deformationParameter]

private theorem diagramDeformation_vertex {S C D : SSet.{u}} (d : D ⟶ FunSpace S C)
    (H : S ⊗ I ⟶ S) (v : D _⦋0⦌) :
    lift (SSet.const v) (𝟙 I) ≫ diagramDeformation d H =
      curry (H ≫ (functionSpaceVertexEquiv S C).symm (d.app (op ⦋0⦌) v)) := by
  have hh : S ◁ lift (SSet.const v) (𝟙 I) ≫ deformationParameter H =
      H ≫ lift (𝟙 S) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext
    · have h : S ◁ lift (SSet.const v) (𝟙 I) ≫
          lift (fst S (D ⊗ I)) (snd S (D ⊗ I) ≫ snd D I) = 𝟙 (S ⊗ I) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      simp only [deformationParameter, Category.assoc, lift_fst, Category.comp_id]
      rw [← Category.assoc _ _ H, h, Category.id_comp]
    · simp [deformationParameter]
  rw [diagramDeformation, ← curry_natural_left, ← Category.assoc, hh, Category.assoc,
    ← curry_vertex, curry_uncurry]

set_option maxHeartbeats 1400000 in
private theorem functionSpaceIsoClass_eq_of_diagramDeformation
    {S C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty (FunSpace S C).HomotopyCategory)
    (H : S ⊗ I ⟶ S) (k₀ k₁ : S ⟶ S)
    (h₀ : (SSet.ι₀ : S ⟶ S ⊗ I) ≫ H = k₀) (h₁ : (SSet.ι₁ : S ⟶ S ⊗ I) ≫ H = k₁)
    (m₀ m₁ : (fullSubcategory (FunSpace S C) P : SSet.{u}) ⟶ fullSubcategory (FunSpace S C) P)
    (hm₀ : m₀ ≫ (fullSubcategory (FunSpace S C) P).ι =
      (fullSubcategory (FunSpace S C) P).ι ≫ (pre k₀).app C)
    (hm₁ : m₁ ≫ (fullSubcategory (FunSpace S C) P).ι =
      (fullSubcategory (FunSpace S C) P).ι ≫ (pre k₁).app C)
    (he : ∀ (σ : S ⟶ C), P (HomotopyCategory.mk (functionSpaceVertexEquiv S C σ)) →
      ∀ x : S _⦋0⦌, IsEquivalenceEdge (lift (SSet.const x) (𝟙 I) ≫ H ≫ σ)) :
    functionSpaceIsoClass m₀ = functionSpaceIsoClass m₁ := by
  let E := fullSubcategory (FunSpace S C) P
  let V : SSet.{u} := E
  let : (FunSpace S C).Quasicategory := quasicategory_ihom S C
  let : V.Quasicategory := fullSubcategory_quasicategory P
  let : (FunSpace V V).Quasicategory := quasicategory_ihom V V
  let A := diagramDeformation E.ι H
  have end₀ : (SSet.ι₀ : V ⟶ V ⊗ I) ≫ A = m₀ ≫ E.ι := by
    rw [hm₀]
    dsimp only [A, diagramDeformation]
    rw [← curry_natural_left, ← Category.assoc]
    have hh : S ◁ (SSet.ι₀ : V ⟶ V ⊗ I) ≫ deformationParameter H = k₀ ▷ V := by
      rw [← h₀]
      exact deformationParameter_endpoint H (stdSimplex.obj₀Equiv.symm 0)
    rw [hh, ← curry_pre_app, curry_uncurry]
  have end₁ : (SSet.ι₁ : V ⟶ V ⊗ I) ≫ A = m₁ ≫ E.ι := by
    rw [hm₁]
    dsimp only [A, diagramDeformation]
    rw [← curry_natural_left, ← Category.assoc]
    have hh : S ◁ (SSet.ι₁ : V ⟶ V ⊗ I) ≫ deformationParameter H = k₁ ▷ V := by
      rw [← h₁]
      exact deformationParameter_endpoint H (stdSimplex.obj₀Equiv.symm 1)
    rw [hh, ← curry_pre_app, curry_uncurry]
  have hA : Subcomplex.range A ≤ E := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨v, i⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases j
    · have h := ConcreteCategory.congr_hom (congr_app end₀ (op ⦋0⦌)) v
      change A.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 0) =
        (m₀.app (op ⦋0⦌) v).val at h
      change P (HomotopyCategory.mk (A.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 0)))
      rw [h]
      exact (mem_fullSubcategory_obj_zero _ _).1 (m₀.app (op ⦋0⦌) v).property
    · have h := ConcreteCategory.congr_hom (congr_app end₁ (op ⦋0⦌)) v
      change A.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 1) =
        (m₁.app (op ⦋0⦌) v).val at h
      change P (HomotopyCategory.mk (A.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 1)))
      rw [h]
      exact (mem_fullSubcategory_obj_zero _ _).1 (m₁.app (op ⦋0⦌) v).property
  let B : V ⊗ I ⟶ V := Subcomplex.lift A hA
  have hB : B ≫ E.ι = A := Subcomplex.lift_ι _ _
  have b₀ : (SSet.ι₀ : V ⟶ V ⊗ I) ≫ B = m₀ :=
    (cancel_mono E.ι).1 (by rw [Category.assoc, hB, end₀])
  have b₁ : (SSet.ι₁ : V ⟶ V ⊗ I) ≫ B = m₁ :=
    (cancel_mono E.ι).1 (by rw [Category.assoc, hB, end₁])
  have bIso : IsEquivalenceEdge (curry B) := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro v
    let e := lift (SSet.const v) (𝟙 I) ≫ B
    change IsEquivalenceEdge e
    have hh : IsEquivalenceEdge (e ≫ E.ι) := by
      change IsEquivalenceEdge ((lift (SSet.const v) (𝟙 I) ≫ B) ≫ E.ι)
      rw [Category.assoc, hB, diagramDeformation_vertex, isEquivalenceEdge_iff_pointwise, uncurry_curry]
      intro x
      let σ := (functionSpaceVertexEquiv S C).symm v.val
      exact he σ (by
        rw [Equiv.apply_symm_apply]
        exact (mem_fullSubcategory_obj_zero P _).1 v.property) x
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
    let := ff.full
    let := ff.faithful
    unfold IsEquivalenceEdge at hh ⊢
    have hi : IsIso ((mapHomotopyCategory E.ι).map
        (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e)))) := by
      change IsIso (HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv e)).map E.ι))
      apply isIso_homMk_of_edge_eq _ _ _ hh
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]
    exact isIso_of_reflects_iso _ (mapHomotopyCategory E.ι)
  have hb₀ : edgeSource (curry B) = functionSpaceVertexEquiv V V m₀ := by
    rw [← Equiv.symm_apply_eq, curry_vertex]
    exact b₀
  have hb₁ : edgeTarget (curry B) = functionSpaceVertexEquiv V V m₁ := by
    rw [← Equiv.symm_apply_eq, curry_vertex]
    exact b₁
  obtain ⟨e⟩ := edgeIso_of_invStruct (curry B) ((isIso_homMk_iff_nonempty_invStruct _).1 bIso)
  rw [hb₀, hb₁] at e
  exact Quotient.sound ⟨e⟩

/-- At time 1 move the corner opposite the retained triangle along the bottom edge. -/
private def squareDeformation : (W : SSet.{u}) ⊗ I ⟶ W :=
  let x := fst W I ≫ fst I I
  let y := fst W I ≫ snd I I
  let t := snd W I
  lift (lift x (lift y t ≫ intervalMin) ≫ intervalMax) y

private theorem squareDeformation_zero :
    (SSet.ι₀ : (W : SSet.{u}) ⟶ W ⊗ I) ≫ squareDeformation = 𝟙 W := by
  apply SimplicialSquareGluing.isPushout.hom_ext <;>
    apply CartesianMonoidalCategory.hom_ext <;>
    apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;>
    intro i <;> fin_cases i <;> (with_unfolding_all rfl)

private theorem squareDeformation_one :
    (SSet.ι₁ : (W : SSet.{u}) ⟶ W ⊗ I) ≫ squareDeformation = collapseSquare ≫ triangle10 := by
  apply SimplicialSquareGluing.isPushout.hom_ext <;>
    apply CartesianMonoidalCategory.hom_ext <;>
    apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;>
    intro i <;> fin_cases i <;> (with_unfolding_all rfl)

private theorem squareDeformation_component (i j : Fin 2) :
    lift (SSet.const (Y := (W : SSet.{u})) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j))
        (𝟙 I) ≫ squareDeformation =
      if i = 0 ∧ j = 1 then squareBottom else
        SSet.const (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) := by
  fin_cases i <;> fin_cases j <;>
    apply CartesianMonoidalCategory.hom_ext <;>
    apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;>
    intro k <;> fin_cases k <;> (with_unfolding_all rfl)

set_option maxHeartbeats 1400000 in
/-- Inserting the partially degenerate square is a categorical equivalence. Its inverse
restricts to the retained triangle, and the deformation uses the original bottom equivalence. -/
theorem categoricalEquivalences_factorizationTriangleToSquare {C : SSet.{u}} [C.Quasicategory]
    (SL SR : Edges C) :
    categoricalEquivalences (factorizationTriangleToSquare SL SR) := by
  let : (FunSpace T C).Quasicategory := quasicategory_ihom T C
  let : (FunSpace W C).Quasicategory := quasicategory_ihom W C
  refine (categoricalEquivalences_iff_exists_inverse _).2
    ⟨factorizationSquareToTriangle SL SR, ?_, ?_⟩
  · rw [factorizationTriangleToSquare_comp_toTriangle]
  · symm
    apply functionSpaceIsoClass_eq_of_diagramDeformation (factorizationSquareObjects SL SR)
      squareDeformation (𝟙 W) (collapseSquare ≫ triangle10) squareDeformation_zero
      squareDeformation_one
    · simp
    · rw [Category.assoc, factorizationTriangleToSquare, Subcomplex.lift_ι, ← Category.assoc,
        factorizationSquareToTriangle, Subcomplex.lift_ι, Category.assoc, pre_map, NatTrans.comp_app]
    · intro σ hσ
      rintro ⟨v,w⟩
      obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
      rw [← Category.assoc, squareDeformation_component]
      split
      · let τ := (functionSpaceVertexEquiv W C).symm (functionSpaceVertexEquiv W C σ)
        change squareTop ≫ τ ∈ SL ∧ squareRight ≫ τ ∈ SR ∧
          IsEquivalenceEdge (squareBottom ≫ τ) at hσ
        simpa only [τ, Equiv.symm_apply_apply] using hσ.2.2
      · let v : (W : SSet.{u}) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
        change IsEquivalenceEdge (SSet.const v ≫ σ)
        rw [SSet.const_comp]
        exact isEquivalenceEdge_const _

/-- A factorization system makes restriction to the original long edge a trivial Kan fibration. -/
theorem IsFactorizationSystem.trivialKanFibrations_factorizationLongEdge
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (F : IsFactorizationSystem SL SR) (hL : EdgeClassStableUnderEquivalence SL)
    (hR : EdgeClassStableUnderEquivalence SR) :
    trivialKanFibrations (factorizationLongEdge SL SR) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences]
  refine ⟨categoricalFibrations_factorizationLongEdge hL hR, ?_⟩
  rw [← factorizationTriangleToSquare_comp_leftEdge]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_factorizationTriangleToSquare SL SR)
    F.categoricalEquivalences_factorizationSquareLeftEdge

/-! ## Detecting the two classes and closing them under retracts -/

private theorem isEquivalenceEdge_of_arrowEndpoints {C : SSet.{u}} [C.Quasicategory]
    (e : I ⟶ FunSpace I C) (h₀ : IsEquivalenceEdge (e ≫ arrowEndpoint C 0))
    (h₁ : IsEquivalenceEdge (e ≫ arrowEndpoint C 1)) : IsEquivalenceEdge e := by
  rw [isEquivalenceEdge_iff_pointwise]
  intro v
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  have h : e ≫ arrowEndpoint C i = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 I) ≫
      uncurry e := by
    rw [← curry_uncurry e, curry_arrowEndpoint, curry_uncurry]
    rfl
  rw [← h]
  fin_cases i
  · exact h₀
  · exact h₁

private theorem leftFactor_iso_long_of_rightEquivalence {C : SSet.{u}} [C.Quasicategory]
    (σ : T ⟶ C) (he : IsEquivalenceEdge (face 0 ≫ σ)) :
    Nonempty (HomotopyCategory.mk (arrowVertex (face 2 ≫ σ)) ≅
      HomotopyCategory.mk (arrowVertex (face 1 ≫ σ))) := by
  let τ := stdSimplex.σ (0 : Fin 2) ≫ face 1 ≫ σ
  have h : face 1 ≫ σ = face 1 ≫ τ := by
    dsimp only [τ]
    rw [← Category.assoc, show face 1 ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (I : SSet.{u}) from
      stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2)), Category.id_comp]
  let A := glue σ τ h
  let e := curry A
  have hs : edgeSource e = arrowVertex (face 2 ≫ σ) := by
    change (curry A).app _ (stdSimplex.obj₀Equiv.symm 0) = _
    rw [edgeVertex_curry]
    simp only [ite_true, A, horizontal0_glue]
  have ht : edgeTarget e = arrowVertex (face 1 ≫ σ) := by
    change (curry A).app _ (stdSimplex.obj₀Equiv.symm 1) = _
    rw [edgeVertex_curry]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, A, horizontal1_glue, τ]
    exact (congrArg arrowVertex (degeneracy_zero_edges (face 1 ≫ σ)).2)
  have he' : IsEquivalenceEdge e := by
    apply isEquivalenceEdge_of_arrowEndpoints
    · rw [show e = curry A by rfl, curry_arrowEndpoint, show A = glue σ τ h by rfl, vertical0_glue]
      rw [show face 2 ≫ τ = SSet.const (edgeSource (face 1 ≫ σ)) from
        (degeneracy_zero_edges (face 1 ≫ σ)).1]
      exact isEquivalenceEdge_const _
    · rw [show e = curry A by rfl, curry_arrowEndpoint, show A = glue σ τ h by rfl, vertical1_glue]
      exact he
  simpa only [hs, ht] using edgeIso_of_invStruct e ((isIso_homMk_iff_nonempty_invStruct _).1 he')

private theorem long_iso_rightFactor_of_leftEquivalence {C : SSet.{u}} [C.Quasicategory]
    (σ : T ⟶ C) (he : IsEquivalenceEdge (face 2 ≫ σ)) :
    Nonempty (HomotopyCategory.mk (arrowVertex (face 1 ≫ σ)) ≅
      HomotopyCategory.mk (arrowVertex (face 0 ≫ σ))) := by
  obtain ⟨e, hs, ht, e₀, e₁⟩ := exists_factorizationSquare σ
  have he' : IsEquivalenceEdge e :=
    isEquivalenceEdge_of_arrowEndpoints e (e₀.symm ▸ he) (e₁.symm ▸ isEquivalenceEdge_const _)
  simpa only [hs, ht] using edgeIso_of_invStruct e ((isIso_homMk_iff_nonempty_invStruct _).1 he')

private def factorizationTriangleVertex {C : SSet.{u}} {SL SR : Edges C}
    (σ : T ⟶ C) (hL : face 2 ≫ σ ∈ SL) (hR : face 0 ≫ σ ∈ SR) :
    (factorizationTriangles SL SR : SSet.{u}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv T C σ, (mem_fullSubcategory_obj_zero _ _).2
    ((factorizationTriangleObjects_mk SL SR σ).2 ⟨hL, hR⟩)⟩

private abbrev triangleEdge {C : SSet.{u}} {SL SR : Edges C} (i : Fin 3) :
    (factorizationTriangles SL SR : SSet.{u}) ⟶ FunSpace I C :=
  (factorizationTriangles SL SR).ι ≫ (pre (face i)).app C

private theorem triangleEdge_vertex {C : SSet.{u}} {SL SR : Edges C}
    (i : Fin 3) (v : (factorizationTriangles SL SR : SSet.{u}) _⦋0⦌) :
    (triangleEdge i).app (op ⦋0⦌) v =
      arrowVertex (face i ≫ (functionSpaceVertexEquiv T C).symm v.val) := by
  change ((pre (face i)).app C).app _ v.val = _
  rw [arrowVertex_eq_vertexEquiv, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]

private theorem fullyFaithful_homotopyCategory_of_trivialKanFibrations {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : trivialKanFibrations p) : Nonempty (mapHomotopyCategory p).FullyFaithful := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  have he := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p
    (categoricalEquivalence_of_rlp_monomorphisms hp)
  exact ((SimplicialMap.isGeometricEquivalence_iff p).1 he).1.ordinary

private theorem iso_of_trivialKanFibrations_same_vertex {X Y Z : SSet.{u}}
    (p : X ⟶ Y) (hp : trivialKanFibrations p) (q : X ⟶ Z) {v w : X _⦋0⦌}
    (h : p.app (op ⦋0⦌) v = p.app (op ⦋0⦌) w) :
    Nonempty (HomotopyCategory.mk (q.app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk (q.app (op ⦋0⦌) w)) := by
  obtain ⟨ff⟩ := fullyFaithful_homotopyCategory_of_trivialKanFibrations p hp
  have h' : (mapHomotopyCategory p).obj (HomotopyCategory.mk v) =
      (mapHomotopyCategory p).obj (HomotopyCategory.mk w) := congrArg HomotopyCategory.mk h
  let e := ff.preimageIso (eqToIso h')
  exact ⟨(mapHomotopyCategory q).mapIso e⟩

private theorem factorizationFace_iso_of_long_eq {C : SSet.{u}} {SL SR : Edges C}
    (hp : trivialKanFibrations (factorizationLongEdge SL SR))
    (i : Fin 3) (v w : (factorizationTriangles SL SR : SSet.{u}) _⦋0⦌)
    (h : (factorizationLongEdge SL SR).app (op ⦋0⦌) v =
      (factorizationLongEdge SL SR).app (op ⦋0⦌) w) :
    Nonempty (HomotopyCategory.mk ((triangleEdge i).app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk ((triangleEdge i).app (op ⦋0⦌) w)) :=
  iso_of_trivialKanFibrations_same_vertex (factorizationLongEdge SL SR) hp (triangleEdge i) h

set_option maxHeartbeats 1300000 in
/-- If the long-edge map is a trivial Kan fibration, the right factor of any given
factorization is an equivalence precisely when the original long edge is in the left class. -/
theorem rightFactor_equivalence_iff_of_trivialKanFibrations_factorizationLongEdge
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C} (hL : EdgeClassStableUnderEquivalence SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR)
    (hp : trivialKanFibrations (factorizationLongEdge SL SR))
    (σ : T ⟶ C) (hσL : face 2 ≫ σ ∈ SL) (hσR : face 0 ≫ σ ∈ SR) :
    IsEquivalenceEdge (face 0 ≫ σ) ↔ face 1 ≫ σ ∈ SL := by
  refine ⟨fun he ↦ hL (leftFactor_iso_long_of_rightEquivalence σ he) hσL, ?_⟩
  intro hl
  let f := face 1 ≫ σ
  let τ := stdSimplex.σ (1 : Fin 2) ≫ f
  have htL : face 2 ≫ τ ∈ SL := by rw [show face 2 ≫ τ = f from (degeneracy_one_edges f).1]; exact hl
  have htE : IsEquivalenceEdge (face 0 ≫ τ) := by
    rw [show face 0 ≫ τ = _ from (degeneracy_one_edges f).2]
    exact isEquivalenceEdge_const _
  let v := factorizationTriangleVertex τ htL (hR _ htE)
  let w := factorizationTriangleVertex σ hσL hσR
  have h : (factorizationLongEdge SL SR).app (op ⦋0⦌) v =
      (factorizationLongEdge SL SR).app (op ⦋0⦌) w := by
    change (triangleEdge 1).app _ v = (triangleEdge 1).app _ w
    rw [triangleEdge_vertex, triangleEdge_vertex]
    change arrowVertex (face 1 ≫ (functionSpaceVertexEquiv T C).symm
      (functionSpaceVertexEquiv T C τ)) = arrowVertex (face 1 ≫ (functionSpaceVertexEquiv T C).symm
        (functionSpaceVertexEquiv T C σ))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, show face 1 ≫ τ = f by
      dsimp only [τ]
      rw [← Category.assoc, show face 1 ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (I : SSet.{u}) from
        stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)), Category.id_comp]]
  obtain ⟨e⟩ := factorizationFace_iso_of_long_eq hp 0 v w h
  rw [triangleEdge_vertex, triangleEdge_vertex] at e
  change HomotopyCategory.mk (arrowVertex (face 0 ≫ (functionSpaceVertexEquiv T C).symm
    (functionSpaceVertexEquiv T C τ))) ≅
      HomotopyCategory.mk (arrowVertex (face 0 ≫ (functionSpaceVertexEquiv T C).symm
        (functionSpaceVertexEquiv T C σ))) at e
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
  exact isEquivalenceEdge_of_isEdgeRetract ⟨Retract.ofIso e.symm⟩ htE

set_option maxHeartbeats 1300000 in
/-- If the long-edge map is a trivial Kan fibration, the left factor of any given
factorization is an equivalence precisely when the original long edge is in the right class. -/
theorem leftFactor_equivalence_iff_of_trivialKanFibrations_factorizationLongEdge
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C} (hR : EdgeClassStableUnderEquivalence SR)
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hp : trivialKanFibrations (factorizationLongEdge SL SR))
    (σ : T ⟶ C) (hσL : face 2 ≫ σ ∈ SL) (hσR : face 0 ≫ σ ∈ SR) :
    IsEquivalenceEdge (face 2 ≫ σ) ↔ face 1 ≫ σ ∈ SR := by
  refine ⟨fun he ↦ hR ((long_iso_rightFactor_of_leftEquivalence σ he).map Iso.symm) hσR, ?_⟩
  intro hr
  let f := face 1 ≫ σ
  let τ := stdSimplex.σ (0 : Fin 2) ≫ f
  have htR : face 0 ≫ τ ∈ SR := by rw [show face 0 ≫ τ = f from (degeneracy_zero_edges f).2]; exact hr
  have htE : IsEquivalenceEdge (face 2 ≫ τ) := by
    rw [show face 2 ≫ τ = _ from (degeneracy_zero_edges f).1]
    exact isEquivalenceEdge_const _
  let v := factorizationTriangleVertex τ (hL _ htE) htR
  let w := factorizationTriangleVertex σ hσL hσR
  have h : (factorizationLongEdge SL SR).app (op ⦋0⦌) v =
      (factorizationLongEdge SL SR).app (op ⦋0⦌) w := by
    change (triangleEdge 1).app _ v = (triangleEdge 1).app _ w
    rw [triangleEdge_vertex, triangleEdge_vertex]
    change arrowVertex (face 1 ≫ (functionSpaceVertexEquiv T C).symm
      (functionSpaceVertexEquiv T C τ)) = arrowVertex (face 1 ≫ (functionSpaceVertexEquiv T C).symm
        (functionSpaceVertexEquiv T C σ))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, show face 1 ≫ τ = f by
      dsimp only [τ]
      rw [← Category.assoc, show face 1 ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (I : SSet.{u}) from
        stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2)), Category.id_comp]]
  obtain ⟨e⟩ := factorizationFace_iso_of_long_eq hp 2 v w h
  rw [triangleEdge_vertex, triangleEdge_vertex] at e
  change HomotopyCategory.mk (arrowVertex (face 2 ≫ (functionSpaceVertexEquiv T C).symm
    (functionSpaceVertexEquiv T C τ))) ≅
      HomotopyCategory.mk (arrowVertex (face 2 ≫ (functionSpaceVertexEquiv T C).symm
        (functionSpaceVertexEquiv T C σ))) at e
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
  exact isEquivalenceEdge_of_isEdgeRetract ⟨Retract.ofIso e.symm⟩ htE

/-! ## Prism restriction and the original square-extension fiber -/

private def diagramObjects {S C : SSet.{u}} (P : (S ⟶ C) → Prop) :
    ObjectProperty (FunSpace S C).HomotopyCategory := fun v ↦
  P ((functionSpaceVertexEquiv S C).symm (HomotopyCategory.objEquiv v))

private abbrev selectedDiagrams {S C : SSet.{u}} (P : (S ⟶ C) → Prop) :=
  fullSubcategory (FunSpace S C) (diagramObjects P)

private theorem diagramObjects_iff {S C : SSet.{u}} (P : (S ⟶ C) → Prop) (f : S ⟶ C) :
    diagramObjects P (HomotopyCategory.mk (functionSpaceVertexEquiv S C f)) ↔ P f := by
  change P ((functionSpaceVertexEquiv S C).symm (functionSpaceVertexEquiv S C f)) ↔ _
  rw [Equiv.symm_apply_apply]

private def selectedPre {S V C : SSet.{u}} (P : (V ⟶ C) → Prop) (Q : (S ⟶ C) → Prop)
    (f : S ⟶ V) (hf : ∀ a, P a → Q (f ≫ a)) :
    (selectedDiagrams P : SSet.{u}) ⟶ selectedDiagrams Q :=
  Subcomplex.lift ((selectedDiagrams P).ι ≫ (pre f).app C) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have h := (mem_fullSubcategory_obj_zero (diagramObjects P) v.val).1 v.property
    change P ((functionSpaceVertexEquiv V C).symm v.val) at h
    change Q ((functionSpaceVertexEquiv S C).symm (((pre f).app C).app (op ⦋0⦌) v.val))
    rw [vertexEquiv_pre]
    exact hf _ h)

@[reassoc] private theorem selectedPre_ι {S V C : SSet.{u}}
    (P : (V ⟶ C) → Prop) (Q : (S ⟶ C) → Prop) (f : S ⟶ V) (hf : ∀ a, P a → Q (f ≫ a)) :
    selectedPre P Q f hf ≫ (selectedDiagrams Q).ι = (selectedDiagrams P).ι ≫ (pre f).app C :=
  Subcomplex.lift_ι _ _

private abbrev row0 : (T : SSet.{u}) ⟶ prism := SSet.ι₀
private abbrev row1 : (T : SSet.{u}) ⟶ prism := SSet.ι₁

private abbrev prismPredicate {C : SSet.{u}} (SL SR : Edges C) (σ : prism ⟶ C) : Prop :=
  (face 2 ≫ row0 ≫ σ ∈ SL ∧ face 0 ≫ row0 ≫ σ ∈ SR) ∧
    (face 2 ≫ row1 ≫ σ ∈ SL ∧ face 0 ≫ row1 ≫ σ ∈ SR) ∧
    IsEquivalenceEdge (face 0 ≫ row0 ≫ σ) ∧ IsEquivalenceEdge (face 2 ≫ row1 ≫ σ)

private abbrev liftingSquarePredicate {C : SSet.{u}} (SL SR : Edges C) (σ : W ⟶ C) : Prop :=
  squareTop ≫ σ ∈ SL ∧ squareBottom ≫ σ ∈ SR

private abbrev tetraPredicate {C : SSet.{u}} (SL SR : Edges C) (σ : (Δ[3] : SSet.{u}) ⟶ C) : Prop :=
  liftingSquarePredicate SL SR (squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι ≫ σ)

private theorem squareTop_prismLong :
    squareTop ≫ (face 1 ▷ I) = face 1 ≫ row0.{u} := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem squareBottom_prismLong :
    squareBottom ≫ (face 1 ▷ I) = face 1 ≫ row1.{u} := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem prismLong_preserves {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (sL : EdgeClassStableUnderEquivalence SL) (sR : EdgeClassStableUnderEquivalence SR)
    (σ : prism ⟶ C) (hσ : prismPredicate SL SR σ) :
    liftingSquarePredicate SL SR ((face 1 ▷ I) ≫ σ) := by
  change _ ∧ _
  rw [← Category.assoc squareTop, ← Category.assoc squareBottom, squareTop_prismLong,
    squareBottom_prismLong, Category.assoc, Category.assoc]
  exact ⟨sL (leftFactor_iso_long_of_rightEquivalence (row0 ≫ σ) hσ.2.2.1) hσ.1.1,
    sR ((long_iso_rightFactor_of_leftEquivalence (row1 ≫ σ) hσ.2.2.2).map Iso.symm) hσ.2.1.2⟩

private def prismRestriction {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (sL : EdgeClassStableUnderEquivalence SL) (sR : EdgeClassStableUnderEquivalence SR) :
    (selectedDiagrams (prismPredicate SL SR) : SSet.{u}) ⟶
      selectedDiagrams (liftingSquarePredicate SL SR) :=
  selectedPre _ _ (face 1 ▷ I) (prismLong_preserves sL sR)

private theorem prismCollapse_preserves {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR)
    (σ : (Δ[3] : SSet.{u}) ⟶ C) (hσ : tetraPredicate SL SR σ) :
    prismPredicate SL SR (prismCollapse ≫ σ) := by
  let A := squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι ≫ σ
  have h0 : row0 ≫ prismCollapse ≫ σ = stdSimplex.σ (1 : Fin 2) ≫ squareTop ≫ A := by
    rw [← Category.assoc, leftPrism_collapse]
    simp only [A, Category.assoc]
  have h1 : row1 ≫ prismCollapse ≫ σ = stdSimplex.σ (0 : Fin 2) ≫ squareBottom ≫ A := by
    rw [← Category.assoc, rightPrism_collapse]
    simp only [A, Category.assoc]
  change (face 2 ≫ (row0 ≫ prismCollapse ≫ σ) ∈ SL ∧
      face 0 ≫ (row0 ≫ prismCollapse ≫ σ) ∈ SR) ∧
    (face 2 ≫ (row1 ≫ prismCollapse ≫ σ) ∈ SL ∧
      face 0 ≫ (row1 ≫ prismCollapse ≫ σ) ∈ SR) ∧
    IsEquivalenceEdge (face 0 ≫ (row0 ≫ prismCollapse ≫ σ)) ∧
    IsEquivalenceEdge (face 2 ≫ (row1 ≫ prismCollapse ≫ σ))
  rw [h0, h1, (degeneracy_one_edges (squareTop ≫ A)).1,
    (degeneracy_one_edges (squareTop ≫ A)).2, (degeneracy_zero_edges (squareBottom ≫ A)).1,
    (degeneracy_zero_edges (squareBottom ≫ A)).2]
  exact ⟨⟨hσ.1, hR _ (isEquivalenceEdge_const _)⟩,
    ⟨hL _ (isEquivalenceEdge_const _), hσ.2⟩, isEquivalenceEdge_const _, isEquivalenceEdge_const _⟩

private theorem prismChain_preserves {C : SSet.{u}} {SL SR : Edges C}
    (σ : prism ⟶ C) (hσ : prismPredicate SL SR σ) :
    tetraPredicate SL SR (prismChain ≫ σ) := by
  have h0 : squareTop ≫ squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι ≫
      prismChain = face 2 ≫ row0.{u} := by
    rw [← triangle10_top, Category.assoc, triangle10_squareExtensionBoundaryIso_assoc]
    apply CartesianMonoidalCategory.hom_ext <;>
      apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have h1 : squareBottom ≫ squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι ≫
      prismChain = face 0 ≫ row1.{u} := by
    have eq : face 0 ≫ triangle01.{u} = squareBottom := by
      apply CartesianMonoidalCategory.hom_ext <;>
        apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
        intro i <;> fin_cases i <;> (with_unfolding_all rfl)
    rw [← eq, Category.assoc, triangle01_squareExtensionBoundaryIso_assoc]
    apply CartesianMonoidalCategory.hom_ext <;>
      apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  change (squareTop ≫ squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι ≫
      prismChain ≫ σ ∈ SL) ∧
    (squareBottom ≫ squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι ≫ prismChain ≫ σ ∈ SR)
  have k0 := congrArg (fun f ↦ f ≫ σ) h0
  have k1 := congrArg (fun f ↦ f ≫ σ) h1
  simp only [Category.assoc] at k0 k1
  rw [k0, k1]
  exact ⟨hσ.1.1, hσ.2.1.2⟩

private theorem triangleEdge_retract {C : SSet.{u}} {SL SR : Edges C}
    {e f : I ⟶ C} (r : IsEdgeRetract e f)
    (s : FunSpace I C ⟶ factorizationTriangles SL SR) (i : Fin 3) :
    IsEdgeRetract
      (face i ≫ (functionSpaceVertexEquiv T C).symm
        ((s.app (op ⦋0⦌) (arrowVertex e)).val))
      (face i ≫ (functionSpaceVertexEquiv T C).symm
        ((s.app (op ⦋0⦌) (arrowVertex f)).val)) := by
  obtain ⟨R⟩ := r
  let g := s ≫ triangleEdge i
  have RR := R.map (mapHomotopyCategory g)
  change Retract (HomotopyCategory.mk ((triangleEdge i).app _ (s.app _ (arrowVertex e))))
    (HomotopyCategory.mk ((triangleEdge i).app _ (s.app _ (arrowVertex f)))) at RR
  rw [triangleEdge_vertex, triangleEdge_vertex] at RR
  exact ⟨RR⟩

set_option maxHeartbeats 1300000 in
/-- Trivial Kan lifting of the original restriction makes both classes closed under
retracts in the homotopy category of the actual arrow quasicategory. -/
theorem retract_closed_of_trivialKanFibrations_factorizationLongEdge
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (sL : EdgeClassStableUnderEquivalence SL) (sR : EdgeClassStableUnderEquivalence SR)
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR)
    (hp : trivialKanFibrations (factorizationLongEdge SL SR)) :
    (∀ ⦃e f : I ⟶ C⦄, IsEdgeRetract e f → f ∈ SL → e ∈ SL) ∧
      (∀ ⦃e f : I ⟶ C⦄, IsEdgeRetract e f → f ∈ SR → e ∈ SR) := by
  let A := FunSpace I C
  let X : SSet.{u} := factorizationTriangles SL SR
  let p : X ⟶ A := factorizationLongEdge SL SR
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp p :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ hp
  have sq : CommSq (initial.to X) (initial.to A) p (𝟙 A) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨s⟩ := ((hr _ inferInstance).sq_hasLift sq).exists_lift
  let v (e : I ⟶ C) := s.l.app (op ⦋0⦌) (arrowVertex e)
  let σ (e : I ⟶ C) := (functionSpaceVertexEquiv T C).symm (v e).val
  have fL (e : I ⟶ C) : face 2 ≫ σ e ∈ SL :=
    ((mem_fullSubcategory_obj_zero _ _).1 (v e).property).1
  have fR (e : I ⟶ C) : face 0 ≫ σ e ∈ SR :=
    ((mem_fullSubcategory_obj_zero _ _).1 (v e).property).2
  have fEq (e : I ⟶ C) : face 1 ≫ σ e = e := by
    have h := ConcreteCategory.congr_hom (congr_app s.fac_right (op ⦋0⦌)) (arrowVertex e)
    change (triangleEdge 1).app _ (v e) = arrowVertex e at h
    rw [triangleEdge_vertex] at h
    simpa only [edgeOfArrowVertex_arrowVertex] using congrArg edgeOfArrowVertex h
  constructor
  · intro e f Re hf
    have le := rightFactor_equivalence_iff_of_trivialKanFibrations_factorizationLongEdge
      sL hR hp (σ e) (fL e) (fR e)
    have lf := rightFactor_equivalence_iff_of_trivialKanFibrations_factorizationLongEdge
      sL hR hp (σ f) (fL f) (fR f)
    rw [fEq] at le lf
    exact le.1 (isEquivalenceEdge_of_isEdgeRetract (triangleEdge_retract Re s.l 0) (lf.2 hf))
  · intro e f Re hf
    have le := leftFactor_equivalence_iff_of_trivialKanFibrations_factorizationLongEdge
      sR hL hp (σ e) (fL e) (fR e)
    have lf := leftFactor_equivalence_iff_of_trivialKanFibrations_factorizationLongEdge
      sR hL hp (σ f) (fL f) (fR f)
    rw [fEq] at le lf
    exact le.1 (isEquivalenceEdge_of_isEdgeRetract (triangleEdge_retract Re s.l 2) (lf.2 hf))

private theorem prism_row_vertex {C K : SSet.{u}} (F : prism ⊗ K ⟶ C)
    (i : Fin 2) (k : K _⦋0⦌) :
    (functionSpaceVertexEquiv T C).symm
      ((curry ((α_ T I K).inv ≫ F)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, k)) =
      (if i = 0 then row0 else row1) ≫ lift (𝟙 prism) (SSet.const k) ≫ F := by
  let x : (I ⊗ K) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm i, k)
  change (functionSpaceVertexEquiv T C).symm ((curry ((α_ T I K).inv ≫ F)).app _ x) = _
  rw [curry_vertex, ← Category.assoc]
  have hh : lift (𝟙 T) (SSet.const x) ≫ (α_ T I K).inv =
      (if i = 0 then row0 else row1) ≫ lift (𝟙 prism) (SSet.const k) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, associator_inv_fst_fst, lift_fst, Category.comp_id]
        fin_cases i <;> simp
      · simp only [Category.assoc, associator_inv_fst_snd, lift_fst, Category.comp_id]
        fin_cases i <;> with_unfolding_all rfl
    · simp [x, Category.assoc]
      let z : (I ⊗ K) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm i, k)
      change (SSet.const z : T ⟶ I ⊗ K) ≫ snd I K = SSet.const k
      rw [SSet.const_comp]
      rfl
  rw [hh, Category.assoc]

set_option maxHeartbeats 1400000 in
private theorem trivialKanFibrations_prismRestriction {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C} (sL : EdgeClassStableUnderEquivalence SL) (sR : EdgeClassStableUnderEquivalence SR)
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR)
    (hp : trivialKanFibrations (factorizationLongEdge SL SR)) :
    trivialKanFibrations (prismRestriction sL sR) := by
  have hp' : (MorphismProperty.monomorphisms SSet.{u}).rlp (factorizationLongEdge SL SR) :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ hp
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro K L m hm
  let : Mono m := hm
  refine ⟨fun {a b} sq ↦ ?_⟩
  let P := selectedDiagrams (prismPredicate SL SR)
  let Q := selectedDiagrams (liftingSquarePredicate SL SR)
  let A := uncurry (a ≫ P.ι)
  let B := uncurry (b ≫ Q.ι)
  have AB : (W ◁ m) ≫ B = ((face 1 ▷ I) ▷ K) ≫ A := by
    have e := congrArg (fun f ↦ f ≫ Q.ι) sq.w
    rw [Category.assoc, Category.assoc, prismRestriction, selectedPre_ι, ← Category.assoc a] at e
    have e' := congrArg uncurry e
    rw [uncurry_pre_app, uncurry_natural_left] at e'
    exact e'.symm
  let a' : I ⊗ K ⟶ factorizationTriangles SL SR :=
    Subcomplex.lift (curry ((α_ T I K).inv ≫ A)) (range_le_fullSubcategory_of_vertices _ _ (by
      rintro ⟨i,k⟩
      obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
      let σ := lift (𝟙 prism) (SSet.const k) ≫ A
      have hσ : prismPredicate SL SR σ := by
        have h := (mem_fullSubcategory_obj_zero _ _).1 (a.app (op ⦋0⦌) k).property
        rw [diagramObjects, show HomotopyCategory.objEquiv (HomotopyCategory.mk
          (a.app (op ⦋0⦌) k).val) = (a ≫ P.ι).app (op ⦋0⦌) k by rfl,
          ← curry_uncurry (a ≫ P.ι), curry_vertex] at h
        exact h
      let τ := (functionSpaceVertexEquiv T C).symm
        ((curry ((α_ T I K).inv ≫ A)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j, k))
      change face 2 ≫ τ ∈ SL ∧ face 0 ≫ τ ∈ SR
      dsimp only [τ]
      rw [prism_row_vertex]
      fin_cases j
      · exact hσ.1
      · exact hσ.2.1))
  have ha' : a' ≫ (factorizationTriangles SL SR).ι = curry ((α_ T I K).inv ≫ A) :=
    Subcomplex.lift_ι _ _
  let b' := curry ((α_ I I L).inv ≫ B)
  have sq' : CommSq a' (I ◁ m) (factorizationLongEdge SL SR) b' := by
    constructor
    apply uncurry_injective
    change uncurry ((a' ≫ (factorizationTriangles SL SR).ι) ≫ (pre (face 1)).app C) =
      uncurry ((I ◁ m) ≫ b')
    rw [ha', uncurry_pre_app, uncurry_curry, associator_inv_naturality_left_assoc,
      uncurry_natural_left]
    dsimp only [b']
    rw [uncurry_curry, associator_inv_naturality_right_assoc, AB]
  obtain ⟨l⟩ := ((hp' _ ((tensorLeft I).map_mono m)).sq_hasLift sq').exists_lift
  let A' := uncurry (l.l ≫ (factorizationTriangles SL SR).ι)
  let D := (α_ T I L).hom ≫ A'
  have out : ((face 1 ▷ I) ▷ L) ≫ D = B := by
    have e := congrArg uncurry l.fac_right
    change uncurry ((l.l ≫ (factorizationTriangles SL SR).ι) ≫ (pre (face 1)).app C) =
      uncurry b' at e
    dsimp only [b'] at e
    rw [uncurry_pre_app, uncurry_curry] at e
    change (face 1 ▷ (I ⊗ L)) ≫ A' = _ at e
    dsimp only [D]
    rw [associator_naturality_left_assoc, e, Iso.hom_inv_id_assoc]
  have hRange : Subcomplex.range (curry D) ≤ P := by
    apply range_le_fullSubcategory_of_vertices
    intro t
    let σ := lift (𝟙 prism) (SSet.const t) ≫ D
    have hσ := curry_vertex D t
    change prismPredicate SL SR
      ((functionSpaceVertexEquiv prism C).symm ((curry D).app (op ⦋0⦌) t))
    rw [hσ]
    change prismPredicate SL SR σ
    have hRows (j : Fin 2) :
        (face 2 ≫ (if j = 0 then row0 else row1) ≫ σ ∈ SL) ∧
          (face 0 ≫ (if j = 0 then row0 else row1) ≫ σ ∈ SR) := by
      have h := (mem_fullSubcategory_obj_zero _ _
        ).1 (l.l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j, t)).property
      let τ := (functionSpaceVertexEquiv T C).symm
        ((l.l ≫ (factorizationTriangles SL SR).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j, t))
      change (face 2 ≫ τ ∈ SL) ∧ (face 0 ≫ τ ∈ SR) at h
      have eq : curry ((α_ T I L).inv ≫ D) = l.l ≫ (factorizationTriangles SL SR).ι := by
        dsimp only [D, A']
        rw [Iso.inv_hom_id_assoc, curry_uncurry]
      dsimp only [τ] at h
      rw [← eq, prism_row_vertex] at h
      exact h
    have h0 := hRows 0
    have h1 := hRows 1
    simp only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at h1
    have hB := (mem_fullSubcategory_obj_zero _ _).1 (b.app (op ⦋0⦌) t).property
    let τ := lift (𝟙 W) (SSet.const t) ≫ B
    have hτ : liftingSquarePredicate SL SR τ := by
      change liftingSquarePredicate SL SR
        ((functionSpaceVertexEquiv W C).symm ((b ≫ Q.ι).app (op ⦋0⦌) t)) at hB
      rwa [← curry_uncurry (b ≫ Q.ι), curry_vertex] at hB
    have hτ' : τ = (face 1 ▷ I) ≫ σ := by
      dsimp only [τ, σ]
      rw [← out, ← Category.assoc, lift_whiskerRight, Category.id_comp]
      rw [← Category.assoc (face 1 ▷ I), comp_lift, Category.comp_id, SSet.comp_const]
    change squareTop ≫ τ ∈ SL ∧ squareBottom ≫ τ ∈ SR at hτ
    rw [hτ', ← Category.assoc squareTop, ← Category.assoc squareBottom, squareTop_prismLong,
      squareBottom_prismLong, Category.assoc, Category.assoc] at hτ
    exact ⟨h0, h1,
      (rightFactor_equivalence_iff_of_trivialKanFibrations_factorizationLongEdge sL hR hp
        (row0 ≫ σ) h0.1 h0.2).2 hτ.1,
      (leftFactor_equivalence_iff_of_trivialKanFibrations_factorizationLongEdge sR hL hp
        (row1 ≫ σ) h1.1 h1.2).2 hτ.2⟩
  let l' := Subcomplex.lift (curry D) hRange
  have hl' : l' ≫ P.ι = curry D := Subcomplex.lift_ι _ _
  refine CommSq.HasLift.mk' ⟨l', ?_, ?_⟩
  · apply (cancel_mono P.ι).1
    rw [Category.assoc, hl', ← curry_natural_left]
    have e := congrArg (fun g ↦ uncurry (g ≫ (factorizationTriangles SL SR).ι)) l.fac_left
    rw [Category.assoc, uncurry_natural_left, ha', uncurry_curry] at e
    change (T ◁ (I ◁ m)) ≫ A' = _ at e
    dsimp only [D, A]
    rw [associator_naturality_right_assoc, e, Iso.hom_inv_id_assoc, curry_uncurry]
  · apply (cancel_mono Q.ι).1
    rw [Category.assoc, prismRestriction, selectedPre_ι, ← Category.assoc l', hl',
      curry_pre_app, out]
    exact curry_uncurry _

private def raisePrismRow : prism.{u} ⟶ T :=
  ordinalProductMap ⟨fun p ↦ max p.1 p.2.castSucc, fun _ _ h ↦ max_le_max h.1 h.2⟩

private def lowerPrismRow : prism.{u} ⟶ T :=
  ordinalProductMap ⟨fun p ↦ min p.1 p.2.succ, fun _ _ h ↦ min_le_min h.1 (Fin.succ_le_succ_iff.2 h.2)⟩

private def prismUpper : prism.{u} ⟶ prism :=
  lift raisePrismRow (snd T I)

private def prismRaise : prism.{u} ⊗ I ⟶ prism :=
  let r := fst prism I ≫ fst T I
  let c := fst prism I ≫ snd T I
  let t := snd prism I
  lift (lift r (lift c t ≫ intervalMin) ≫ raisePrismRow) c

private def prismLower : prism.{u} ⊗ I ⟶ prism :=
  let r := fst prism I ≫ fst T I
  let c := fst prism I ≫ snd T I
  let t := snd prism I
  lift (lift r (lift c t ≫ intervalMax) ≫ lowerPrismRow) c

private theorem prismRaise_zero :
    (SSet.ι₀ : prism.{u} ⟶ prism ⊗ I) ≫ prismRaise = 𝟙 prism := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a,b⟩
    apply stdSimplex.ext
    intro k
    change max (a k) (min (b k) 0).castSucc = a k
    exact (show ∀ x : Fin 3, ∀ y : Fin 2, max x (min y 0).castSucc = x by decide) _ _
  · rfl

private theorem prismRaise_one :
    (SSet.ι₁ : prism.{u} ⟶ prism ⊗ I) ≫ prismRaise = prismUpper := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a,b⟩
    apply stdSimplex.ext
    intro k
    change max (a k) (min (b k) 1).castSucc = max (a k) (b k).castSucc
    exact (show ∀ x : Fin 3, ∀ y : Fin 2, max x (min y 1).castSucc = max x y.castSucc by decide) _ _
  · rfl

private theorem prismLower_one :
    (SSet.ι₁ : prism.{u} ⟶ prism ⊗ I) ≫ prismLower ≫ prismUpper = prismUpper := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a,b⟩
    apply stdSimplex.ext
    intro k
    change max (min (a k) (max (b k) 1).succ) (b k).castSucc = max (a k) (b k).castSucc
    exact (show ∀ x : Fin 3, ∀ y : Fin 2, max (min x (max y 1).succ) y.castSucc = max x y.castSucc by
      decide) _ _
  · rfl

private theorem prismLower_zero :
    (SSet.ι₀ : prism.{u} ⟶ prism ⊗ I) ≫ prismLower ≫ prismUpper =
      prismCollapse ≫ prismChain := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a,b⟩
    apply stdSimplex.ext
    intro k
    change max (min (a k) (max (b k) 0).succ) (b k).castSucc =
      (SimplexCategory.σ (1 : Fin 3)).toOrderHom
        (if b k = 0 then (if a k = 0 then 0 else 1) else (if a k = 2 then 3 else 2))
    exact (show ∀ x : Fin 3, ∀ y : Fin 2, max (min x (max y 0).succ) y.castSucc =
      (SimplexCategory.σ (1 : Fin 3)).toOrderHom
        (if y = 0 then (if x = 0 then 0 else 1) else (if x = 2 then 3 else 2)) by decide) _ _
  · apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a,b⟩
    apply stdSimplex.ext
    intro k
    change b k = (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.σ (0 : Fin 3)).toOrderHom
        (if b k = 0 then (if a k = 0 then 0 else 1) else (if a k = 2 then 3 else 2)))
    exact (show ∀ x : Fin 3, ∀ y : Fin 2, y = (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.σ (0 : Fin 3)).toOrderHom
        (if y = 0 then (if x = 0 then 0 else 1) else (if x = 2 then 3 else 2))) by decide) _ _

private theorem prismRaise_component (i : Fin 3) (j : Fin 2) :
    lift (SSet.const (Y := prism.{u}) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j))
        (𝟙 I) ≫ prismRaise =
      if i = 0 ∧ j = 1 then face 2 ≫ row1 else
        SSet.const (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) := by
  fin_cases i <;> fin_cases j <;>
    apply CartesianMonoidalCategory.hom_ext <;>
    apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;>
    intro k <;> fin_cases k <;> (with_unfolding_all rfl)

private theorem prismLower_component (i : Fin 3) (j : Fin 2) :
    lift (SSet.const (Y := prism.{u}) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j))
        (𝟙 I) ≫ prismLower ≫ prismUpper =
      if i = 2 ∧ j = 0 then face 0 ≫ row0 else
        SSet.const (stdSimplex.obj₀Equiv.symm (max i j.castSucc), stdSimplex.obj₀Equiv.symm j) := by
  fin_cases i <;> fin_cases j <;>
    apply CartesianMonoidalCategory.hom_ext <;>
    apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;>
    intro k <;> fin_cases k <;> (with_unfolding_all rfl)

private theorem prismUpper_preserves {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (σ : prism ⟶ C) (hσ : prismPredicate SL SR σ) : prismPredicate SL SR (prismUpper ≫ σ) := by
  have h0 : row0.{u} ≫ prismUpper = row0 := by
    apply CartesianMonoidalCategory.hom_ext <;>
      apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have h1 : row1.{u} ≫ prismUpper = stdSimplex.σ (0 : Fin 2) ≫ face 0 ≫ row1 := by
    apply CartesianMonoidalCategory.hom_ext <;>
      apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have h0' : row0 ≫ prismUpper ≫ σ = row0 ≫ σ := by rw [← Category.assoc, h0]
  have h1' : row1 ≫ prismUpper ≫ σ = stdSimplex.σ (0 : Fin 2) ≫ face 0 ≫ row1 ≫ σ := by
    rw [← Category.assoc, h1]
    simp only [Category.assoc]
  change (face 2 ≫ (row0 ≫ prismUpper ≫ σ) ∈ SL ∧ face 0 ≫ (row0 ≫ prismUpper ≫ σ) ∈ SR) ∧
    (face 2 ≫ (row1 ≫ prismUpper ≫ σ) ∈ SL ∧ face 0 ≫ (row1 ≫ prismUpper ≫ σ) ∈ SR) ∧
    IsEquivalenceEdge (face 0 ≫ (row0 ≫ prismUpper ≫ σ)) ∧
    IsEquivalenceEdge (face 2 ≫ (row1 ≫ prismUpper ≫ σ))
  rw [h0', h1', (degeneracy_zero_edges (face 0 ≫ row1 ≫ σ)).1,
    (degeneracy_zero_edges (face 0 ≫ row1 ≫ σ)).2]
  exact ⟨hσ.1, ⟨hL _ (isEquivalenceEdge_const _), hσ.2.1.2⟩,
    hσ.2.2.1, isEquivalenceEdge_const _⟩

private def tetraToPrism {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR) :
    (selectedDiagrams (tetraPredicate SL SR) : SSet.{u}) ⟶ selectedDiagrams (prismPredicate SL SR) :=
  selectedPre _ _ prismCollapse (prismCollapse_preserves hL hR)

private def prismToTetra {C : SSet.{u}} {SL SR : Edges C} :
    (selectedDiagrams (prismPredicate SL SR) : SSet.{u}) ⟶ selectedDiagrams (tetraPredicate SL SR) :=
  selectedPre _ _ prismChain prismChain_preserves

set_option maxHeartbeats 1500000 in
private theorem categoricalEquivalences_tetraToPrism {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C}
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR) :
    categoricalEquivalences (tetraToPrism hL hR) := by
  let P := prismPredicate SL SR
  let V := selectedDiagrams P
  let : (FunSpace prism C).Quasicategory := quasicategory_ihom prism C
  let : (FunSpace (Δ[3] : SSet.{u}) C).Quasicategory := quasicategory_ihom Δ[3] C
  refine (categoricalEquivalences_iff_exists_inverse _).2 ⟨prismToTetra, ?_, ?_⟩
  · have h : tetraToPrism hL hR ≫ prismToTetra = 𝟙 _ := by
      apply (cancel_mono (selectedDiagrams (tetraPredicate SL SR)).ι).1
      rw [Category.assoc, tetraToPrism, prismToTetra, selectedPre_ι, ← Category.assoc,
        selectedPre_ι, Category.assoc, ← NatTrans.comp_app, ← pre_map, prismChain_collapse,
        pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
    rw [h]
  · let up : (V : SSet.{u}) ⟶ V := selectedPre P P prismUpper (prismUpper_preserves hL)
    have hA : functionSpaceIsoClass (𝟙 (V : SSet.{u})) = functionSpaceIsoClass up := by
      apply functionSpaceIsoClass_eq_of_diagramDeformation (diagramObjects P) prismRaise
        (𝟙 prism) prismUpper prismRaise_zero prismRaise_one
      · rw [pre_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
      · exact selectedPre_ι _ _ _ _
      · intro σ hσ
        have hs := (diagramObjects_iff P σ).1 hσ
        rintro ⟨x,y⟩
        obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
        obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
        rw [← Category.assoc, prismRaise_component]
        split
        · simpa only [Category.assoc] using hs.2.2.2
        · let v : prism.{u} _⦋0⦌ := (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
          change IsEquivalenceEdge (SSet.const v ≫ σ)
          rw [SSet.const_comp]
          exact isEquivalenceEdge_const _
    refine Eq.trans ?_ hA.symm
    apply functionSpaceIsoClass_eq_of_diagramDeformation (diagramObjects P) (prismLower ≫ prismUpper)
      (prismCollapse ≫ prismChain) prismUpper prismLower_zero prismLower_one
    · rw [Category.assoc, tetraToPrism, selectedPre_ι, ← Category.assoc, prismToTetra,
        selectedPre_ι, Category.assoc, pre_map, NatTrans.comp_app]
    · exact selectedPre_ι _ _ _ _
    · intro σ hσ
      have hs := (diagramObjects_iff P σ).1 hσ
      rintro ⟨x,y⟩
      obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      let a : prism.{u} _⦋0⦌ := (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
      change IsEquivalenceEdge (lift (SSet.const a) (𝟙 I) ≫ (prismLower ≫ prismUpper) ≫ σ)
      have he := congrArg (fun k ↦ k ≫ σ) (prismLower_component.{u} i j)
      simp only [Category.assoc] at he
      rw [Category.assoc prismLower prismUpper σ]
      change IsEquivalenceEdge (lift (SSet.const (Y := prism)
        (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)) (𝟙 I) ≫
        prismLower ≫ prismUpper ≫ σ)
      rw [he]
      split
      · simpa only [Category.assoc] using hs.2.2.1
      · let v : prism.{u} _⦋0⦌ :=
          (stdSimplex.obj₀Equiv.symm (max i j.castSucc), stdSimplex.obj₀Equiv.symm j)
        change IsEquivalenceEdge (SSet.const v ≫ σ)
        rw [SSet.const_comp]
        exact isEquivalenceEdge_const _

private abbrev tetraSquareInclusion : (W : SSet.{u}) ⟶ Δ[3] :=
  squareExtensionBoundaryIso.hom ≫ squareExtensionBoundary.ι

private def tetraRestriction {C : SSet.{u}} {SL SR : Edges C} :
    (selectedDiagrams (tetraPredicate SL SR) : SSet.{u}) ⟶
      selectedDiagrams (liftingSquarePredicate SL SR) :=
  selectedPre _ _ tetraSquareInclusion (fun _ h ↦ h)

private theorem isPullback_tetraRestriction {C : SSet.{u}} {SL SR : Edges C} :
    IsPullback (tetraRestriction (SL := SL) (SR := SR)) (selectedDiagrams (tetraPredicate SL SR)).ι
      (selectedDiagrams (liftingSquarePredicate SL SR)).ι ((pre tetraSquareInclusion).app C) := by
  let P := selectedDiagrams (tetraPredicate SL SR)
  let Q := selectedDiagrams (liftingSquarePredicate SL SR)
  let f := (pre tetraSquareInclusion).app C
  let p := tetraRestriction (SL := SL) (SR := SR)
  have w : p ≫ Q.ι = P.ι ≫ f := selectedPre_ι _ _ _ _
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w (fun c ↦ ?_) ?_ ?_ ?_)
  · apply Subcomplex.lift c.snd
    apply range_le_fullSubcategory_of_vertices
    intro v
    have h := ConcreteCategory.congr_hom (congr_app c.condition (op ⦋0⦌)) v
    have he := (mem_fullSubcategory_obj_zero _ _).1 (c.fst.app (op ⦋0⦌) v).property
    change (c.fst.app _ v).val = f.app _ (c.snd.app _ v) at h
    rw [h] at he
    change liftingSquarePredicate SL SR
      ((functionSpaceVertexEquiv W C).symm (f.app _ (c.snd.app _ v))) at he
    rw [vertexEquiv_pre] at he
    exact he
  · intro c
    apply (cancel_mono Q.ι).1
    rw [Category.assoc, w, ← Category.assoc, Subcomplex.lift_ι, c.condition]
  · intro c
    exact Subcomplex.lift_ι _ _
  · intro c m _ hm
    exact (cancel_mono P.ι).1 (hm.trans (Subcomplex.lift_ι _ _).symm)

private theorem tetraToPrism_comp_restrict {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (sL : EdgeClassStableUnderEquivalence SL) (sR : EdgeClassStableUnderEquivalence SR)
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR) :
    tetraToPrism hL hR ≫ prismRestriction sL sR = tetraRestriction := by
  apply (cancel_mono (selectedDiagrams (liftingSquarePredicate SL SR)).ι).1
  rw [Category.assoc, prismRestriction, selectedPre_ι, ← Category.assoc, tetraToPrism,
    selectedPre_ι, Category.assoc, ← NatTrans.comp_app, ← pre_map, square_prismCollapse,
    tetraRestriction, selectedPre_ι]

set_option maxHeartbeats 1400000 in
/-- The strict fiber over the original square is simplicially contractible whenever its
opposite vertical sides lie in the specified left and right classes. -/
theorem contractible_squareExtensionFiber_of_factorizationLongEdge {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C} (sL : EdgeClassStableUnderEquivalence SL) (sR : EdgeClassStableUnderEquivalence SR)
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR)
    (hp : trivialKanFibrations (factorizationLongEdge SL SR))
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (hf : squareTop ≫ squareExtensionBoundaryIso.hom ≫ σ ∈ SL)
    (hg : squareBottom ≫ squareExtensionBoundaryIso.hom ≫ σ ∈ SR) :
    HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from (squareExtensionFiber σ)) := by
  let Q := selectedDiagrams (liftingSquarePredicate SL SR)
  let V := selectedDiagrams (tetraPredicate SL SR)
  let q := prismRestriction sL sR
  let p : (V : SSet.{u}) ⟶ Q := tetraRestriction
  let p₀ := (pre squareExtensionBoundary.ι).app C
  let z₀ := curry (fst (squareExtensionBoundary : SSet.{u}) Δ[0] ≫ σ)
  let z := curry (fst W Δ[0] ≫ squareExtensionBoundaryIso.hom ≫ σ)
  have hZ : z₀ ≫ (pre squareExtensionBoundaryIso.hom).app C = z := by
    rw [curry_pre_app, whiskerRight_fst_assoc]
  have hVert : liftingSquarePredicate SL SR (squareExtensionBoundaryIso.hom ≫ σ) := ⟨hf,hg⟩
  have hZr : Subcomplex.range z ≤ Q := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let ω := squareExtensionBoundaryIso.hom ≫ σ
    have h := curry_vertex (fst W (Δ[0] : SSet.{u}) ≫ ω) x
    have h' : lift (𝟙 W) (SSet.const x) ≫ fst W Δ[0] ≫ ω = ω := lift_fst_assoc _ _ _
    change liftingSquarePredicate SL SR ((functionSpaceVertexEquiv W C).symm (z.app _ x))
    rw [show _ = ω from h.trans h']
    exact hVert
  let b : (Δ[0] : SSet.{u}) ⟶ Q := Subcomplex.lift z hZr
  have hb : b ≫ Q.ι = z := Subcomplex.lift_ι _ _
  let E := squareExtensionFiber σ
  let ep := pullback.fst p₀ z₀
  let ez := pullback.snd p₀ z₀
  have hh : ep ≫ (pre tetraSquareInclusion).app C = ez ≫ b ≫ Q.ι := by
    rw [pre_map, NatTrans.comp_app, ← Category.assoc, pullback.condition, Category.assoc, hZ, hb]
  have chart : IsPullback p V.ι Q.ι ((pre tetraSquareInclusion).app C) :=
    isPullback_tetraRestriction
  let ev := chart.lift (ez ≫ b) ep (by simpa only [Category.assoc] using hh.symm)
  have evp : ev ≫ p = ez ≫ b := chart.lift_fst _ _ _
  have evi : ev ≫ V.ι = ep := chart.lift_snd _ _ _
  let preIso : FunSpace (squareExtensionBoundary : SSet.{u}) C ≅ FunSpace W C :=
    { hom := (pre squareExtensionBoundaryIso.hom).app C
      inv := (pre squareExtensionBoundaryIso.inv).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app] }
  let : IsIso ((pre squareExtensionBoundaryIso.hom).app C) := preIso.isIso_hom
  have pb : IsPullback ez ev b p := by
    refine IsPullback.of_isLimit' ⟨evp.symm⟩ (PullbackCone.IsLimit.mk evp.symm
      (fun c ↦ pullback.lift (c.snd ≫ V.ι) c.fst ?_) ?_ ?_ ?_)
    · apply (cancel_mono ((pre squareExtensionBoundaryIso.hom).app C)).1
      rw [Category.assoc c.fst, hZ, ← hb, Category.assoc]
      rw [← NatTrans.comp_app, ← pre_map,
        Category.assoc, ← chart.w, ← Category.assoc c.snd, ← c.condition, Category.assoc]
    · intro c
      exact pullback.lift_snd _ _ _
    · intro c
      apply chart.hom_ext
      · rw [Category.assoc, evp, ← Category.assoc, pullback.lift_snd, c.condition]
      · rw [Category.assoc, evi, pullback.lift_fst]
    · intro c m hm₁ hm₂
      apply pullback.hom_ext
      · change m ≫ ep = _
        rw [← evi, ← Category.assoc, hm₂, pullback.lift_fst]
      · rw [hm₁, pullback.lift_snd]
  let R := pullback b q
  let r := tetraToPrism hL hR
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_prismRestriction sL sR hL hR hp
  have : (FunSpace W C).Quasicategory := quasicategory_ihom W C
  let : (Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_stdSimplex_zero
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    ((LeanFormalizations.Quasicategories.kanComplex_iff_quasicategory_and_isGroupoid _).1
      (inferInstance : (Δ[0] : SSet.{u}).KanComplex)).1
  have hi : quasicategoryIsofibrations q := by
    rw [quasicategoryIsofibrations_iff]
    exact ⟨(innerFibration_iff q).2 (MorphismProperty.antitone_rlp
      (fun _ _ _ h ↦ by rcases h with ⟨_, _, _⟩; infer_instance) q hq), hq _ (stdSimplex.isTerminalObj₀.mono_from _)⟩
  have hj : quasicategoryIsofibrations p :=
    quasicategoryIsofibrations.of_isPullback chart.flip
      (quasicategoryIsofibrations_pre_of_mono tetraSquareInclusion C)
  have rs : r ≫ q = p := tetraToPrism_comp_restrict sL sR hL hR
  let e : E ⟶ R := pullback.lift ez (ev ≫ r) (by rw [Category.assoc, rs, evp])
  have he : categoricalEquivalences e :=
    categoricalEquivalences_of_pullbackMap pb (IsPullback.of_hasPullback b q) hj hi
      (by simp) (by rw [Category.comp_id]; exact rs.symm)
      (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)
      (show categoricalEquivalences r from categoricalEquivalences_tetraToPrism hL hR)
      (by simp [e]) (by simp [e])
  have hr : categoricalEquivalences (pullback.fst b q) :=
    categoricalEquivalence_of_rlp_monomorphisms
      ((MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback b q).flip hq)
  have hcat : categoricalEquivalences (stdSimplex.isTerminalObj₀.from E) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from E) (e ≫ pullback.fst b q)]
    exact categoricalEquivalences.comp_mem _ _ he hr
  let : E.KanComplex := squareExtensionFiber_kanComplex σ
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hcat

/-! ## Comparison with the Book iterated slice -/

local notation "Pt" => (Δ[0] : SSet)

private abbrev bookFrameAssoc (K : SSet.{u}) :
    frame.obj K ≅ simplicialJoin Pt (simplicialJoin K Pt) :=
  simplicialJoinAssociator (Pt : SSet.{u}) K Pt

private abbrev underPoint {C : SSet.{u}} (a : C _⦋0⦌) :=
  simplicialUndercategory (SSet.const a : Pt ⟶ C)

private abbrev underOverPoint {C : SSet.{u}} {a : C _⦋0⦌} (y : (underPoint a) _⦋0⦌) :=
  simplicialOvercategory (SSet.const y : Pt ⟶ underPoint a)

private abbrev diagonalFrame {C : SSet.{u}} (a : C _⦋0⦌) (y : (underPoint a) _⦋0⦌) :=
  (simplicialUndercategoryVertexEquiv (SSet.const a) y).val

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private def underOverFrameEquiv {C K : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) :
    (K ⟶ underOverPoint y) ≃ {d : frame.obj K ⟶ C // frameLeft K ≫ d = diagonalFrame a y} := by
  let E := doubleSliceHomEquiv a y K
  let A := bookFrameAssoc K
  have hleft : frameLeft K ≫ A.hom =
      simplicialJoinBifunctor.map (𝟙 (Pt : SSet.{u}) ×ₘ simplicialJoinInr K Pt) :=
    simplicialJoinMapInl_comp_associator _ _ _
  refine E.trans
    { toFun := fun t ↦ ⟨A.hom ≫ t.val, ?_⟩
      invFun := fun t ↦ ⟨A.inv ≫ t.val, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [← Category.assoc, hleft]
    exact t.property.2
  · have h := congrArg (simplicialJoinInl (Pt : SSet.{u}) Pt ≫ ·) t.property
    have hi : simplicialJoinInl (Pt : SSet.{u}) Pt ≫ frameLeft K =
        simplicialJoinInl Pt K ≫ simplicialJoinInl (simplicialJoin Pt K) Pt := by
      change simplicialJoinInl Pt Pt ≫ simplicialJoinBifunctor.map
        (simplicialJoinInl (Pt : SSet.{u}) K ×ₘ 𝟙 (Pt : SSet.{u})) = _
      rw [HigherToposTheory.simplicialJoinInl_naturality]
    rw [← Category.assoc, hi, Category.assoc] at h
    have h' : simplicialJoinInl (simplicialJoin Pt K) Pt ≫ A.hom =
        simplicialJoinBifunctor.map (𝟙 (Pt : SSet.{u}) ×ₘ simplicialJoinInl K Pt) :=
      simplicialJoinInl_comp_associator _ _ _
    have hh : simplicialJoinInl Pt (simplicialJoin K Pt) ≫ A.inv =
        simplicialJoinInl Pt K ≫ simplicialJoinInl (simplicialJoin Pt K) Pt := by
      apply (cancel_mono A.hom).1
      rw [Category.assoc, A.inv_hom_id, Category.comp_id, Category.assoc, h',
        HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp]
    rw [← Category.assoc, hh, Category.assoc]
    exact h.trans (simplicialUndercategoryVertexEquiv (SSet.const a) y).property
  · rw [← Category.assoc, ← hleft]
    simpa only [Category.assoc, A.hom_inv_id_assoc] using t.property
  · intro t
    apply Subtype.ext
    simp only [Iso.inv_hom_id_assoc]
  · intro t
    apply Subtype.ext
    simp only [Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem underOverFrameEquiv_naturality {C K L : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (i : K ⟶ L) (v : L ⟶ underOverPoint y) :
    (underOverFrameEquiv a y (i ≫ v)).val = frameMap i ≫ (underOverFrameEquiv a y v).val := by
  change _ ≫ (doubleSliceHomEquiv a y K (i ≫ v)).val =
    frameMap i ≫ _ ≫ (doubleSliceHomEquiv a y L v).val
  rw [doubleSliceHomEquiv_naturality, ← Category.assoc, ← Category.assoc (frameMap i)]
  exact congrArg (fun k ↦ k ≫ (doubleSliceHomEquiv a y L v).val)
    (simplicialJoinAssociator_naturality (𝟙 (Pt : SSet.{u})) i (𝟙 (Pt : SSet.{u}))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem frameStd_zero_left :
    face 2 ≫ (frameStd.{u} 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinInl
        (simplicialJoin (Pt : SSet.{u}) Pt) Pt := by
  apply (cancel_mono (frameStd 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ = (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinInl (simplicialJoin Pt Pt) Pt ≫
    simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Pt : SSet.{u})) ≫
    (simplicialJoinStdIso 1 0).hom
  rw [← Category.assoc (simplicialJoinInl _ _), HigherToposTheory.simplicialJoinInl_naturality,
    Category.assoc, Iso.inv_hom_id_assoc, HigherToposTheory.simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem frameStd_zero_right :
    face 0 ≫ (frameStd.{u} 0).inv ≫ (bookFrameAssoc (Pt : SSet.{u})).hom =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinInr
        (Pt : SSet.{u}) (simplicialJoin Pt Pt) := by
  have hj : simplicialJoinBifunctor.map
      (simplicialJoinInr (Pt : SSet.{u}) Pt ×ₘ 𝟙 (Pt : SSet.{u})) ≫
        (bookFrameAssoc (Pt : SSet.{u})).hom =
      simplicialJoinInr (Pt : SSet.{u}) (simplicialJoin Pt Pt) :=
    simplicialJoinMapInr_comp_associator _ _ _
  have e : face 0 ≫ (frameStd.{u} 0).inv = (simplicialJoinStdIso 0 0).inv ≫
      jmap (simplicialJoinInr (Pt : SSet.{u}) Pt) (𝟙 (Pt : SSet.{u})) := by
    apply (cancel_mono (frameStd 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change _ = ((simplicialJoinStdIso 0 0).inv ≫
      jmap (simplicialJoinInr (Pt : SSet.{u}) Pt) (𝟙 (Pt : SSet.{u}))) ≫
      jmap (simplicialJoinStdIso 0 0).hom (𝟙 (Pt : SSet.{u})) ≫ (simplicialJoinStdIso 1 0).hom
    rw [Category.assoc, jmap_comp_assoc, HigherToposTheory.simplicialJoinStdIso_inr, Category.id_comp]
    have hn := HigherToposTheory.simplicialJoinStdIso_naturality.{u}
      (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌)
    rw [show stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Pt : SSet.{u}) from CategoryTheory.Functor.map_id _ _] at hn
    change jmap (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌))
      (𝟙 (Pt : SSet.{u})) ≫ (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ _ at hn
    rw [hn, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  rw [← Category.assoc, e, Category.assoc, hj]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem underOverFrame_leftEdge {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v : (underOverPoint y) _⦋0⦌) :
    face 2 ≫ (frameStd 0).inv ≫ (underOverFrameEquiv a y (SSet.const v : Pt ⟶ _)).val =
      (simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv (SSet.const a)
          ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) v)).val := by
  let c : Pt ⟶ underOverPoint y := SSet.const v
  let e := (simplicialOvercategoryHomEquiv (SSet.const y) Pt c).val
  have hπ : simplicialJoinInl Pt Pt ≫ e =
      (SSet.const ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) v) :
        Pt ⟶ underPoint a) := by
    rw [← simplicialOvercategoryProjection_homEquiv (SSet.const y) c, SSet.const_comp]
  rw [← Category.assoc (face 2), frameStd_zero_left, Category.assoc]
  change (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinInl (simplicialJoin Pt Pt) Pt ≫
      (bookFrameAssoc (Pt : SSet.{u})).hom ≫
        (simplicialUndercategoryHomEquiv (SSet.const a) (simplicialJoin Pt Pt) e).val = _
  have hj : simplicialJoinInl (simplicialJoin Pt Pt) Pt ≫
      (bookFrameAssoc (Pt : SSet.{u})).hom =
      simplicialJoinBifunctor.map (𝟙 (Pt : SSet.{u}) ×ₘ simplicialJoinInl Pt Pt) :=
    simplicialJoinInl_comp_associator _ _ _
  have hh := congrArg (fun f ↦ (simplicialJoinStdIso 0 0).inv ≫ f ≫
    (simplicialUndercategoryHomEquiv (SSet.const a) (simplicialJoin Pt Pt) e).val) hj
  simp only [Category.assoc] at hh
  rw [hh, ← simplicialUndercategoryHomEquiv_naturality, hπ]
  have hV : (SSet.const ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) v) :
      Pt ⟶ underPoint a) = SSet.yonedaEquiv.symm _ := (SSet.yonedaEquiv_symm_zero _).symm
  have he := congrArg (fun k : Pt ⟶ underPoint a ↦
    (simplicialUndercategoryHomEquiv (SSet.const a) Pt k).val) hV
  exact congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·)
    (he.trans (simplicialUndercategoryVertexEquiv_apply_val _ _).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem underOverFrame_rightEdge {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v : (underOverPoint y) _⦋0⦌) :
    face 0 ≫ (frameStd 0).inv ≫ (underOverFrameEquiv a y (SSet.const v : Pt ⟶ _)).val =
      overcategoryVertexToEdge y v ≫ simplicialUndercategoryProjection (SSet.const a) := by
  let c : Pt ⟶ underOverPoint y := SSet.const v
  let e := (simplicialOvercategoryHomEquiv (SSet.const y) Pt c).val
  change face 0 ≫ (frameStd 0).inv ≫ (bookFrameAssoc (Pt : SSet.{u})).hom ≫
    (simplicialUndercategoryHomEquiv (SSet.const a) (simplicialJoin Pt Pt) e).val = _
  have h := congrArg (fun f ↦ f ≫
    (simplicialUndercategoryHomEquiv (SSet.const a) (simplicialJoin Pt Pt) e).val)
    frameStd_zero_right.{u}
  simp only [Category.assoc] at h
  rw [h, ← simplicialUndercategoryProjection_homEquiv (SSet.const a) e, overcategoryVertexToEdge,
    Category.assoc]
  have hc : c = SSet.yonedaEquiv.symm v := (SSet.yonedaEquiv_symm_zero v).symm
  have he : e = (simplicialOvercategoryVertexEquiv (SSet.const y) v).val := by
    dsimp only [e]
    rw [hc, simplicialOvercategoryVertexEquiv_apply_val]
  rw [he]

set_option maxHeartbeats 1200000 in
private theorem frameStd_zero_diagonal :
    face 1 ≫ (frameStd.{u} 0).inv = (simplicialJoinStdIso 0 0).inv ≫ frameLeft Pt := by
  apply (cancel_mono (frameStd 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ = (simplicialJoinStdIso 0 0).inv ≫
    jmap (simplicialJoinInl (Pt : SSet.{u}) Pt) (𝟙 Pt) ≫
    jmap (simplicialJoinStdIso 0 0).hom (𝟙 Pt) ≫ (simplicialJoinStdIso 1 0).hom
  rw [jmap_comp_assoc, HigherToposTheory.simplicialJoinStdIso_inl, Category.id_comp]
  have hn := HigherToposTheory.simplicialJoinStdIso_naturality.{u}
    (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌)
  rw [show stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Pt : SSet.{u}) from CategoryTheory.Functor.map_id _ _] at hn
  change jmap (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌))
      (𝟙 (Pt : SSet.{u})) ≫ (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ _ at hn
  rw [hn, Iso.inv_hom_id_assoc]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> (with_unfolding_all rfl)

private def doubleSliceSquareTriangle {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v : (underOverPoint y) _⦋0⦌) : T ⟶ C :=
  (frameStd 0).inv ≫ (underOverFrameEquiv a y (SSet.const v : Pt ⟶ _)).val

private theorem doubleSliceSquareTriangle_diagonal {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v : (underOverPoint y) _⦋0⦌) :
    face 1 ≫ doubleSliceSquareTriangle a y v = (simplicialJoinStdIso 0 0).inv ≫ diagonalFrame a y := by
  rw [doubleSliceSquareTriangle, ← Category.assoc, frameStd_zero_diagonal, Category.assoc]
  rw [(underOverFrameEquiv a y (SSet.const v : Pt ⟶ _)).property]

private def doubleSliceSquare {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v w : (underOverPoint y) _⦋0⦌) :
    (squareExtensionBoundary : SSet.{u}) ⟶ C :=
  squareExtensionBoundaryIso.inv ≫ glue (doubleSliceSquareTriangle a y v)
    (doubleSliceSquareTriangle a y w) ((doubleSliceSquareTriangle_diagonal a y v).trans
      (doubleSliceSquareTriangle_diagonal a y w).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem doubleSliceSquare_chart {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v w : (underOverPoint y) _⦋0⦌) (i : Fin 2) :
    frameMap (boundary.ι i.rev) ≫ frameBoundaryDiagram (doubleSliceSquare a y v w) =
      (underOverFrameEquiv a y (SSet.const (if i = 0 then v else w) : Pt ⟶ _)).val := by
  have hleg : (frameStd.{u} 0).inv ≫ frameMap (boundary.ι i.rev) ≫ frameBoundaryIso.hom =
      (if i = 0 then triangle10 else triangle01) ≫ squareExtensionBoundaryIso.hom := by
    apply (cancel_mono squareExtensionBoundary.ι).1
    rw [Category.assoc, Category.assoc, frameBoundaryIso_coface]
    fin_cases i
    · exact triangle10_squareExtensionBoundaryIso.symm
    · exact triangle01_squareExtensionBoundaryIso.symm
  let t := doubleSliceSquareTriangle a y v
  let t' := doubleSliceSquareTriangle a y w
  let d : face 1 ≫ t = face 1 ≫ t' := (doubleSliceSquareTriangle_diagonal a y v).trans
    (doubleSliceSquareTriangle_diagonal a y w).symm
  have hg : (if i = 0 then triangle10 else triangle01) ≫ glue t t' d =
      doubleSliceSquareTriangle a y (if i = 0 then v else w) := by
    by_cases hi : i = 0
    · simpa only [hi, ↓reduceIte] using triangle10_glue t t' d
    · simpa only [hi, ↓reduceIte] using triangle01_glue t t' d
  apply (cancel_epi (frameStd 0).inv).1
  change _ ≫ frameMap (boundary.ι i.rev) ≫ frameBoundaryIso.hom ≫
      squareExtensionBoundaryIso.inv ≫ glue t t' d =
    doubleSliceSquareTriangle a y (if i = 0 then v else w)
  rw [← Category.assoc _ frameBoundaryIso.hom, ← Category.assoc, hleg, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact hg

set_option maxHeartbeats 1200000 in
private theorem doubleSliceSquare_diagonal {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v w : (underOverPoint y) _⦋0⦌) :
    squareExtensionDiagonal (doubleSliceSquare a y v w) = diagonalFrame a y := by
  rw [squareExtensionDiagonal, ← frameLeft_naturality_assoc (boundary.ι (0 : Fin 2)),
    show (0 : Fin 2) = (1 : Fin 2).rev from rfl, doubleSliceSquare_chart]
  exact (underOverFrameEquiv a y _).property

set_option maxHeartbeats 1200000 in
private def doubleSliceSquareEquiv {C K : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v w : (underOverPoint y) _⦋0⦌) :
    (K ⟶ underOverPoint y) ≃ (K ⟶ squareExtensionSlice (doubleSliceSquare a y v w)) :=
  (underOverFrameEquiv (K := K) a y).trans
    ((Equiv.subtypeEquivRight (fun (_ : frame.obj K ⟶ C) ↦ by rw [doubleSliceSquare_diagonal])).trans
      (frameSliceEquiv (squareExtensionDiagonal (doubleSliceSquare a y v w))).symm)

private theorem doubleSliceSquareEquiv_frame {C K : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v w : (underOverPoint y) _⦋0⦌)
    (f : K ⟶ underOverPoint y) :
    (frameSliceEquiv (squareExtensionDiagonal (doubleSliceSquare a y v w))
      (doubleSliceSquareEquiv a y v w f)).val = (underOverFrameEquiv a y f).val := by
  let F := @frameSliceEquiv C K (squareExtensionDiagonal (doubleSliceSquare a y v w))
  change (F (F.symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem doubleSliceSquareEquiv_naturality {C K L : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v w : (underOverPoint y) _⦋0⦌)
    (k : K ⟶ L) (f : L ⟶ underOverPoint y) :
    doubleSliceSquareEquiv a y v w (k ≫ f) = k ≫ doubleSliceSquareEquiv a y v w f := by
  apply (frameSliceEquiv (squareExtensionDiagonal (doubleSliceSquare a y v w))).injective
  apply Subtype.ext
  let σ := doubleSliceSquare a y v w
  let d : L ⟶ simplicialUndercategory (frameSliceVertex (squareExtensionDiagonal σ)) :=
    doubleSliceSquareEquiv a y v w f
  have hn := frameSliceEquiv_naturality (squareExtensionDiagonal σ) k d
  exact (doubleSliceSquareEquiv_frame a y v w (k ≫ f)).trans
    ((underOverFrameEquiv_naturality a y k f).trans
      ((congrArg (frameMap k ≫ ·) (doubleSliceSquareEquiv_frame a y v w f).symm).trans hn.symm))

set_option maxHeartbeats 1200000 in
private def doubleSliceSquareIso {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v w : (underOverPoint y) _⦋0⦌) :
    underOverPoint y ≅ squareExtensionSlice (doubleSliceSquare a y v w) := by
  let E (K : SSet.{u}) := doubleSliceSquareEquiv (K := K) a y v w
  let f := E (underOverPoint y) (𝟙 (underOverPoint y))
  let g := (E (squareExtensionSlice (doubleSliceSquare a y v w))).symm
    (𝟙 (squareExtensionSlice (doubleSliceSquare a y v w)))
  have h {K : SSet.{u}} (k : K ⟶ underOverPoint y) : E K k = k ≫ f := by
    simpa only [Category.comp_id] using doubleSliceSquareEquiv_naturality a y v w k (𝟙 _)
  have e : g ≫ f = 𝟙 _ := (h g).symm.trans (Equiv.apply_symm_apply _ _)
  refine ⟨f, g, (E (underOverPoint y)).injective ?_, e⟩
  rw [h, Category.assoc, e, Category.comp_id]

set_option maxHeartbeats 1200000 in
private theorem doubleSliceSquareIso_vertex {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (v w : (underOverPoint y) _⦋0⦌) (i : Fin 2) :
    (doubleSliceSquareIso a y v w).hom.app (op ⦋0⦌) (if i = 0 then v else w) =
      squareExtensionSliceVertex (doubleSliceSquare a y v w) i := by
  let σ := doubleSliceSquare a y v w
  let e := doubleSliceSquareIso a y v w
  let c : (Pt : SSet.{u}) ⟶ underOverPoint y := SSet.const (if i = 0 then v else w)
  have hc : c ≫ e.hom = doubleSliceSquareEquiv a y v w c := by
    change c ≫ doubleSliceSquareEquiv a y v w (𝟙 (underOverPoint y)) = doubleSliceSquareEquiv a y v w c
    simpa only [Category.comp_id] using
      (doubleSliceSquareEquiv_naturality a y v w c (𝟙 (underOverPoint y))).symm
  have he : doubleSliceSquareEquiv a y v w c = squareEndpointMap σ i := by
    let F := @frameSliceEquiv C (Pt : SSet.{u}) (squareExtensionDiagonal σ)
    apply F.injective
    apply Subtype.ext
    have h := doubleSliceSquareEquiv_frame a y v w c
    change (F (doubleSliceSquareEquiv a y v w c)).val = _ at h
    rw [h]
    change _ = (F (F.symm _)).val
    rw [Equiv.apply_symm_apply]
    exact (doubleSliceSquare_chart a y v w i).symm
  change e.hom.app (op ⦋0⦌) (if i = 0 then v else w) = SSet.yonedaEquiv (squareEndpointMap σ i)
  have hv : SSet.yonedaEquiv c = (if i = 0 then v else w) := SSet.yonedaEquiv_const _
  rw [← hv, ← SSet.yonedaEquiv_comp, hc, he]

/-- For a square read from two vertices `v`, `w` of the Book's iterated slice `(C_{a/})_{/y}`,
the right mapping space from `v` to `w` is contractible exactly when the strict fiber over the
square is. The mounted square-extension comparison lands in the other order of the same iterated
slice, and both mapping-space conventions compare to the cylinder fiber. -/
private theorem rightMappingSpace_contractible_iff_squareExtensionFiber
    {C : SSet.{u}} [C.Quasicategory] (a : C _⦋0⦌) (y : (underPoint a) _⦋0⦌)
    (v w : (underOverPoint y) _⦋0⦌) :
    HasSimplicialHomotopyInverse
        (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace v w)) ↔
      HasSimplicialHomotopyInverse
        (stdSimplex.isTerminalObj₀.from (squareExtensionFiber (doubleSliceSquare a y v w))) := by
  let σ := doubleSliceSquare a y v w
  obtain ⟨hcmp, hkan⟩ := squareExtensionFiber_comparison σ
  let : (squareExtensionFiber σ).KanComplex := hkan
  let : (squareExtensionSlice σ).Quasicategory := squareExtensionSlice_quasicategory σ
  let : (squareExtensionMappingSpace σ).KanComplex := leftMappingSpace_kanComplex _ _
  let v' := squareExtensionSliceVertex σ 0
  let w' := squareExtensionSliceVertex σ 1
  let : (cylinderMappingFiber v' w').KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace v' w').KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (underPoint a).Quasicategory := quasicategory_simplicialUndercategory _
  let : (underOverPoint y).Quasicategory := quasicategory_simplicialOvercategory _
  let : (HigherToposTheory.rightMappingSpace v w).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  let : (HigherToposTheory.rightMappingSpace v' w').KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  let e := doubleSliceSquareIso a y v w
  let r : HigherToposTheory.rightMappingSpace v w ≅ HigherToposTheory.rightMappingSpace v' w' :=
    rightMappingSpaceIso_of_iso e (doubleSliceSquareIso_vertex a y v w 0)
      (doubleSliceSquareIso_vertex a y v w 1)
  let R := r ≪≫ HigherToposTheory.rightMappingSpaceIso v' w'
  rw [hasSimplicialHomotopyInverse_terminal_from_iff_of_simplicialHomotopyEquiv
      (hasSimplicialHomotopyInverse_of_isIso R.hom),
    hasSimplicialHomotopyInverse_terminal_from_iff_of_simplicialHomotopyEquiv
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber v' w'),
    ← hasSimplicialHomotopyInverse_terminal_from_iff_of_simplicialHomotopyEquiv
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber v' w'),
    ← hasSimplicialHomotopyInverse_terminal_from_iff_of_simplicialHomotopyEquiv
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hcmp)]

/-- **HTT Remark 5.2.8.2**, from fillers to orthogonality. If every square from `f` to `g` has a
contractible space of fillers, then `f` is left orthogonal to `g`. The orthogonality test uses
the square built from the two original triangles over each pair of vertices of the iterated
slice. The converse and the equivalence are in `Chapter5/OrthogonalityFillerSpaces`. -/
theorem isOrthogonal_of_contractible_squareExtensionFiber {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (h : ∀ σ : (squareExtensionBoundary : SSet.{u}) ⟶ C,
      SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ σ = f →
      SSet.ι₁ ≫ squareExtensionBoundaryIso.hom ≫ σ = g →
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from (squareExtensionFiber σ))) :
    IsOrthogonal f g := by
  intro y v w hv hw
  let a := edgeSource f
  let σ := doubleSliceSquare a y v w
  have h₀ : SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ σ = f := by
    rw [show σ = doubleSliceSquare a y v w from rfl, doubleSliceSquare,
      Iso.hom_inv_id_assoc, horizontal0_glue, doubleSliceSquareTriangle, underOverFrame_leftEdge,
      hv, edgeToUndercategoryVertex, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  have h₁ : SSet.ι₁ ≫ squareExtensionBoundaryIso.hom ≫ σ = g := by
    rw [show σ = doubleSliceSquare a y v w from rfl, doubleSliceSquare,
      Iso.hom_inv_id_assoc, horizontal1_glue, doubleSliceSquareTriangle, underOverFrame_rightEdge,
      hw]
  exact (rightMappingSpace_contractible_iff_squareExtensionFiber a y v w).2 (h σ h₀ h₁)

/-- The converse orthogonality test: every square from an edge in the left class to an edge in
the right class has a contractible strict extension fiber. -/
theorem orthogonal_of_trivialKanFibrations_factorizationLongEdge
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (sL : EdgeClassStableUnderEquivalence SL) (sR : EdgeClassStableUnderEquivalence SR)
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR)
    (hp : trivialKanFibrations (factorizationLongEdge SL SR))
    {f g : I ⟶ C} (hf : f ∈ SL) (hg : g ∈ SR) : IsOrthogonal f g :=
  isOrthogonal_of_contractible_squareExtensionFiber fun σ hσf hσg ↦
    contractible_squareExtensionFiber_of_factorizationLongEdge sL sR hL hR hp σ
      (hσf.symm ▸ hf) (hσg.symm ▸ hg)

/-- **HTT Proposition 5.2.8.17.** For classes stable under equivalence in the arrow
quasicategory and containing all equivalence edges, the factorization-system condition
is equivalent to trivial Kan fibrancy of the original long-edge restriction. -/
theorem isFactorizationSystem_iff_trivialKanFibrations_factorizationLongEdge
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (sL : EdgeClassStableUnderEquivalence SL) (sR : EdgeClassStableUnderEquivalence SR)
    (hL : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SL)
    (hR : ∀ e : I ⟶ C, IsEquivalenceEdge e → e ∈ SR) :
    IsFactorizationSystem SL SR ↔ trivialKanFibrations (factorizationLongEdge SL SR) := by
  refine ⟨fun F ↦ F.trivialKanFibrations_factorizationLongEdge sL sR, fun hp ↦ ?_⟩
  obtain ⟨L, R⟩ := retract_closed_of_trivialKanFibrations_factorizationLongEdge sL sR hL hR hp
  exact
    { left_retract := @L
      right_retract := @R
      orthogonal := @orthogonal_of_trivialKanFibrations_factorizationLongEdge _ _ _ _ sL sR hL hR hp
      exists_factorization := exists_factorization_of_trivialKanFibrations_factorizationLongEdge hp }

end

end HigherToposTheory
