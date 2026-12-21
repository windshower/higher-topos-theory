module

public import HigherToposTheory.Chapter5.SmallFilteredPosets
public import HigherToposTheory.Chapter4.SpacesLimitExistence
public import LeanFormalizations.Quasicategories.CardinalSmallness

import all HigherToposTheory.Chapter5.SmallCartesianTotal
import all HigherToposTheory.Chapter5.SmallInnerHornMaps
import all HigherToposTheory.Chapter5.DiagonalCofinal
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.PointedSectionSpaces
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import HigherToposTheory.Chapter4.LeftFibrationSectionEquivalences
import HigherToposTheory.Chapter1.LocalizedKanMaps

/-!
# Cardinal bounds on small limits of spaces

[HTT Lemma 5.4.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=468),
printed pp. 450–451. A small relative model of the pointed left fibration
gives the required cardinal bound on the original space of sections.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace CardinalBoundedSections

private abbrev LiftProblem {X S : SSet.{u}} (p : X ⟶ S) (A : X.Subcomplex) :=
  Σ n : ℕ, Σ i : { i : Fin (n + 2) // i < Fin.last (n + 1) },
    { f : ((Λ[n + 1, i.val] : SSet.{u}) ⟶ A.toSSet) × ((Δ[n + 1] : SSet.{u}) ⟶ S) //
      f.1 ≫ A.ι ≫ p = (horn (n + 1) i.val).ι ≫ f.2 }

private theorem liftProblemSq {X S : SSet.{u}} {p : X ⟶ S} {A : X.Subcomplex}
    (r : LiftProblem p A) :
    CommSq (r.2.2.val.1 ≫ A.ι) (horn (r.1 + 1) r.2.1.val).ι p r.2.2.val.2 := by
  exact ⟨(Category.assoc _ _ _).trans r.2.2.property⟩

private def fill {X S : SSet.{u}} {p : X ⟶ S} (hp : leftFibrations p)
    {A : X.Subcomplex} (r : LiftProblem p A) : (Δ[r.1 + 1] : SSet.{u}) ⟶ X := by
  letI := hp _ (leftHornInclusions.intro r.2.1.val r.2.1.property)
  exact (liftProblemSq r).lift

private theorem fill_left {X S : SSet.{u}} {p : X ⟶ S} (hp : leftFibrations p)
    {A : X.Subcomplex} (r : LiftProblem p A) :
    (horn (r.1 + 1) r.2.1.val).ι ≫ fill hp r = r.2.2.val.1 ≫ A.ι := by
  let := hp _ (leftHornInclusions.intro r.2.1.val r.2.1.property)
  exact (liftProblemSq r).fac_left

private theorem fill_right {X S : SSet.{u}} {p : X ⟶ S} (hp : leftFibrations p)
    {A : X.Subcomplex} (r : LiftProblem p A) : fill hp r ≫ p = r.2.2.val.2 := by
  let := hp _ (leftHornInclusions.intro r.2.1.val r.2.1.property)
  exact (liftProblemSq r).fac_right

private theorem smallHornMaps {X : SSet.{u}} {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hX : IsKappaSmall X τ) (n : ℕ) (i : Fin (n + 2)) :
    HasCardinalLT ((Λ[n + 1, i] : SSet.{u}) ⟶ X) τ := by
  classical
  refine (hasCardinalLT_finiteAssignments (α := {j : Fin (n + 2) // j ≠ i}) hτ
    (smallDegree hX n)).of_injective (fun f j ↦ f.app _ (horn.face i j.1 j.2)) ?_
  intro f g h
  exact horn.hom_ext f g fun j hj ↦ congrFun h ⟨j, hj⟩

private theorem smallProblems {X S : SSet.{u}} {p : X ⟶ S} {A : X.Subcomplex} {τ : Cardinal.{v}}
    [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ) (hS : IsKappaSmall S τ)
    (hA : IsKappaSmall A.toSSet τ) : HasCardinalLT (LiftProblem p A) τ := by
  refine hasCardinalLT_sigma _ τ (show HasCardinalLT ℕ τ from by simpa [HasCardinalLT] using hτ) ?_
  intro n
  refine hasCardinalLT_sigma _ τ (hasCardinalLT_of_finite _ _ hτ.le) fun i ↦ ?_
  exact (hasCardinalLT_prod hτ.le (smallHornMaps hτ hA n i.val)
    (smallMapsFromFinite hτ hS)).of_injective Subtype.val Subtype.val_injective

private def hullStep {X S : SSet.{u}} {p : X ⟶ S} (hp : leftFibrations p)
    (A : X.Subcomplex) : X.Subcomplex :=
  A ⊔ ⨆ r : LiftProblem p A, Subcomplex.range (fill hp r)

private theorem small_hullStep {X S : SSet.{u}} {p : X ⟶ S} (hp : leftFibrations p)
    (A : X.Subcomplex) {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hS : IsKappaSmall S τ) (hA : IsKappaSmall A.toSSet τ) :
    IsKappaSmall (hullStep hp A).toSSet τ := by
  exact smallSup hA (IsKappaSmall.iSup _ (smallProblems hτ hS hA) fun r ↦
    hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange (fill hp r))
      (hasCardinalLT_of_finite _ τ hτ.le))

private def hullStage {X S : SSet.{u}} {p : X ⟶ S} (hp : leftFibrations p)
    (A : X.Subcomplex) : ℕ → X.Subcomplex :=
  Nat.rec A (fun _ B ↦ hullStep hp B)

set_option backward.isDefEq.respectTransparency false in
/-- A small subcomplex of a left fibration over a small base admits a
small left-fibrational enlargement over that same base. -/
theorem exists_smallLeftFibrationHull {X S : SSet.{u}} {p : X ⟶ S} (hp : leftFibrations p)
    (A : X.Subcomplex) {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hS : IsKappaSmall S τ) (hA : IsKappaSmall A.toSSet τ) :
    ∃ B : X.Subcomplex, A ≤ B ∧ IsKappaSmall B.toSSet τ ∧ leftFibrations (B.ι ≫ p) := by
  let T := hullStage hp A
  let B : X.Subcomplex := ⨆ i, T i
  have hMono : Monotone T := monotone_nat_of_le_succ fun n ↦ by
    change T n ≤ hullStep hp (T n)
    exact le_sup_left
  have hSmall : ∀ n, IsKappaSmall (T n).toSSet τ := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih => exact small_hullStep hp (T n) hτ hS ih
  refine ⟨B, le_iSup T 0, IsKappaSmall.iSup _ (by simpa [HasCardinalLT] using hτ) hSmall, ?_⟩
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  constructor
  intro a b sq
  obtain ⟨m, f, hf⟩ := factorsThroughStage T hMono a
  let r : LiftProblem p (T m) := ⟨n, ⟨i, hi⟩, ⟨(f, b), by
    have hw : f ≫ (T m).ι = a ≫ B.ι := by
      rw [← hf, Category.assoc, Subcomplex.homOfLE_ι]
    rw [← Category.assoc, hw, Category.assoc, sq.w]⟩⟩
  have hRange : Subcomplex.range (fill hp r) ≤ B :=
    (le_iSup (fun r : LiftProblem p (T m) ↦ Subcomplex.range (fill hp r)) r).trans
      (le_sup_right.trans (le_iSup T (m + 1)))
  let l := B.lift (fill hp r) hRange
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (cancel_mono B.ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    have he : (horn (n + 1) i).ι ≫ fill hp r = f ≫ (T m).ι := fill_left hp r
    rw [he, ← hf, Category.assoc, Subcomplex.homOfLE_ι]
  · rw [← Category.assoc, Subcomplex.lift_ι, fill_right]

set_option backward.isDefEq.respectTransparency false in
/-- The relative small model uses a monomorphism into the original total
space and a homotopy equivalence on each of its actual vertex fibers. -/
theorem exists_smallLeftFibrationModel {X S : SSet.{u}} {p : X ⟶ S} (hp : leftFibrations p)
    {τ : Cardinal.{v}} [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ) (hS : IsKappaSmall S τ)
    (hF : ∀ s : S _⦋0⦌, ∃ (Q : SSet.{u})
      (g : Q ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)),
      Q.Quasicategory ∧ IsKappaSmall Q τ ∧ SimplicialMap.IsCategoricalEquivalence g) :
    ∃ (Y : SSet.{u}) (i : Y ⟶ X), Mono i ∧ IsKappaSmall Y τ ∧ leftFibrations (i ≫ p) ∧
      ∀ v : (Δ[0] : SSet.{u}) ⟶ S, HasSimplicialHomotopyInverse
        (vertexFiberMap (i ≫ p) p i rfl v) := by
  let : InnerFibration p := (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hp)
  let M := minimalModel p
  let q := M.ι ≫ p
  have hq : leftFibrations q := by
    change leftHornInclusions.rlp q
    exact MorphismProperty.of_retract (minimalModelRetract p) (show leftHornInclusions.rlp p from hp)
  let F (s : S _⦋0⦌) := Subcomplex.range (pullback.fst q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
  let A : M.toSSet.Subcomplex := ⨆ s, F s
  have hA : IsKappaSmall A.toSSet τ := by
    apply IsKappaSmall.iSup _ hS.vertices
    intro s
    apply hasCardinalLT_nonDegenerate_of_epi
      (Subcomplex.toRange (pullback.fst q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)))
    exact smallMinimalModelFiber p s (hF s)
  obtain ⟨B, hAB, hB, hf⟩ := exists_smallLeftFibrationHull hq A hτ hS hA
  let i : B.toSSet ⟶ X := B.ι ≫ M.ι
  have hi : leftFibrations (i ≫ p) := by
    change leftFibrations ((B.ι ≫ M.ι) ≫ p)
    rw [Category.assoc]
    exact hf
  refine ⟨B.toSSet, i, inferInstanceAs (Mono (B.ι ≫ M.ι)), hB, hi, fun v ↦ ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : S _⦋0⦌, SSet.const s = v :=
    ⟨SSet.yonedaEquiv v, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  let v : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  have e : IsIso (baseChangeMap (r := B.ι) (q := q) rfl v) :=
    isIso_fiberInclusion_of_range_le q B s ((le_iSup F s).trans hAB)
  let j := vertexFiberMap (B.ι ≫ q) q B.ι rfl v
  have hj : IsIso j := by
    have h : j = baseChangeMap (r := B.ι) (q := q) rfl v := by
      apply pullback.hom_ext <;> simp [j, vertexFiberMap, baseChangeMap_fst, baseChangeMap_snd]
    exact h.symm ▸ e
  let k := vertexFiberMap q p M.ι rfl v
  have hk : SSet.categoricalEquivalences k := by
    have h : k = pullback.map q v p v M.ι (𝟙 _) (𝟙 _) (by simp [q]) (by simp) := by
      apply pullback.hom_ext <;> simp [k, vertexFiberMap]
    rw [h]
    exact categoricalEquivalences_minimalModel_pullback p v
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback (i ≫ p) v).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ hi v
  let : (pullback p v).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ hp v
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  apply isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
  change SSet.categoricalEquivalences (vertexFiberMap (B.ι ≫ q) p (B.ι ≫ M.ι)
    (Category.assoc _ _ _) v)
  rw [← vertexFiberMap_comp (B.ι ≫ q) q p B.ι M.ι rfl rfl v]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso j) hk

private theorem isKappaSmall_of_degrees {X : SSet.{u}} {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hX : ∀ n : ℕ, HasCardinalLT (X _⦋n⦌) τ) :
    IsKappaSmall X τ := by
  refine (hasCardinalLT_sigma _ τ (show HasCardinalLT ℕ τ from by simpa [HasCardinalLT] using hτ) hX).of_injective
    (fun x : X.N ↦ ⟨x.dim, x.simplex⟩) ?_
  intro x y h
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : X.nonDegenerate n ↦ SSet.N.mk z.1 z.2)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

private theorem smallHom {X Y : SSet.{u}} {κ τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hX : IsKappaSmall X κ) (hY : IsKappaSmall Y τ) : HasCardinalLT (X ⟶ Y) τ := by
  have hAllY : HasCardinalLT (Σ n : ℕ, Y _⦋n⦌) τ :=
    hasCardinalLT_sigma _ τ (show HasCardinalLT ℕ τ from by simpa [HasCardinalLT] using hτ)
      (smallDegree hY)
  have hMaps : HasCardinalLT (X.N → Σ n : ℕ, Y _⦋n⦌) τ := by
    have hα : Cardinal.lift.{v} (Cardinal.mk X.N) < Cardinal.lift.{u} κ := hX
    have hβ : Cardinal.lift.{v} (Cardinal.mk (Σ n : ℕ, Y _⦋n⦌)) < Cardinal.lift.{u} τ := hAllY
    have hLift : HasSharpCardinalBound (Cardinal.lift.{u} κ) (Cardinal.lift.{u} τ) :=
      hκτ.lift
    simpa only [HasCardinalLT, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_power] using
      hLift _ hβ _ hα
  apply hMaps.of_injective (fun f x ↦ ⟨x.dim, f.app (op ⦋x.dim⦌) x.simplex⟩)
  intro f g hfg
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨m, a, _, y, hy⟩ := X.exists_nonDegenerate x
  have hy' := eq_of_heq (Sigma.mk.inj (congrFun hfg (SSet.N.mk y.val y.property))).2
  rw [hy, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg (Y.map a.op) hy'

/-- The actual section space of a τ-small left fibration over a κ-small
shape is τ-small under the printed exponent bound. -/
theorem isKappaSmall_sectionSpace {X S : SSet.{u}} (p : X ⟶ S)
    {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hS : IsKappaSmall S κ) (hX : IsKappaSmall X τ) :
    IsKappaSmall (sectionSpace p (𝟙 S)) τ := by
  apply isKappaSmall_of_degrees hτ
  intro n
  let T := (Δ[n] : SSet.{u})
  have hT : IsKappaSmall (S ⊗ T) κ :=
    diagonalCofinal_hasCardinalLT_nonDegenerate_tensor (Fact.out : κ.IsRegular) hS
      (hasCardinalLT_of_finite _ _ (Fact.out : κ.IsRegular).aleph0_le)
  let e := SSet.yonedaEquiv.symm.trans (sectionSpaceHomEquiv p (𝟙 S) T)
  exact (smallHom hτ hκτ hT hX).of_injective (fun x ↦ (e x).val)
    (fun _ _ h ↦ e.injective (Subtype.ext h))

private theorem kappaSmall_ulift_iff {X : SSet.{u}} {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) :
    IsKappaSmall ((SSet.uliftFunctor.{u + 1, u}).obj X) τ ↔ IsKappaSmall X τ := by
  constructor
  · intro h
    apply isKappaSmall_of_degrees hτ fun n ↦ ?_
    let e : (X _⦋n⦌) ≃ ((SSet.uliftFunctor.{u + 1, u}).obj X) _⦋n⦌ := Equiv.ulift.symm
    exact (hasCardinalLT_iff_of_equiv e τ).2 (smallDegree h n)
  · intro h
    apply isKappaSmall_of_degrees hτ fun n ↦ ?_
    let e : (X _⦋n⦌) ≃ ((SSet.uliftFunctor.{u + 1, u}).obj X) _⦋n⦌ := Equiv.ulift.symm
    exact (hasCardinalLT_iff_of_equiv e τ).1 (smallDegree h n)

private theorem degreewiseSmall_sectionSpace {X S : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} X] [FunctorToTypes.Small.{u} S] (p : X ⟶ S) :
    FunctorToTypes.Small.{u} (sectionSpace p (𝟙 S)) := by
  intro d
  let T := (Δ[d.unop.len] : SSet.{u + 1})
  let : FunctorToTypes.Small.{u} (S ⊗ T) := small_tensor_stdSimplex S d.unop.len
  let : Small.{u} (S ⊗ T ⟶ X) := small_simplicialHom _ _
  let e : (sectionSpace p (𝟙 S)).obj d ≃ _ :=
    SSet.yonedaEquiv.symm.trans (sectionSpaceHomEquiv p (𝟙 S) T)
  exact small_of_injective (f := fun x ↦ (e x).val) (fun _ _ h ↦ e.injective (Subtype.ext h))

private theorem isIso_map_of_homotopyInverse {A B : SSet.{u}} {g : A ⟶ B}
    (h : HasSimplicialHomotopyInverse g) : IsIso (toKanHomotopyCategory.map g) :=
  isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences g
    (simplicialGeometricWeakEquivalences_of_homotopyInverse h)

end CardinalBoundedSections

open CardinalBoundedSections

/-- A vertex of the space quasicategory admits a Kan model whose number of
nondegenerate simplices is strictly below the printed cardinal bound. -/
@[expose] def IsEssentiallyCardinalSmallSpace (τ : Cardinal.{v}) (x : spaces.{u} _⦋0⦌) : Prop :=
  ∃ A : KanCat.{u}, IsKappaSmall A.obj τ ∧
    Nonempty (toKanHomotopyCategory.{u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A.obj) ≅
      toKanHomotopyCategory.{u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv x).obj))

/-- A τ-small Kan complex exhibits its represented space as essentially
τ-small. -/
theorem isEssentiallyCardinalSmallSpace_of_kan {τ : Cardinal.{v}} (A : KanCat.{u})
    (hA : IsKappaSmall A.obj τ) : IsEssentiallyCardinalSmallSpace τ (spaces.ofKan A) := by
  refine ⟨A, hA, ⟨?_⟩⟩
  rw [spaces.vertexEquiv_ofKan]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_cardinalSmallPointedFiber {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    {τ : Cardinal.{v}} [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ) (s : K _⦋0⦌)
    (hs : IsEssentiallyCardinalSmallSpace τ (b.app (op ⦋0⦌) s)) :
    ∃ (Q : SSet.{u + 1})
      (g : Q ⟶ pullback (pullback.snd pointedSpacesProjection b)
        (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ K)),
      Q.Quasicategory ∧ IsKappaSmall Q τ ∧ SimplicialMap.IsCategoricalEquivalence g := by
  let p := pointedSpacesProjection.{u}
  let t := pullback.snd p b
  let a : (Δ[0] : SSet.{u + 1}) ⟶ K := SSet.const s
  let y := b.app (op ⦋0⦌) s
  let Y := spaces.vertexEquiv y
  let E := pullback t a
  have hpb : a ≫ b = SSet.const y := SSet.const_comp _ _
  let e : E ≅ pointedSpaceFiber (spaces.ofKan Y) :=
    pullbackLeftPullbackSndIso p b a ≪≫ pullbackSymmetry p (a ≫ b) ≪≫
      eqToIso (congrArg (fun f ↦ pullback f p) (hpb.trans
        (congrArg SSet.const (spaces.ofKan_vertexEquiv y)).symm))
  obtain ⟨Q, hQ, ⟨j⟩⟩ := hs
  let Q' := (SSet.uliftFunctor.{u + 1, u}).obj Q.obj
  let Y' := (SSet.uliftFunctor.{u + 1, u}).obj Y.obj
  let : Q.obj.KanComplex := Q.property
  let : Y.obj.KanComplex := Y.property
  let : Q'.KanComplex := kanComplex_ulift Q.obj
  let : Y'.KanComplex := kanComplex_ulift Y.obj
  let ht : leftFibrations t := leftFibrations.of_isPullback (IsPullback.of_hasPullback p b)
    leftFibrations_pointedSpacesProjection
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let : E.KanComplex := kanComplex_pullback_of_leftFibrations _ ht a
  let : (pointedSpaceFiber (spaces.ofKan Y)).KanComplex := kanComplex_of_iso e.inv
  obtain ⟨k, hk⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory j.hom
  let : IsIso (toKanHomotopyCategory.map k) := hk.symm ▸ inferInstanceAs (IsIso j.hom)
  let R := liftedSpaceToPointedFiber Y
  have hR : SSet.categoricalEquivalences R :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (liftedSpaceToPointedFiber_inverse Y)
  have hk' : SSet.categoricalEquivalences k :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance)
  exact ⟨Q', k ≫ R ≫ e.inv, inferInstance, (kappaSmall_ulift_iff hτ).2 hQ,
    .of_categoricalEquivalences _ (SSet.categoricalEquivalences.comp_mem _ _ hk'
      (SSet.categoricalEquivalences.comp_mem _ _ hR (SSet.categoricalEquivalences.of_isIso _)))⟩

/-- **HTT Lemma 5.4.7.6.** The original limiting cone in spaces has
essentially τ-small apex when its κ-small base diagram has essentially
τ-small values. The exponent bound is the one in HTT Definition A.2.6.3. -/
theorem isEssentiallyCardinalSmallSpace_limit {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hK : IsKappaSmall K κ) (b : K ⟶ spaces.{u})
    (hb : ∀ s : K _⦋0⦌, IsEssentiallyCardinalSmallSpace τ (b.app (op ⦋0⦌) s))
    (c : simplicialLeftCone K ⟶ spaces.{u})
    (hc : simplicialLeftConeDiagram.app K ≫ c = b) (hLimit : IsLimitDiagram c) :
    IsEssentiallyCardinalSmallSpace τ (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c)) := by
  let p := pointedSpacesProjection.{u}
  let E := pullback p b
  let t := pullback.snd p b
  have ht : leftFibrations t := leftFibrations.of_isPullback (IsPullback.of_hasPullback p b)
    leftFibrations_pointedSpacesProjection
  have hKτ : IsKappaSmall K τ :=
    lt_of_lt_of_le hK (Cardinal.lift_le.mpr hκτ.le)
  obtain ⟨Y, f, hMono, hY, hy, hFib⟩ :=
    exists_smallLeftFibrationModel ht hτ hKτ (fun s ↦ exists_cardinalSmallPointedFiber b hτ s (hb s))
  let q := f ≫ t
  let e := pullbackSymmetry p b
  let : FunctorToTypes.Small.{u} Y := by
    intro d
    let : Small.{u} ((pullback b p).obj d) := small_pointedSpacesPullback_degree b d
    let : Mono (f ≫ e.hom) := mono_comp _ _
    exact small_of_injective (f := (f ≫ e.hom).app d) (injective_of_mono _)
  let T := sectionSpace q (𝟙 K)
  let : T.KanComplex := kanComplex_sectionSpace_left hy _
  let : FunctorToTypes.Small.{u} T := degreewiseSmall_sectionSpace q
  let E₀ := simplicialShrinkLiftIso T
  let A : KanCat.{u} :=
    ⟨FunctorToTypes.shrink.{u} T, (kanComplex_ulift_iff _).1 (kanComplex_of_iso E₀.hom)⟩
  have hA : IsKappaSmall A.obj τ := (kappaSmall_ulift_iff hτ).1
    ((isKappaSmall_sectionSpace q hτ hκτ hK hY).of_mono E₀.hom)
  let φ : Over.mk q ⟶ Over.mk t := Over.homMk f rfl
  let a := sectionSpacePostcompose q t φ.left φ.w (𝟙 K)
  obtain ⟨_, _, ha⟩ := sectionEquivalence_of_leftFibrationVertexFibres φ hy ht hFib (Over.mk (𝟙 K))
  let L := toKanHomotopyCategory.{u + 1}
  let : IsIso (L.map a) := isIso_map_of_homotopyInverse ha
  let j := sectionSpaceBaseChange p b (𝟙 K) b (Category.id_comp b)
  let h := canonicalLimitSectionsIso c hLimit
  rw [hc] at h
  exact ⟨A, hA, ⟨L.mapIso E₀ ≪≫ asIso (L.map a) ≪≫ (L.mapIso (asIso j)).symm ≪≫ h⟩⟩

end

end HigherToposTheory
