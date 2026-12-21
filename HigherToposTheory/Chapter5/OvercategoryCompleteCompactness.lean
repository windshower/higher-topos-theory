module

public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import LeanFormalizations.Quasicategories.SmoothProductProjections
import all LeanFormalizations.Quasicategories.BasedKanMappingLoops
import all LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import HigherToposTheory.Chapter3.LeftFibrationCotensor

/-!
# Complete compactness in an overcategory

[HTT Lemma 5.1.6.7, April 2017, pp. 348–349](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=348).

Transpose the given slice point to a lift of the slicing diagram in the point
undercategory of its projection. In the fat join model, a cone with prescribed
source lift has a contractible space of cylinder lifts. Its target restriction
lands in the constant Kan complex of lifts of the slicing diagram. The fiber at
the transposed point recovers the slice undercategory. The comparison uses the
actual pullbacks of the cone and of its diagram inclusion.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe s v

namespace HigherToposTheory

noncomputable section

private abbrev W := simplicialGeometricWeakEquivalences.{v}

private local instance : simplicialGeometricWeakEquivalences.{v}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem anodyne_geometric {X Y : SSet.{v}} {f : X ⟶ Y}
    (h : rightAnodyneExtensions f) : W f :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (rightAnodyneExtensions_le_anodyneExtensions _ h)

private theorem geometric_point_replacement {B E S P V : SSet.{v}}
    (e : E ⟶ B ⊗ S) (he : leftFibrations e)
    (a : V ⟶ P) (ha : rightAnodyneExtensions a) (p : P ⟶ S)
    (z : V ⟶ S) (fac : a ≫ p = z) :
    W (pullback.lift (pullback.fst (e ≫ snd B S) z)
      (pullback.snd (e ≫ snd B S) z ≫ a)
      (by rw [pullback.condition, Category.assoc, fac]) :
      pullback (e ≫ snd B S) z ⟶ pullback (e ≫ snd B S) p) := by
  subst z
  let Q := Over.mk p
  let A := Over.mk (a ≫ p)
  let j : A ⟶ Q := Over.homMk a rfl
  have hs : smoothMaps (snd B S) := by
    have hprod : IsPullback (snd B S) (fst B S) (terminal.from S) (terminal.from B) :=
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct B S) terminalIsTerminal).flip
    exact smoothMaps_of_isPullback hprod.flip (smoothMaps_terminal_from B)
  have he' : smoothMaps (e ≫ snd B S) := smoothMaps.comp_mem _ _ (smoothMaps_of_leftFibrations he) hs
  have h := anodyne_geometric (he' j ha)
  let i := (pullbackSymmetry (e ≫ snd B S) (a ≫ p)).hom
  let k := (pullbackSymmetry (e ≫ snd B S) p).hom
  let j' := ((Over.pullback (e ≫ snd B S)).map j).left
  have eq : (pullback.lift (pullback.fst (e ≫ snd B S) (a ≫ p))
      (pullback.snd (e ≫ snd B S) (a ≫ p) ≫ a)
      (by rw [pullback.condition, Category.assoc])) ≫ k = i ≫ j' := by
    apply pullback.hom_ext <;> simp [i, k, j', Over.pullback_map_left, j, Q, A, Category.assoc]
  change W (Over.Hom.left ((Over.pullback (e ≫ snd B S)).map j)) at h
  have hk : IsIso k := inferInstanceAs (IsIso (pullbackSymmetry _ _).hom)
  have hi : IsIso i := inferInstanceAs (IsIso (pullbackSymmetry _ _).hom)
  rw [← W.cancel_right_of_respectsIso _ k, eq, W.cancel_left_of_respectsIso]
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_fiber_of_leftAnodyne {B₀ B E₀ E S : SSet.{v}} [S.KanComplex]
    (q₀ : E₀ ⟶ B₀ ⊗ S) (q : E ⟶ B ⊗ S)
    (hq₀ : leftFibrations q₀) (hq : leftFibrations q)
    (j : E₀ ⟶ E) (w : j ≫ (q ≫ snd B S) = q₀ ≫ snd B₀ S)
    (hj : leftAnodyneExtensions j) (z : (Δ[0] : SSet.{v}) ⟶ S) :
    W (baseChangeMap w z) := by
  let F := factorizationData rightAnodyneExtensions rightFibrations z
  let a := F.i
  let p := F.p
  let q' := q ≫ snd B S
  let q₀' := q₀ ≫ snd B₀ S
  let g : Over.mk q₀' ⟶ Over.mk q' := Over.homMk j w
  have hpKan : Fibration p :=
    fibration_of_isRightFibration_of_kanComplex p ((isRightFibration_iff_rightFibrations _).2 F.hp)
  have hp : rightFibrations p :=
    (isRightFibration_iff_rightFibrations _).1
      ((fibration_iff_isLeftFibration_and_isRightFibration _).1 hpKan).2
  have hpb := leftAnodyne_pullback_of_rightFibrations hp g hj
  have hwp : W (baseChangeMap w p) := simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ hpb)
  let t (A : SSet.{v}) (r : A ⟶ S) : pullback r z ⟶ pullback r p :=
    pullback.lift (pullback.fst r z) (pullback.snd r z ≫ a)
      (by rw [Category.assoc, F.fac, pullback.condition])
  have ht : W (t E q') := by
    exact geometric_point_replacement q hq a F.hi p z F.fac
  have ht₀ : W (t E₀ q₀') := by
    exact geometric_point_replacement q₀ hq₀ a F.hi p z F.fac
  have eq : baseChangeMap w z ≫ t E q' = t E₀ q₀' ≫ baseChangeMap w p := by
    apply pullback.hom_ext
    · simp [t, baseChangeMap, q', q₀', Category.assoc]
    · simp [t, baseChangeMap, q', q₀', Category.assoc]
  exact W.of_postcomp _ _ ht (eq.symm ▸ W.comp_mem _ _ ht₀ hwp)

private abbrev Ar (X : SSet.{v}) := (ihom (Δ[1] : SSet.{v})).obj X
private abbrev arMap {X Y : SSet.{v}} (f : X ⟶ Y) := (ihom (Δ[1] : SSet.{v})).map f

private def sourceGap {X Y : SSet.{v}} (f : X ⟶ Y) :
    Ar X ⟶ pullback f (arrowEndpoint Y 0) :=
  pullback.lift (arrowEndpoint X 0) (arMap f) (arrowEndpoint_postcomp 0 f).symm

set_option backward.isDefEq.respectTransparency false in
private theorem trivial_sourceGap {X Y : SSet.{v}} (f : X ⟶ Y) (hf : leftFibrations f) :
    trivialKanFibrations (sourceGap f) := by
  let i := stdSimplex.δ.{v} (1 : Fin 2)
  let P := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i f
  have h := rlp_monomorphisms_internalHomComparison_of_leftAnodyne
    leftAnodyneExtensions_initialEndpoint hf P
  let sq : IsPullback (P.fst ≫ pointCotensorNatIso.hom.app X) P.snd f
      (arrowEndpoint Y 0) := P.isPullback.of_iso (Iso.refl _) (pointCotensorNatIso.app X)
    (Iso.refl _) (pointCotensorNatIso.app Y) (by simp) (by simp)
    (pointCotensorNatIso.hom.naturality f) (by
      change (pre i).app Y ≫ pointCotensorNatIso.hom.app Y = 𝟙 _ ≫ _
      rw [Category.id_comp]
      exact (sourceEndpoint_eq_pre Y).symm)
  let e := sq.isoPullback
  have eq : P.π ≫ e.hom = sourceGap f := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst]
      rw [P.π_fst_assoc, sourceGap, pullback.lift_fst]
      exact (sourceEndpoint_eq_pre X).symm
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd]
      change P.π ≫ P.snd ≫ 𝟙 _ = _
      rw [Category.comp_id, P.π_snd, sourceGap, pullback.lift_snd]
      rfl
  rw [← eq]
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  exact (monomorphisms SSet.{v}).rlp.comp_mem _ _ h (rlp_of_isIso _ _)

section LiftedArrows

variable {X Y L : SSet.{v}} (f : X ⟶ Y) (b : L ⟶ (ihom (Δ[1] : SSet.{v})).obj Y) (l : L ⟶ X)
  (w : l ≫ f = b ≫ arrowEndpoint Y 0)

/-- Lifts of the parametrized edge with its source prescribed and its target free. -/
private abbrev liftedArrows := pullback (sourceGap f) (pullback.lift l b w)

private abbrev liftedArrow : liftedArrows f b l w ⟶ Ar X := pullback.fst _ _
private abbrev liftedParameter : liftedArrows f b l w ⟶ L := pullback.snd _ _

@[reassoc]
private theorem liftedArrow_map :
    liftedArrow f b l w ≫ arMap f = liftedParameter f b l w ≫ b := by
  have h := congrArg (· ≫ pullback.snd f (arrowEndpoint Y 0))
    (pullback.condition (f := sourceGap f) (g := pullback.lift l b w))
  dsimp only [liftedArrow, liftedParameter, liftedArrows]
  simpa only [Category.assoc, sourceGap, pullback.lift_snd] using h

@[reassoc]
private theorem liftedArrow_source :
    liftedArrow f b l w ≫ arrowEndpoint X 0 = liftedParameter f b l w ≫ l := by
  have h := congrArg (· ≫ pullback.fst f (arrowEndpoint Y 0))
    (pullback.condition (f := sourceGap f) (g := pullback.lift l b w))
  dsimp only [liftedArrow, liftedParameter, liftedArrows]
  simpa only [Category.assoc, sourceGap, pullback.lift_fst] using h

variable {S : SSet.{v}} (z : Δ[0] ⟶ Y) (hz : b ≫ arrowEndpoint Y 1 = stdSimplex.isTerminalObj₀.from L ≫ z)

private def liftedTarget : liftedArrows f b l w ⟶ pullback f z :=
  pullback.lift (liftedArrow f b l w ≫ arrowEndpoint X 1)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, ← arrowEndpoint_postcomp, liftedArrow_map_assoc, hz,
        ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (liftedParameter f b l w ≫ stdSimplex.isTerminalObj₀.from L) _])

set_option backward.isDefEq.respectTransparency false in
private theorem leftFibrations_liftedEndpoints (hf : leftFibrations f) :
    leftFibrations (lift (liftedParameter f b l w) (liftedTarget f b l w z hz)) := by
  let E := liftedArrows f b l w
  let D := pullback f z
  let a := liftedArrow f b l w
  let d := liftedParameter f b l w
  let t := liftedTarget f b l w z hz
  let q := lift d t
  intro U V j hj
  change HasLiftingProperty j q
  refine ⟨fun {u : U ⟶ E} {v : V ⟶ L ⊗ D} sq ↦ ?_⟩
  let m := v ≫ fst L D
  let n := v ≫ snd L D
  have h₁ : u ≫ d = j ≫ m := by
    have h := congrArg (· ≫ fst L D) sq.w
    change (u ≫ q) ≫ fst L D = (j ≫ v) ≫ fst L D at h
    rwa [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst] at h
  have h₂ : u ≫ t = j ≫ n := by
    have h := congrArg (· ≫ snd L D) sq.w
    change (u ≫ q) ≫ snd L D = (j ≫ v) ≫ snd L D at h
    rwa [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd] at h
  let i := LeanFormalizations.Quasicategories.endpointInclusion.{v}
  let P := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i f
  have hfirst : m ≫ l ≫ f = m ≫ b ≫ arrowEndpoint Y 0 := by rw [w]
  have hlast : n ≫ pullback.fst f z ≫ f = m ≫ b ≫ arrowEndpoint Y 1 := by
    rw [pullback.condition, hz, ← Category.assoc, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (n ≫ pullback.snd f z)
        (m ≫ stdSimplex.isTerminalObj₀.from L)]
  let k₁ := lift (m ≫ l) (n ≫ pullback.fst f z)
  let k := k₁ ≫ (discreteEvaluationsIso X).inv
  have eval_eq (A : SSet.{v}) (g : A ⟶ Ar X) :
      g ≫ (pre i).app X ≫ (discreteEvaluationsIso X).hom = g ≫ arrowEndpoints X := by
    rw [arrowEndpoints_eq_pre]
  have post_eq (A : SSet.{v}) (g : A ⟶ (ihom endpointPair).obj X) :
      g ≫ (ihom endpointPair).map f ≫ (discreteEvaluationsIso Y).hom =
        g ≫ (discreteEvaluationsIso X).hom ≫ (f ⊗ₘ f) := by
    have natural (e : Bool) :
        (ihom endpointPair).map f ≫ discreteEvaluation e Y = discreteEvaluation e X ≫ f := by
      have h := uncurry_natural_right (A := endpointPair.{v})
        (𝟙 ((ihom endpointPair).obj X)) f
      simp only [Category.id_comp] at h
      rw [← discreteEndpoint_uncurry, h]
      rfl
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst]
      have eX : (discreteEvaluationsIso X).hom ≫ fst X X = discreteEvaluation false X :=
        CartesianMonoidalCategory.lift_fst _ _
      have eY : (discreteEvaluationsIso Y).hom ≫ fst Y Y = discreteEvaluation false Y :=
        CartesianMonoidalCategory.lift_fst _ _
      rw [reassoc_of% eX, eY, natural]
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd]
      have eX : (discreteEvaluationsIso X).hom ≫ snd X X = discreteEvaluation true X :=
        CartesianMonoidalCategory.lift_snd _ _
      have eY : (discreteEvaluationsIso Y).hom ≫ snd Y Y = discreteEvaluation true Y :=
        CartesianMonoidalCategory.lift_snd _ _
      rw [reassoc_of% eX, eY, natural]
  have hk : k ≫ (ihom endpointPair).map f = (m ≫ b) ≫ (pre i).app Y := by
    rw [← cancel_mono (discreteEvaluationsIso Y).hom, Category.assoc, post_eq,
      Category.assoc, Iso.inv_hom_id_assoc, Category.assoc (m ≫ b), ← arrowEndpoints_eq_pre]
    apply CartesianMonoidalCategory.hom_ext
    · simpa [k, k₁, arrowEndpoints, Category.assoc] using hfirst
    · simpa [k, k₁, arrowEndpoints, Category.assoc] using hlast
  have htop : (u ≫ a) ≫ (pre i).app X = j ≫ k := by
    rw [← cancel_mono (discreteEvaluationsIso X).hom, Category.assoc, eval_eq]
    simp only [k, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [arrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_fst, k₁]
      change u ≫ a ≫ arrowEndpoint X 0 = j ≫ m ≫ l
      rw [show a ≫ arrowEndpoint X 0 = d ≫ l from liftedArrow_source f b l w, ← Category.assoc u, h₁, Category.assoc]
    · simp only [arrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_snd, k₁]
      have hh := congrArg (· ≫ pullback.fst f z) h₂
      simpa only [Category.assoc, t, liftedTarget, pullback.lift_fst] using hh
  let bottom := P.isPullback.lift k (m ≫ b) hk
  have hs : CommSq (u ≫ a) j P.π bottom := ⟨by
    apply P.isPullback.hom_ext
    · simpa [bottom, Category.assoc] using htop
    · simp only [bottom, Category.assoc, P.π_snd, P.isPullback.lift_snd]
      change u ≫ a ≫ arMap f = j ≫ m ≫ b
      rw [show a ≫ arMap f = d ≫ b from liftedArrow_map f b l w, ← Category.assoc u, h₁, Category.assoc]⟩
  obtain ⟨c⟩ := ((leftFibrations_internalHomComparison hf P) j hj).sq_hasLift hs |>.exists_lift
  have hsrc : c.l ≫ arrowEndpoint X 0 = m ≫ l := by
    have hh := congrArg (fun k ↦ k ≫ P.fst ≫ (discreteEvaluationsIso X).hom ≫ fst X X) c.fac_right
    have hpre : (pre i).app X ≫ (discreteEvaluationsIso X).hom = arrowEndpoints X :=
      (arrowEndpoints_eq_pre X).symm
    simpa [bottom, k, k₁, Category.assoc, (reassoc_of% hpre), arrowEndpoints] using hh
  have htgt : c.l ≫ arrowEndpoint X 1 = n ≫ pullback.fst f z := by
    have hh := congrArg (fun k ↦ k ≫ P.fst ≫ (discreteEvaluationsIso X).hom ≫ snd X X) c.fac_right
    have hpre : (pre i).app X ≫ (discreteEvaluationsIso X).hom = arrowEndpoints X :=
      (arrowEndpoints_eq_pre X).symm
    simpa [bottom, k, k₁, Category.assoc, (reassoc_of% hpre), arrowEndpoints] using hh
  have hmap : c.l ≫ arMap f = m ≫ b := by
    have hh := congrArg (· ≫ P.snd) c.fac_right
    simp only [Category.assoc, P.π_snd, bottom, P.isPullback.lift_snd] at hh
    exact hh
  let out : V ⟶ E := pullback.lift c.l m (by
    apply pullback.hom_ext
    · simpa [sourceGap, Category.assoc] using hsrc
    · simpa [sourceGap, Category.assoc] using hmap)
  refine ⟨⟨⟨out, ?_, ?_⟩⟩⟩
  · apply pullback.hom_ext
    · simpa only [out, Category.assoc, pullback.lift_fst] using c.fac_left
    · simpa only [out, Category.assoc, pullback.lift_snd] using h₁.symm
  · apply CartesianMonoidalCategory.hom_ext
    · simp [q, d, out, m, D]
    · simp only [q, Category.assoc, CartesianMonoidalCategory.lift_snd]
      apply pullback.hom_ext
      · simpa [t, liftedTarget, out, n, D, Category.assoc] using htgt
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end LiftedArrows

private def cylinderOrder (K T : SSet.{v}) :
    K ⊗ ((Δ[1] : SSet.{v}) ⊗ T) ≅ (T ⊗ K) ⊗ Δ[1] :=
  (α_ K (Δ[1] : SSet.{v}) T).symm ≪≫ (β_ (K ⊗ Δ[1]) T) ≪≫ (α_ T K Δ[1]).symm

private theorem cylinderOrder_endpoint (K T : SSet.{v}) (i : Fin 2) :
    (K ◁ leftCylinderEndpoint i T) ≫ (cylinderOrder K T).hom =
      (β_ K T).hom ≫ (if i = 0 then SSet.ι₀ else SSet.ι₁) := by
  fin_cases i <;> apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;>
    rintro ⟨k,t⟩ <;> rfl

private theorem cylinderOrder_natural (K : SSet.{v}) {T U : SSet.{v}} (a : T ⟶ U) :
    (K ◁ (Δ[1] ◁ a)) ≫ (cylinderOrder K U).hom =
      (cylinderOrder K T).hom ≫ ((a ▷ K) ▷ Δ[1]) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨k,i,t⟩
  rfl

private def fatConeArrow {K C T : SSet.{v}} (F : fatJoin T K ⟶ C) :
    T ⟶ Ar ((ihom K).obj C) :=
  curry (curry ((cylinderOrder K T).hom ≫ fatJoinCylinder T K ≫ F))

private theorem fatConeArrow_endpoint {K C T : SSet.{v}} (F : fatJoin T K ⟶ C) (i : Fin 2) :
    fatConeArrow F ≫ arrowEndpoint ((ihom K).obj C) i =
      if i = 0 then curry (snd K T ≫ fatJoinInl T K ≫ F)
      else curry (fst K T ≫ fatJoinInr T K ≫ F) := by
  rw [fatConeArrow, curry_arrowEndpoint, ← curry_natural_left, ← Category.assoc,
    cylinderOrder_endpoint]
  fin_cases i <;>
    simp [Category.assoc, ι₀_fatJoinCylinder_assoc, ι₁_fatJoinCylinder_assoc]

private theorem fatConeArrow_natural {K C U T : SSet.{v}} (a : U ⟶ T) (F : fatJoin T K ⟶ C) :
    fatConeArrow (fatJoin.map a (𝟙 K) ≫ F) = a ≫ fatConeArrow F := by
  simp only [fatConeArrow, ← curry_natural_left]
  congr 2
  rw [reassoc_of% (cylinderOrder_natural K a)]
  congr 1
  exact (reassoc_of% (fatJoin.cylinder_map a (𝟙 K))) F

private theorem fatConeArrow_postcomp {K C D T : SSet.{v}} (F : fatJoin T K ⟶ C) (f : C ⟶ D) :
    fatConeArrow (F ≫ f) = fatConeArrow F ≫ arMap ((ihom K).map f) := by
  simp only [fatConeArrow, arMap, ← curry_natural_right, Category.assoc]

private def fatConeCylinder {K C T : SSet.{v}} (a : T ⟶ Ar ((ihom K).obj C)) :
    (T ⊗ K) ⊗ Δ[1] ⟶ C :=
  (cylinderOrder K T).inv ≫ uncurry (uncurry a)

private theorem fatConeCylinder_arrow {K C T : SSet.{v}} (F : fatJoin T K ⟶ C) :
    fatConeCylinder (fatConeArrow F) = fatJoinCylinder T K ≫ F := by
  simp [fatConeCylinder, fatConeArrow]

private theorem fatConeCylinder_endpoint {K C T : SSet.{v}} (a : T ⟶ Ar ((ihom K).obj C))
    (i : Fin 2) :
    (β_ K T).hom ≫ (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ fatConeCylinder a =
      uncurry (a ≫ arrowEndpoint ((ihom K).obj C) i) := by
  rw [fatConeCylinder, ← reassoc_of% (cylinderOrder_endpoint K T i), Iso.hom_inv_id_assoc,
    ← uncurry_natural_left, ← curry_arrowEndpoint i (uncurry a), curry_uncurry]

private theorem fatConeArrow_eq_of_cylinder {K C T : SSet.{v}} (F : fatJoin T K ⟶ C)
    (a : T ⟶ Ar ((ihom K).obj C)) (h : fatJoinCylinder T K ≫ F = fatConeCylinder a) :
    fatConeArrow F = a := by
  simp [fatConeArrow, h, fatConeCylinder]

private theorem firstProjection_pullback {A B S : SSet.{v}} (i : A ⟶ B) :
    IsPullback (i ▷ S) (fst A S) (fst B S) i := by
  refine ⟨⟨CartesianMonoidalCategory.whiskerRight_fst _ _⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun c ↦ lift c.snd (c.fst ≫ snd B S)) ?_ ?_ ?_⟩⟩
  · intro c
    apply CartesianMonoidalCategory.hom_ext
    · simpa [Category.assoc] using c.condition.symm
    · simp
  · intro c
    exact CartesianMonoidalCategory.lift_fst _ _
  · intro c m h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa using h₂
    · simpa [Category.assoc] using congrArg (· ≫ snd B S) h₁

section FatSlice

variable {K C D B : SSet.{v}} (ρ : D ⟶ C) (p : K ⟶ C) (b : B ⟶ fatOvercategory p)

private abbrev coneBaseMap := b ≫ fatOvercategoryProjection p
private abbrev coneLifts := pullback ρ (coneBaseMap p b)

private def constantFamily (K : SSet.{v}) (D : SSet.{v}) : D ⟶ (ihom K).obj D :=
  curry (snd K D)

private def coneArrow : B ⟶ Ar ((ihom K).obj C) :=
  fatConeArrow (fatOvercategoryHomEquiv p B b).val

variable (B) in
private theorem constantFamily_natural (x : B ⟶ D) :
    x ≫ constantFamily K D = curry (snd K B ≫ x) := by
  rw [constantFamily, ← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd]

@[reassoc]
private theorem coneArrow_source :
    coneArrow p b ≫ arrowEndpoint ((ihom K).obj C) 0 =
      coneBaseMap p b ≫ constantFamily K C := by
  rw [coneArrow, fatConeArrow_endpoint, ite_eq_left rfl, constantFamily_natural,
    coneBaseMap, fatOvercategoryProjection_homEquiv]

@[reassoc]
private theorem coneArrow_target :
    coneArrow p b ≫ arrowEndpoint ((ihom K).obj C) 1 =
      stdSimplex.isTerminalObj₀.from B ≫ functionSpaceDiagramPoint p := by
  rw [coneArrow, fatConeArrow_endpoint, ite_eq_right (by decide),
    (fatOvercategoryHomEquiv p B b).property]
  apply uncurry_injective
  rw [uncurry_curry]
  exact (uncurry_functionSpaceDiagramPoint p B).symm

private theorem coneSource_w :
    (pullback.fst ρ (coneBaseMap p b) ≫ constantFamily K D) ≫ (ihom K).map ρ =
      (pullback.snd ρ (coneBaseMap p b) ≫ coneArrow p b) ≫ arrowEndpoint ((ihom K).obj C) 0 := by
  rw [Category.assoc (pullback.snd ρ _) (coneArrow p b), coneArrow_source,
    ← Category.assoc (pullback.snd ρ _), ← pullback.condition]
  rw [constantFamily_natural, ← curry_natural_right, constantFamily_natural, Category.assoc]

private abbrev liftedConeArrows :=
  liftedArrows ((ihom K).map ρ) (pullback.snd ρ (coneBaseMap p b) ≫ coneArrow p b)
    (pullback.fst ρ (coneBaseMap p b) ≫ constantFamily K D) (coneSource_w ρ p b)

private abbrev coneLiftArrow : liftedConeArrows ρ p b ⟶ Ar ((ihom K).obj D) :=
  liftedArrow _ _ _ _

private abbrev coneLiftParameter : liftedConeArrows ρ p b ⟶ coneLifts ρ p b :=
  liftedParameter _ _ _ _

private theorem coneTarget_w :
    (pullback.snd ρ (coneBaseMap p b) ≫ coneArrow p b) ≫ arrowEndpoint ((ihom K).obj C) 1 =
      stdSimplex.isTerminalObj₀.from (coneLifts ρ p b) ≫ functionSpaceDiagramPoint p := by
  rw [Category.assoc, coneArrow_target, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext
      (pullback.snd ρ (coneBaseMap p b) ≫ stdSimplex.isTerminalObj₀.from B) _]

private def coneLiftTarget : liftedConeArrows ρ p b ⟶ sectionSpace ρ p :=
  liftedTarget _ _ _ _ _ (coneTarget_w ρ p b)

private abbrev coneLiftBase : liftedConeArrows ρ p b ⟶ B :=
  coneLiftParameter ρ p b ≫ pullback.snd ρ (coneBaseMap p b)

private theorem trivial_coneLiftParameter (hρ : leftFibrations ρ) :
    trivialKanFibrations (coneLiftParameter ρ p b) :=
  trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (trivial_sourceGap _ (leftFibrations_ihom_map K hρ))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem leftFibrations_coneLiftBaseProd (hρ : leftFibrations ρ) :
    leftFibrations (lift (coneLiftBase ρ p b) (coneLiftTarget ρ p b)) := by
  let S := sectionSpace ρ p
  have h := leftFibrations_liftedEndpoints ((ihom K).map ρ) _ _ (coneSource_w ρ p b)
    (functionSpaceDiagramPoint p) (coneTarget_w ρ p b) (leftFibrations_ihom_map K hρ)
  have hp : leftFibrations (pullback.snd ρ (coneBaseMap p b)) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hρ
  have eq : lift (coneLiftBase ρ p b) (coneLiftTarget ρ p b) =
      lift (coneLiftParameter ρ p b) (coneLiftTarget ρ p b) ≫
        (pullback.snd ρ (coneBaseMap p b) ▷ S) := by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · change coneLiftTarget ρ p b = lift _ _ ≫
        (pullback.snd ρ (coneBaseMap p b) ▷ S) ≫ snd B S
      rw [CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd]
  rw [eq]
  exact leftFibrations.comp_mem _ _ h
    (leftFibrations.of_isPullback (firstProjection_pullback (S := S) _).flip hp)

end FatSlice

section FixedLift

variable {K C D B : SSet.{v}} (ρ : D ⟶ C) (r : K ⟶ D)
  (b : B ⟶ fatOvercategory (r ≫ ρ))

private abbrev fatSliceChange :=
  fatOvercategoryChange (r := r ≫ ρ) r (𝟙 K) ρ (Category.id_comp _)

private abbrev fixedConeLifts := pullback (fatSliceChange ρ r) b

private def liftPoint : Δ[0] ⟶ sectionSpace ρ (r ≫ ρ) :=
  pullback.lift (functionSpaceDiagramPoint r) (𝟙 _) (by
    rw [Category.id_comp]
    apply uncurry_injective
    have h (X : SSet.{v}) (f : K ⟶ X) :
        uncurry (functionSpaceDiagramPoint f) = fst K Δ[0] ≫ f := by
      simpa only [stdSimplex.isTerminalObj₀.hom_ext
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) (𝟙 _),
        Category.id_comp] using uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{v})
    rw [uncurry_natural_right, h, h, Category.assoc])

@[reassoc]
private theorem liftPoint_const (T : SSet.{v}) :
    stdSimplex.isTerminalObj₀.from T ≫ liftPoint ρ r ≫
      pullback.fst ((ihom K).map ρ) (functionSpaceDiagramPoint (r ≫ ρ)) =
        curry (fst K T ≫ r) := by
  rw [liftPoint, pullback.lift_fst]
  apply uncurry_injective
  rw [uncurry_curry]
  exact uncurry_functionSpaceDiagramPoint r T

private def fixedConeProbe : fatJoin (fixedConeLifts ρ r b) K ⟶ D :=
  (fatOvercategoryHomEquiv r _ (pullback.fst (fatSliceChange ρ r) b)).val

private theorem fixedConeProbe_postcomp :
    fixedConeProbe ρ r b ≫ ρ =
      (fatOvercategoryHomEquiv (r ≫ ρ) _
        (pullback.snd (fatSliceChange ρ r) b ≫ b)).val := by
  rw [← pullback.condition, fatOvercategoryHomEquiv_change]
  simp only [fixedConeProbe, fatJoin.map_id, Category.id_comp]

private def fixedConeParameter : fixedConeLifts ρ r b ⟶ coneLifts ρ (r ≫ ρ) b :=
  pullback.lift (fatJoinInl _ K ≫ fixedConeProbe ρ r b) (pullback.snd _ _) (by
    rw [Category.assoc, fixedConeProbe_postcomp, ← fatOvercategoryProjection_homEquiv,
      coneBaseMap, Category.assoc])

private def fixedConeComparison : fixedConeLifts ρ r b ⟶ liftedConeArrows ρ (r ≫ ρ) b :=
  pullback.lift (fatConeArrow (fixedConeProbe ρ r b)) (fixedConeParameter ρ r b) (by
    apply pullback.hom_ext
    · simp only [sourceGap, Category.assoc, pullback.lift_fst, fatConeArrow_endpoint, ite_true]
      rw [reassoc_of% (show fixedConeParameter ρ r b ≫ pullback.fst ρ (coneBaseMap (r ≫ ρ) b) =
        fatJoinInl _ K ≫ fixedConeProbe ρ r b from pullback.lift_fst _ _ _),
        ← Category.assoc (fatJoinInl _ K), constantFamily_natural]
    · simp only [sourceGap, Category.assoc, pullback.lift_snd, fixedConeParameter, pullback.lift_snd_assoc]
      rw [← fatConeArrow_postcomp, fixedConeProbe_postcomp, fatOvercategoryHomEquiv_naturality,
        fatConeArrow_natural, coneArrow])

@[reassoc]
private theorem fixedConeComparison_base :
    fixedConeComparison ρ r b ≫ coneLiftBase ρ (r ≫ ρ) b =
      pullback.snd (fatSliceChange ρ r) b := by
  simp [fixedConeComparison, coneLiftBase, fixedConeParameter, coneLiftParameter, liftedParameter]

private theorem fixedConeComparison_target :
    fixedConeComparison ρ r b ≫ coneLiftTarget ρ (r ≫ ρ) b =
      stdSimplex.isTerminalObj₀.from _ ≫ liftPoint ρ r := by
  apply pullback.hom_ext
  · rw [Category.assoc (stdSimplex.isTerminalObj₀.from _) (liftPoint ρ r), liftPoint_const]
    simp only [coneLiftTarget, liftedTarget, pullback.lift_fst, fixedConeComparison,
      liftedArrow, Category.assoc, pullback.lift_fst_assoc, fatConeArrow_endpoint,
      ite_eq_right (by decide : ¬ (1 : Fin 2) = 0), fixedConeProbe,
      (fatOvercategoryHomEquiv r _ (pullback.fst (fatSliceChange ρ r) b)).property]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_fixedConeComparison :
    IsPullback (fixedConeComparison ρ r b) (stdSimplex.isTerminalObj₀.from _)
      (coneLiftTarget ρ (r ≫ ρ) b) (liftPoint ρ r) := by
  let E := liftedConeArrows ρ (r ≫ ρ) b
  let V := fixedConeLifts ρ r b
  let τ := coneLiftTarget ρ (r ≫ ρ) b
  let x := liftPoint ρ r
  let a := coneLiftArrow ρ (r ≫ ρ) b
  let d := coneLiftParameter ρ (r ≫ ρ) b
  let l := d ≫ pullback.fst ρ (coneBaseMap (r ≫ ρ) b)
  let k := coneLiftBase ρ (r ≫ ρ) b
  have start : a ≫ arrowEndpoint ((ihom K).obj D) 0 = l ≫ constantFamily K D :=
    liftedArrow_source _ _ _ _
  have ar_base : a ≫ arMap ((ihom K).map ρ) = k ≫ coneArrow (r ≫ ρ) b :=
    liftedArrow_map _ _ _ _
  have lift_condition : l ≫ ρ = k ≫ coneBaseMap (r ≫ ρ) b := by
    dsimp only [l, k, coneLiftBase, d]
    rw [Category.assoc, Category.assoc, pullback.condition]
  refine ⟨⟨fixedConeComparison_target ρ r b⟩, ⟨?_⟩⟩
  let ext (c : PullbackCone τ x) : fatJoin c.pt K ⟶ D := by
    let A := c.fst ≫ a
    refine fatJoin.desc (c.fst ≫ l) (fatConeCylinder A) r ?_ ?_
    · apply (cancel_epi (β_ K c.pt).hom).1
      have h := fatConeCylinder_endpoint A 0
      simp only [ite_true] at h
      rw [h, Category.assoc, start, ← Category.assoc c.fst,
        constantFamily_natural, uncurry_curry,
        ← Category.assoc (β_ K c.pt).hom, CartesianMonoidalCategory.braiding_hom_fst]
    · apply (cancel_epi (β_ K c.pt).hom).1
      have h := fatConeCylinder_endpoint A 1
      simp only [ite_eq_right (by decide : ¬ (1 : Fin 2) = 0)] at h
      rw [h]
      have ht : A ≫ arrowEndpoint ((ihom K).obj D) 1 = curry (fst K c.pt ≫ r) := by
        have hh := congrArg (· ≫ pullback.fst ((ihom K).map ρ)
          (functionSpaceDiagramPoint (r ≫ ρ))) c.condition
        change (c.fst ≫ τ) ≫ _ = (c.snd ≫ x) ≫ _ at hh
        rw [Category.assoc, Category.assoc, stdSimplex.isTerminalObj₀.hom_ext c.snd
          (stdSimplex.isTerminalObj₀.from c.pt), liftPoint_const] at hh
        dsimp only [τ, coneLiftTarget, liftedTarget, A, a, coneLiftArrow] at hh ⊢
        rwa [pullback.lift_fst] at hh
      rw [ht, uncurry_curry, ← Category.assoc (β_ K c.pt).hom, CartesianMonoidalCategory.braiding_hom_snd]
  let toFat (c : PullbackCone τ x) : c.pt ⟶ fatOvercategory r :=
    (fatOvercategoryHomEquiv r _).symm ⟨ext c, by simp [ext]⟩
  have hExt (c : PullbackCone τ x) : (fatOvercategoryHomEquiv r _ (toFat c)).val = ext c := by
    dsimp only [toFat]
    rw [Equiv.apply_symm_apply]
  have hExtFst (c : PullbackCone τ x) : fatJoinInl c.pt K ≫ ext c = c.fst ≫ l :=
    fatJoin.inl_desc _ _ _ _ _
  have hExtCylinder (c : PullbackCone τ x) :
      fatJoinCylinder c.pt K ≫ ext c = fatConeCylinder (c.fst ≫ a) :=
    fatJoin.cylinder_desc _ _ _ _ _
  have hOver (c : PullbackCone τ x) : toFat c ≫ fatSliceChange ρ r = c.fst ≫ k ≫ b := by
    apply (fatOvercategoryHomEquiv (r ≫ ρ) _).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_change, hExt, fatJoin.map_id, Category.id_comp]
    apply fatJoin.hom_ext
    · rw [← Category.assoc, hExtFst, Category.assoc, lift_condition,
        ← fatOvercategoryProjection_homEquiv]
      simp only [coneBaseMap, Category.assoc]
    · rw [← Category.assoc, hExtCylinder]
      apply (cancel_epi (cylinderOrder K c.pt).hom).1
      simp only [fatConeCylinder, Iso.hom_inv_id_assoc, Category.assoc, ← uncurry_natural_right]
      change uncurry (uncurry (c.fst ≫ a ≫ arMap ((ihom K).map ρ))) = _
      have hEq : c.fst ≫ a ≫ arMap ((ihom K).map ρ) =
          fatConeArrow (fatOvercategoryHomEquiv (r ≫ ρ) _
            (c.fst ≫ k ≫ b)).val := by
        rw [ar_base, fatOvercategoryHomEquiv_naturality, fatConeArrow_natural]
        congr 1
        rw [fatOvercategoryHomEquiv_naturality, fatConeArrow_natural]
        rfl
      rw [hEq, fatConeArrow, uncurry_curry, uncurry_curry]
    · rw [← Category.assoc]
      rw [show fatJoinInr c.pt K ≫ ext c = r from fatJoin.inr_desc _ _ _ _ _]
      exact ((fatOvercategoryHomEquiv (r ≫ ρ) _ (c.fst ≫ k ≫ b)).property).symm
  let F (c : PullbackCone τ x) : c.pt ⟶ V := pullback.lift (toFat c) (c.fst ≫ k) (hOver c)
  refine PullbackCone.IsLimit.mk _ F ?_ ?_ ?_
  · intro c
    apply pullback.hom_ext
    · change (F c ≫ fixedConeComparison ρ r b) ≫ a = c.fst ≫ a
      rw [Category.assoc]
      change F c ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst, ← fatConeArrow_natural]
      unfold fixedConeProbe
      rw [← fatOvercategoryHomEquiv_naturality]
      have hh : F c ≫ pullback.fst (fatSliceChange ρ r) b = toFat c := pullback.lift_fst _ _ _
      rw [hh, hExt]
      exact fatConeArrow_eq_of_cylinder _ _ (hExtCylinder c)
    · change (F c ≫ fixedConeComparison ρ r b) ≫ d = c.fst ≫ d
      apply pullback.hom_ext
      · simp only [F, fixedConeComparison, d, liftedParameter, coneLiftParameter, Category.assoc,
          pullback.lift_snd_assoc, fixedConeParameter, pullback.lift_fst]
        change F c ≫ fatJoinInl _ K ≫ fixedConeProbe ρ r b = c.fst ≫ l
        unfold fixedConeProbe
        rw [← fatOvercategoryProjection_homEquiv, ← Category.assoc, pullback.lift_fst,
          fatOvercategoryProjection_homEquiv, hExt, hExtFst]
      · change (F c ≫ fixedConeComparison ρ r b) ≫ d ≫ pullback.snd _ _ = _
        rw [Category.assoc, fixedConeComparison_base, pullback.lift_snd]
        rfl
  · intro c
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro c m hm _
    apply pullback.hom_ext
    · rw [show F c ≫ pullback.fst (fatSliceChange ρ r) b = toFat c from pullback.lift_fst _ _ _]
      apply (fatOvercategoryHomEquiv r _).injective
      apply Subtype.ext
      rw [hExt]
      apply fatJoin.hom_ext
      · rw [← fatOvercategoryProjection_homEquiv, hExtFst, ← hm]
        simp [l, d, fixedConeComparison, fixedConeParameter, liftedParameter, coneLiftParameter,
          fatOvercategoryProjection_homEquiv, fixedConeProbe, Category.assoc]
      · rw [hExtCylinder, ← hm]
        have ha : fixedConeComparison ρ r b ≫ a = fatConeArrow (fixedConeProbe ρ r b) :=
          pullback.lift_fst _ _ _
        rw [Category.assoc, ha, ← fatConeArrow_natural, fatConeCylinder_arrow,
          fatOvercategoryHomEquiv_naturality]
        rfl
      · rw [(fatOvercategoryHomEquiv r _ (m ≫ pullback.fst _ _)).property]
        exact (fatJoin.inr_desc _ _ _ _ _).symm
    · rw [show F c ≫ pullback.snd (fatSliceChange ρ r) b = c.fst ≫ k from pullback.lift_snd _ _ _]
      rw [← hm, Category.assoc, fixedConeComparison_base]

end FixedLift

private theorem geometric_restriction_comp_iff {A B E R : SSet.{v}}
    (p : R ⟶ E) (q : E ⟶ B) (i : A ⟶ B) (hp : trivialKanFibrations p) :
    W (pullback.fst (p ≫ q) i) ↔ W (pullback.fst q i) := by
  let f := baseChangeMap (r := p) (q := q) rfl i
  have hf : trivialKanFibrations f :=
    trivialKanFibrations.of_isPullback (isPullback_baseChangeMap rfl i) hp
  have hw := simplicialGeometricWeakEquivalences_of_trivialKanFibrations hp
  have hfw := simplicialGeometricWeakEquivalences_of_trivialKanFibrations hf
  rw [← W.postcomp_iff _ _ hw, ← baseChangeMap_fst (r := p) (q := q) rfl,
    W.precomp_iff _ _ hfw]

private theorem secondProjection_pullback {B S P : SSet.{v}} (x : P ⟶ S) :
    IsPullback (B ◁ x) (snd B P) (snd B S) x := by
  refine ⟨⟨CartesianMonoidalCategory.whiskerLeft_snd _ _⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun c ↦ lift (c.fst ≫ fst B S) c.snd) ?_ ?_ ?_⟩⟩
  · intro c
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa [Category.assoc] using c.condition.symm
  · intro c
    exact CartesianMonoidalCategory.lift_snd _ _
  · intro c m h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa [Category.assoc] using congrArg (· ≫ fst B S) h₁
    · simpa using h₂

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restriction_fixedFiber {A B E R S : SSet.{v}} [S.KanComplex]
    (q : E ⟶ B ⊗ S) (hq : leftFibrations q) (x : Δ[0] ⟶ S)
    (f : R ⟶ E) (r : R ⟶ Δ[0]) (h : IsPullback f r (q ≫ snd B S) x)
    (i : A ⟶ B) (hi : leftAnodyneExtensions (pullback.fst (q ≫ fst B S) i)) :
    W (pullback.fst (f ≫ q ≫ fst B S) i) := by
  let g := q ≫ fst B S
  let g' := f ≫ g
  let E₀ := pullback g i
  let R₀ := pullback g' i
  let j := pullback.fst g i
  let j' := pullback.fst g' i
  let f₀ := baseChangeMap (r := f) (q := g) rfl i
  let q₀ : E₀ ⟶ A ⊗ S := lift (pullback.snd g i) (j ≫ q ≫ snd B S)
  have sq : IsPullback j q₀ q (i ▷ S) := by
    refine IsPullback.of_bot ?_ ?_ (firstProjection_pullback i)
    · simpa [q₀] using IsPullback.of_hasPullback g i
    · apply CartesianMonoidalCategory.hom_ext
      · simpa [q₀, j, g, Category.assoc] using pullback.condition (f := g) (g := i)
      · simp [q₀, Category.assoc]
  have hq₀ : leftFibrations q₀ := leftFibrations.of_isPullback sq hq
  have w : j ≫ (q ≫ snd B S) = q₀ ≫ snd A S :=
    (CartesianMonoidalCategory.lift_snd _ _).symm
  have h₀ : IsPullback f₀ (j' ≫ r) (q₀ ≫ snd A S) x := by
    rw [← w]
    exact (isPullback_baseChangeMap (r := f) (q := g) rfl i).flip.paste_vert h
  have hW := geometric_fiber_of_leftAnodyne q₀ q hq₀ hq j w hi x
  let e := h₀.isoPullback
  let e' := h.isoPullback
  have eq : e.hom ≫ baseChangeMap w x = j' ≫ e'.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc e.hom,
        h₀.isoPullback_hom_fst, Category.assoc, h.isoPullback_hom_fst]
      exact baseChangeMap_fst rfl i
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change W j'
  rw [← W.cancel_right_of_respectsIso _ e'.hom, ← eq, W.cancel_left_of_respectsIso]
  exact hW

private theorem leftFibrations_fixedFiber {B E R S : SSet.{v}}
    (q : E ⟶ B ⊗ S) (hq : leftFibrations q) (x : Δ[0] ⟶ S)
    (f : R ⟶ E) (r : R ⟶ Δ[0]) (h : IsPullback f r (q ≫ snd B S) x) :
    leftFibrations (f ≫ q ≫ fst B S) := by
  let q' := lift (f ≫ q ≫ fst B S) r
  have sq : IsPullback f q' q (B ◁ x) := by
    refine IsPullback.of_bot ?_ ?_ (secondProjection_pullback x)
    · simpa [q'] using h
    · apply CartesianMonoidalCategory.hom_ext
      · simp [q', Category.assoc]
      · simpa [q', Category.assoc] using h.w
  have h' := leftFibrations.of_isPullback sq hq
  have : leftFibrations (fst B (Δ[0] : SSet.{v})) := by
    let : IsIso (fst B (Δ[0] : SSet.{v})) :=
      (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ _).1
        ⟨CartesianMonoidalCategory.tensorProductIsBinaryProduct B Δ[0]⟩
    exact rlp_of_isIso _ _
  have hcomp := leftFibrations.comp_mem _ _ h' this
  rwa [show q' ≫ fst B Δ[0] = f ≫ q ≫ fst B S from CartesianMonoidalCategory.lift_fst _ _] at hcomp

private theorem leftFibrations_of_trivial {X Y : SSet.{v}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : leftFibrations f := by
  change modelCategoryQuillen.I.rlp f at hf
  rw [← SSet.rlp_monomorphisms] at hf
  rintro _ _ _ @⟨n, k, hk⟩
  exact hf _ (monomorphisms.infer_property _)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_fixedConeLifts {K C D J : SSet.{v}} (ρ : D ⟶ C)
    (hρ : leftFibrations ρ) (r : K ⟶ D) (b : simplicialRightCone J ⟶ fatOvercategory (r ≫ ρ))
    (h : W (pullback.fst (pullback.snd ρ (coneBaseMap (r ≫ ρ) b))
      (simplicialRightConeDiagram.app J))) :
    W (pullback.fst (pullback.snd (fatSliceChange ρ r) b) (simplicialRightConeDiagram.app J)) := by
  let i := simplicialRightConeDiagram.app J
  let l := pullback.snd ρ (coneBaseMap (r ≫ ρ) b)
  let k := coneLiftParameter ρ (r ≫ ρ) b
  have hk := trivial_coneLiftParameter ρ (r ≫ ρ) b hρ
  have hfib : leftFibrations (k ≫ l) := leftFibrations.comp_mem _ _
    (leftFibrations_of_trivial hk) (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hρ)
  have hgeom : W (pullback.fst (k ≫ l) i) := (geometric_restriction_comp_iff k l i hk).2 h
  have hi := leftAnodyneExtensions_rightConeBaseInclusion_of_geometric (k ≫ l) hfib hgeom
  let q := lift (coneLiftBase ρ (r ≫ ρ) b) (coneLiftTarget ρ (r ≫ ρ) b)
  have hq := leftFibrations_coneLiftBaseProd ρ (r ≫ ρ) b hρ
  have hfst : q ≫ fst (simplicialRightCone J) (sectionSpace ρ (r ≫ ρ)) = k ≫ l :=
    CartesianMonoidalCategory.lift_fst _ _
  have hsnd : q ≫ snd (simplicialRightCone J) (sectionSpace ρ (r ≫ ρ)) =
      coneLiftTarget ρ (r ≫ ρ) b := CartesianMonoidalCategory.lift_snd _ _
  have hs := isPullback_fixedConeComparison ρ r b
  rw [← hsnd] at hs
  rw [← hfst] at hi
  let : (sectionSpace ρ (r ≫ ρ)).KanComplex := kanComplex_sectionSpace_left hρ _
  have hh := geometric_restriction_fixedFiber q hq _ _ _ hs i hi
  have eq : fixedConeComparison ρ r b ≫ q ≫ fst _ _ = pullback.snd (fatSliceChange ρ r) b :=
    (congrArg (fixedConeComparison ρ r b ≫ ·) hfst).trans (fixedConeComparison_base ρ r b)
  exact (congrArg (fun f : fixedConeLifts ρ r b ⟶ simplicialRightCone J ↦
    W (pullback.fst f i)) eq).mp hh

set_option backward.isDefEq.respectTransparency false in
private theorem leftFibrations_fatSliceChange {K C D : SSet.{v}}
    (ρ : D ⟶ C) (hρ : leftFibrations ρ) (r : K ⟶ D) :
    leftFibrations (fatSliceChange ρ r) := by
  let b := 𝟙 (fatOvercategory (r ≫ ρ))
  let q := lift (coneLiftBase ρ (r ≫ ρ) b) (coneLiftTarget ρ (r ≫ ρ) b)
  have hq := leftFibrations_coneLiftBaseProd ρ (r ≫ ρ) b hρ
  have hf : q ≫ fst (fatOvercategory (r ≫ ρ)) (sectionSpace ρ (r ≫ ρ)) =
      coneLiftBase ρ (r ≫ ρ) b := CartesianMonoidalCategory.lift_fst _ _
  have ht : q ≫ snd (fatOvercategory (r ≫ ρ)) (sectionSpace ρ (r ≫ ρ)) =
      coneLiftTarget ρ (r ≫ ρ) b := CartesianMonoidalCategory.lift_snd _ _
  have hs := isPullback_fixedConeComparison ρ r b
  rw [← ht] at hs
  have h := leftFibrations_fixedFiber q hq _ _ _ hs
  rw [hf, fixedConeComparison_base] at h
  have he : IsIso (pullback.fst (fatSliceChange ρ r) b) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  have eq := pullback.condition (f := fatSliceChange ρ r) (g := b)
  rw [show b = 𝟙 _ from rfl, Category.comp_id] at eq
  rw [← leftFibrations.cancel_left_of_respectsIso (pullback.fst (fatSliceChange ρ r) b), eq]
  exact h

private theorem fatSliceChange_comparison {K C D : SSet.{v}} (ρ : D ⟶ C) (r : K ⟶ D) :
    fatOvercategoryComparison r ≫ fatSliceChange ρ r =
      simplicialOvercategoryChange (r := r ≫ ρ) r (𝟙 K) ρ (Category.id_comp _) ≫
        fatOvercategoryComparison (r ≫ ρ) := by
  apply (fatOvercategoryHomEquiv (r ≫ ρ) _).injective
  apply Subtype.ext
  have h := fatOvercategoryHomEquiv_comparison r (𝟙 (simplicialOvercategory r))
  rw [Category.id_comp] at h
  rw [fatOvercategoryHomEquiv_change, fatOvercategoryHomEquiv_comparison, h,
    ← Category.id_comp (simplicialOvercategoryChange (r := r ≫ ρ) r (𝟙 K) ρ _),
    simplicialOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp,
    ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem fixedSlice_zigzag {K C D Q U : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] [Q.Quasicategory]
    (ρ : D ⟶ C) (hρ : leftFibrations ρ) (r : K ⟶ D)
    (p : K ⟶ C) (hr : r ≫ ρ = p) (a : Q ⟶ simplicialOvercategory p)
    (ha : categoricalEquivalences a)
    (f : U ⟶ Q) (hf : leftFibrations f) (e : U ≅ simplicialOvercategory r)
    (he : e.hom ≫ simplicialOvercategoryChange (r := p) r (𝟙 K) ρ
      ((Category.id_comp _).trans hr) = f ≫ a) :
    LeftFibrationCovariantZigzag (Over.mk f)
      ((Over.pullback (a ≫ fatOvercategoryComparison p)).obj
        (Over.mk (fatOvercategoryChange (r := p) r (𝟙 K) ρ ((Category.id_comp _).trans hr)))) := by
  subst p
  let b := a ≫ fatOvercategoryComparison (r ≫ ρ)
  let g := fatSliceChange ρ r
  let h := e.hom ≫ fatOvercategoryComparison r
  have w : h ≫ g = f ≫ b := by
    dsimp only [h, g, b]
    rw [Category.assoc, fatSliceChange_comparison, ← Category.assoc, he, Category.assoc]
  let m := pullback.lift h f w
  have hg := leftFibrations_fatSliceChange ρ hρ r
  have ht : leftFibrations (pullback.snd g b) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback g b) hg
  let : (fatOvercategory (r ≫ ρ)).Quasicategory := quasicategory_fatOvercategory _
  have hm : categoricalEquivalences m := by
    refine categoricalEquivalences_of_pullbackMap (r := 𝟙 Q) (p := b) (q := h)
      (IsPullback.of_id_snd (f := f)) (IsPullback.of_hasPullback g b).flip
      (quasicategoryIsofibrations_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hf))
      (quasicategoryIsofibrations_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hg))
      (by simp) w.symm (categoricalEquivalences.of_isIso _) ?_ ?_ ?_ ?_
    · exact categoricalEquivalences.comp_mem _ _ ha (categoricalEquivalences_fatOvercategoryComparison _)
    · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_fatOvercategoryComparison _)
    · simp [m]
    · simp [m]
  let j : Over.mk f ⟶ (Over.pullback b).obj (Over.mk g) := Over.homMk m (pullback.lift_snd _ _ _)
  exact LeftFibrationCovariantZigzag.of_vertexFibres j hf ht (fun z ↦
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (core_fiber_comparison_homotopyEquivalence hf ht j.left j.w z hm))

private theorem geometric_counit_iff {B T : SSet.{v}} {P Q : Over B}
    (h : LeftFibrationCovariantZigzag P Q) (i : T ⟶ B) :
    W (pullback.fst P.hom i) ↔ W (pullback.fst Q.hom i) := by
  have hh := h.geometric_restriction_iff i
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
private theorem fixedSlice_geometric {K C D T : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (ρ : D ⟶ C) (hρ : leftFibrations ρ) (r : K ⟶ D) (p : K ⟶ C) (hr : r ≫ ρ = p)
    {U : SSet.{v}} (a : U ⟶ simplicialOvercategory p) (ha : leftFibrations a)
    (e : U ≅ simplicialOvercategory r) (he : e.hom ≫
      simplicialOvercategoryChange (r := p) r (𝟙 K) ρ ((Category.id_comp _).trans hr) = a)
    (c : simplicialRightCone T ⟶ simplicialOvercategory p)
    (h : W (pullback.fst (pullback.snd ρ (c ≫ simplicialOvercategoryProjection p))
      (simplicialRightConeDiagram.app T))) :
    W (pullback.fst (pullback.snd a c) (simplicialRightConeDiagram.app T)) := by
  subst p
  let Q := simplicialOvercategory (r ≫ ρ)
  let : Q.Quasicategory := quasicategory_simplicialOvercategory _
  let g := fatSliceChange ρ r
  let b := fatOvercategoryComparison (r ≫ ρ)
  let i := simplicialRightConeDiagram.app T
  let R := Over.mk g
  have hz := fixedSlice_zigzag ρ hρ r (r ≫ ρ) rfl (𝟙 Q) (categoricalEquivalences.of_isIso _)
    a ha e (he.trans (Category.comp_id _).symm)
  have hz' : LeftFibrationCovariantZigzag (Over.mk a) ((Over.pullback b).obj R) :=
    (congrArg (fun k : Q ⟶ fatOvercategory (r ≫ ρ) ↦
      LeftFibrationCovariantZigzag (Over.mk a) ((Over.pullback k).obj R))
      (Category.id_comp b)).mp hz
  have hback := zigzag_pullback c hz'
  have hr' : leftFibrations ((Over.pullback (c ≫ b)).obj R).hom :=
    leftFibration_pullback (leftFibrations_fatSliceChange ρ hρ r) _
  have htrans := Relation.EqvGen.trans _ _ _ hback
    (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp c b).app R).symm hr')
  apply (geometric_counit_iff htrans i).2
  change W (pullback.fst (pullback.snd g (c ≫ b)) i)
  apply geometric_fixedConeLifts ρ hρ r (c ≫ b)
  have hp : coneBaseMap (r ≫ ρ) (c ≫ b) = c ≫ simplicialOvercategoryProjection (r ≫ ρ) := by
    change (c ≫ b) ≫ fatOvercategoryProjection (r ≫ ρ) = _
    rw [Category.assoc, fatOvercategoryComparison_projection]
  exact (congrArg (fun a : simplicialRightCone T ⟶ C ↦
    W (pullback.fst (pullback.snd ρ a) i)) hp).mpr h

set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma 5.1.6.7. An object of the literal overcategory is completely compact if its
projection is completely compact at the same smallness bound. The proof uses the existence
of small colimits in the ambient category, which is part of presentability. It works over
any diagram in the ambient universe. -/
theorem IsCompletelyCompact.overcategory {K C : SSet.{v}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{s,v} C) (p : K ⟶ C)
    (x : (simplicialOvercategory p) _⦋0⦌)
    (hx : IsCompletelyCompact.{s,v}
      ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x)) :
    IsCompletelyCompact.{s,v} x := by
  let Q := simplicialOvercategory p
  let : Q.Quasicategory := quasicategory_simplicialOvercategory p
  let π := simplicialOvercategoryProjection p
  let x₀ := (SSet.const x : (Δ[0] : SSet.{v}) ⟶ Q)
  let y := π.app (op ⦋0⦌) x
  let D := simplicialUndercategory (x₀ ≫ π)
  let : D.Quasicategory := quasicategory_simplicialUndercategory _
  let ρ := simplicialUndercategoryProjection (x₀ ≫ π)
  let r := overcategoryDiagramTranspose p x₀
  let a := simplicialUndercategoryProjection x₀
  have hρ : leftFibrations ρ :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have ha : leftFibrations a :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  intro J _ c hc
  let i := simplicialRightConeDiagram.app J
  have hc' : IsColimitDiagram (c ≫ π) := by
    obtain ⟨c₀, w, h₀⟩ := hC (K := J) ((i ≫ c) ≫ π)
    let z := (simplicialUndercategoryVertexEquiv ((i ≫ c) ≫ π)).symm ⟨c₀, w⟩
    have hz : IsInfinityColimit ((i ≫ c) ≫ π) z := by
      rw [isInfinityColimit_iff_isColimitDiagram]
      dsimp only [z]
      rw [Equiv.apply_symm_apply]
      exact h₀
    exact (isColimitDiagram_iff_isColimitDiagram_comp_projection p c ⟨z, hz⟩).1 hc
  have hx' : W (pullback.fst (pullback.snd ρ (c ≫ π)) i) := by
    have hz := fixedSource_zigzag_pointUnder y
    have eq : (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) = x₀ ≫ π := (SSet.const_comp _ _).symm
    change LeftFibrationCovariantZigzag (Over.mk (fixedSourceArrowsTarget y))
      (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) y))) at hz
    rw [eq] at hz
    exact (geometric_counit_iff (zigzag_pullback (c ≫ π) hz) i).1 (hx (c ≫ π) hc')
  have hslice := fixedSlice_geometric ρ hρ r p (overcategoryDiagramTranspose_projection p x₀) a ha
    (simplicialUndercategoryOvercategoryIso p x₀)
    (simplicialUndercategoryOvercategoryIso_hom_change p x₀) c hx'
  exact (geometric_counit_iff (zigzag_pullback c (fixedSource_zigzag_pointUnder x)) i).2 hslice

end

end HigherToposTheory
