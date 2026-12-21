module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowRelativeStrictification
public import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
public import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeNerve
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev ff := fullyFaithfulSSetULift.{u, u + 1}

private instance : PreservesFiniteLimits L.{u} := by
  unfold L SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

private theorem rightFibrations_of_ulift {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations (L.map p)) : rightFibrations p := by
  rintro _ _ _ @⟨n, i, hi⟩
  let j := (SSet.horn.{u} (n + 1) i).ι
  let a := uliftHornIso.{u, u + 1} (n + 1) i
  let b := uliftStdIso.{u, u + 1} ⦋n + 1⦌
  let e : Arrow.mk (L.map j) ≅ Arrow.mk Λ[n + 1, i].ι :=
    Arrow.isoMk a b (uliftHornIso_ι (n + 1) i).symm
  have h := (HasLiftingProperty.iff_of_arrow_iso_left e (L.map p)).2
    (hp _ (rightHornInclusions.intro i hi))
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨l⟩ := (h.sq_hasLift (sq.map L)).exists_lift
  refine CommSq.HasLift.mk' ⟨ff.preimage l.l, ?_, ?_⟩
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_left
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_right

private theorem leftFibrations_ulift_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    leftFibrations (L.map p) ↔ leftFibrations p := by
  rw [leftFibrations_iff_op_rightFibrations, leftFibrations_iff_op_rightFibrations]
  change rightFibrations (L.map (opFunctor.map p)) ↔ rightFibrations (opFunctor.map p)
  exact ⟨rightFibrations_of_ulift, rightFibrations_ulift⟩

private abbrev liftedLeftFibration {K : SSet.{u}} (P : Over K) : Over (L.obj K) :=
  (Over.post L).obj P

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPointFiberSquare {K : SSet.{u}} (P : Over K) (v : (Δ[0] : SSet.{u}) ⟶ K) :
    IsPullback (L.map (pullback.fst P.hom v))
      (L.map (pullback.snd P.hom v) ≫ (uliftStdIso.{u,u+1} ⦋0⦌).hom) (L.map P.hom)
      ((uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ L.map v) := by
  let b := uliftStdIso.{u,u+1} ⦋0⦌
  apply ((IsPullback.of_hasPullback P.hom v).map L).of_iso
    (Iso.refl _) (Iso.refl _) b (Iso.refl _)
  · simp
  · simp [b]
  · simp
  · simp [b]

private abbrev liftedPointFiberIso {K : SSet.{u}} (P : Over K) (v : (Δ[0] : SSet.{u}) ⟶ K) :=
  (liftedPointFiberSquare P v).isoPullback

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPointFiberIso_naturality {K : SSet.{u}} {P Q : Over K}
    (f : P ⟶ Q) (v : (Δ[0] : SSet.{u}) ⟶ K) :
    let v' := (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ L.map v
    (liftedPointFiberIso P v).hom ≫ ((Over.pullback v').map ((Over.post L).map f)).left =
      L.map (((Over.pullback v).map f).left) ≫ (liftedPointFiberIso Q v).hom := by
  dsimp only [liftedPointFiberIso]
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst]
    change (liftedPointFiberSquare P v).isoPullback.hom ≫ pullback.fst (L.map P.hom) _ ≫
      L.map f.left = L.map _ ≫ (liftedPointFiberSquare Q v).isoPullback.hom ≫
        pullback.fst (L.map Q.hom) _
    rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_fst,
      ← Functor.map_comp, ← Functor.map_comp, pullback.lift_fst]
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd]
    change (liftedPointFiberSquare P v).isoPullback.hom ≫ pullback.snd (L.map P.hom) _ =
      L.map _ ≫ (liftedPointFiberSquare Q v).isoPullback.hom ≫ pullback.snd (L.map Q.hom) _
    rw [IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd, ← Functor.map_comp_assoc,
      pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedLeftFibration_covariant {K : SSet.{u}} {P Q : Over K}
    (hP : leftFibrations P.hom) (hQ : leftFibrations Q.hom)
    (f : P ⟶ Q) (hf : covariantHEquivalences K f) :
    LeftFibrationCovariantZigzag (liftedLeftFibration P) (liftedLeftFibration Q) := by
  apply LeftFibrationCovariantZigzag.of_vertexFibres ((Over.post L).map f)
    ((leftFibrations_ulift_iff _).2 hP) ((leftFibrations_ulift_iff _).2 hQ)
  intro v
  let b := uliftStdIso.{u,u+1} ⦋0⦌
  let w := ff.preimage (b.hom ≫ v)
  have hv : b.inv ≫ L.map w = v := by
    rw [ff.map_preimage, Iso.inv_hom_id_assoc]
  rw [← hv]
  let W := simplicialGeometricWeakEquivalences.{u+1}
  apply (W.cancel_left_of_respectsIso (liftedPointFiberIso P w).hom _).1
  rw [liftedPointFiberIso_naturality, W.cancel_right_of_respectsIso]
  exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
    ((covariantHEquivalences_iff_geometric_vertexFibres f hP hQ).1 hf w)

set_option backward.isDefEq.respectTransparency false in
/-- On a lifted ordinary nerve, the pointed family of any coherent spaces
diagram is covariantly equivalent to the pointed family of a strict Kan
diagram, over the entire same nerve. -/
theorem exists_strictKanDiagramPointedComparison {C : Type u} [SmallCategory C]
    (d : (SSet.uliftFunctor.{u+1,u}).obj (nerve C) ⟶ spaces.{u}) :
    ∃ (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex),
      LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection d))
        (Over.mk (pullback.snd pointedSpacesProjection (strictKanDiagramNerve F hF))) := by
  let q := pullback.fst d pointedSpacesProjection
  let E := pullback d pointedSpacesProjection
  have hq : leftFibrations q :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip leftFibrations_pointedSpacesProjection
  let : FunctorToTypes.Small.{u} (L.obj (nerve C)) := fun i ↦ small_of_injective
    (ULift.down_injective : Function.Injective (ULift.down : ULift.{u+1} ((nerve C).obj i) → _))
  let : FunctorToTypes.Small.{u} E := fun _ ↦ small_pointedSpacesPullback_degree d _
  let e := simplicialShrinkLiftIso E
  let p := ff.preimage (e.hom ≫ q)
  have hp' : L.map p = e.hom ≫ q := ff.map_preimage _
  have hp : leftFibrations p := (leftFibrations_ulift_iff _).1
    (hp'.symm ▸ (leftFibrations.cancel_left_of_respectsIso e.hom q).2 hq)
  let P := Over.mk p
  obtain ⟨G, hG, a, ha⟩ := RelativeNerve.exists_covariantComparison_to_strictRelativeNerve P
  let F := G ⋙ opFunctor
  have hF (c : C) : (F.obj c).KanComplex := by
    let : (G.obj c).KanComplex := hG c
    exact inferInstanceAs (G.obj c).op.KanComplex
  refine ⟨F, hF, ?_⟩
  let eP : liftedLeftFibration P ≅ Over.mk q := Over.isoMk e hp'.symm
  let eQ : Over.mk q ≅ Over.mk (pullback.snd pointedSpacesProjection d) :=
    Over.isoMk (pullbackSymmetry d pointedSpacesProjection) (by simp [q])
  have hQ : leftFibrations (pullback.snd pointedSpacesProjection d) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hz := LeftFibrationCovariantZigzag.of_iso (eP ≪≫ eQ) hQ
  have hm := liftedLeftFibration_covariant hp (leftFibrations_relativeNerveProjection G hG) a ha
  let i : G ≅ F ⋙ opFunctor :=
    (Functor.rightUnitor G).symm ≪≫ Functor.isoWhiskerLeft G opFunctorCompOpFunctorIso.symm ≪≫
      (Functor.associator G opFunctor opFunctor).symm
  let eG := (Over.post L).mapIso (relativeNerveFunctor.mapIso i)
  have hi : leftFibrations ((relativeNerveFunctor.obj (F ⋙ opFunctor)).hom) :=
    leftFibrations_relativeNerveProjection _ (fun c ↦ by
      let : (F.obj c).KanComplex := hF c
      exact inferInstanceAs (F.obj c).op.KanComplex)
  have hj := LeftFibrationCovariantZigzag.of_iso eG ((leftFibrations_ulift_iff _).2 hi)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hz)
    (Relation.EqvGen.trans _ _ _ hm (Relation.EqvGen.trans _ _ _ hj
      (strictKanDiagram_relativeNerve_classifies F hF)))

/-- Restricting a comparison of the entire pointed family gives a comparison
of the pointed families of the literal restricted diagrams. -/
theorem pointedComparison_restrict {A B : SSet.{u + 1}} {b c : B ⟶ spaces.{u}}
    (h : LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection b))
      (Over.mk (pullback.snd pointedSpacesProjection c))) (f : A ⟶ B) :
    LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection (f ≫ b)))
      (Over.mk (pullback.snd pointedSpacesProjection (f ≫ c))) := by
  let P := Over.mk pointedSpacesProjection.{u}
  let hb := (Over.pullbackComp f b).app P
  let hc := (Over.pullbackComp f c).app P
  have leftPb {S T E : SSet.{u + 1}} {p : E ⟶ T} (k : S ⟶ T) (hp : leftFibrations p) :
      leftFibrations (pullback.snd p k) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have h₁ : LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection (f ≫ b)))
      ((Over.pullback f).obj (Over.mk (pullback.snd pointedSpacesProjection b))) :=
    LeftFibrationCovariantZigzag.of_iso hb (leftPb f (leftPb b leftFibrations_pointedSpacesProjection))
  have h₂ : LeftFibrationCovariantZigzag
      ((Over.pullback f).obj (Over.mk (pullback.snd pointedSpacesProjection c)))
        (Over.mk (pullback.snd pointedSpacesProjection (f ≫ c))) :=
    LeftFibrationCovariantZigzag.of_iso hc.symm (leftPb (f ≫ c) leftFibrations_pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _ h₁ (Relation.EqvGen.trans _ _ _ (compactPullbackZigzag h f) h₂)

end

end HigherToposTheory
