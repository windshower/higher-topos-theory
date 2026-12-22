module

public import HigherToposTheory.Chapter7.SieveDescentSections

import HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter3.RelativeNerveCovariantFibrations
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter4.StrictKanPullbacks
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter7.SieveDescentLimits

/-!
# Pullbacks of strict simplicial sheaves along fibrations

Let `B` be a preorder with a notion of covering sieves, for example the open subsets of a space. A
presheaf of Kan complexes on `B` is a (strict simplicial) sheaf if it is local at the covering
sieves in the projective model structure (`IsSimplicialPresheafSheaf`, compare
[HTT §7.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715)). We show that a pullback
`F ×_G Y` of presheaves of simplicial sets is a sheaf if `F`, `G` and `Y` are sheaves and
`F(V) ⟶ G(V)` is a Kan fibration for every `V`.

## Proof

By `isLocalAtCoveringSieve_iff_sectionSpaceRestriction`, locality at a sieve says that sections of
the relative nerve over the nerve of `{V // V ≤ U}ᵒᵖ` restrict to sections over the sieve by a weak
equivalence. The relative nerve is a right adjoint, so it preserves pullbacks, and so does the
formation of sections. It takes `F ⟶ G` to a left fibration, which gives Kan fibrations on sections.
So the restriction map for `F ×_G Y` is a map of pullbacks of Kan complexes along Kan fibrations,
given by the restriction maps for `F`, `G` and `Y`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open RelativeNerve

noncomputable section

/-- Sections of a strict pullback over a base are the pullback of the sections. -/
private theorem isPullback_sectionSpacePostcompose {A S E F G Y : SSet.{u}} {a : E ⟶ F} {b : E ⟶ Y}
    {p : F ⟶ G} {q : Y ⟶ G} (h : IsPullback a b p q) (πE : E ⟶ S) (πF : F ⟶ S) (πG : G ⟶ S)
    (πY : Y ⟶ S) (ha : a ≫ πF = πE) (hb : b ≫ πY = πE) (hp : p ≫ πG = πF) (hq : q ≫ πG = πY)
    (s : A ⟶ S) :
    IsPullback (sectionSpacePostcompose πE πF a ha s) (sectionSpacePostcompose πE πY b hb s)
      (sectionSpacePostcompose πF πG p hp s) (sectionSpacePostcompose πY πG q hq s) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst ((ihom A).map πF) (functionSpaceDiagramPoint s))
    (h₂₂ := pullback.fst ((ihom A).map πG) (functionSpaceDiagramPoint s))
    (v₁₃ := (ihom A).map p) ?_ ?_ (sectionSpacePostcompose_isPullback πF πG p hp s)
  · have h₁ := (sectionSpacePostcompose_isPullback πE πY b hb s).paste_horiz (h.map (ihom A))
    have e₁ : sectionSpacePostcompose πE πF a ha s ≫ pullback.fst _ _ =
        pullback.fst ((ihom A).map πE) (functionSpaceDiagramPoint s) ≫ (ihom A).map a :=
      pullback.lift_fst _ _ _
    have e₂ : sectionSpacePostcompose πY πG q hq s ≫ pullback.fst _ _ =
        pullback.fst ((ihom A).map πY) (functionSpaceDiagramPoint s) ≫ (ihom A).map q :=
      pullback.lift_fst _ _ _
    rwa [e₁, e₂]
  · apply pullback.hom_ext
    · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, ← Functor.map_comp, h.w]
    · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_snd]

variable {B : Type u} [Preorder B]

/-- **Pullbacks of strict simplicial sheaves.** Let `E` be the pullback of `p : F ⟶ G` and `Y ⟶ G`,
where `F(V) ⟶ G(V)` is a Kan fibration for all `V` and all values are Kan complexes. If `F`, `G` and
`Y` are sheaves for a family of covering sieves, then so is `E`. -/
theorem isSimplicialPresheafSheaf_of_isPullback {covers : B → Set B → Prop}
    {E F G Y : Bᵒᵖ ⥤ SSet.{u}} {a : E ⟶ F} {b : E ⟶ Y} {p : F ⟶ G} {q : Y ⟶ G}
    (h : IsPullback a b p q) (hp : ∀ V, Fibration (p.app V)) (hE : ∀ V, (E.obj V).KanComplex)
    (hF : ∀ V, (F.obj V).KanComplex) (hG : ∀ V, (G.obj V).KanComplex)
    (hY : ∀ V, (Y.obj V).KanComplex) (hsF : IsSimplicialPresheafSheaf covers F)
    (hsG : IsSimplicialPresheafSheaf covers G) (hsY : IsSimplicialPresheafSheaf covers Y) :
    IsSimplicialPresheafSheaf covers E := by
  rw [isSimplicialPresheafSheaf_iff_sectionSpaceRestriction _ _ ‹_›] at *
  intro U S hS hU hc
  have key {H : Bᵒᵖ ⥤ SSet.{u}} (hH : ∀ V, (H.obj V).KanComplex) :=
    weakEquivalence_restriction_iff_homotopyInverse (leftFibrations_relativeNerveProjection H hH)
      (nerveOfSetMap (T := Set.Iic U) hU) (nerveOfSet (Set.Iic U)).hom
  have hF' := (key hF).1 (hsF U S hS hU hc)
  have hG' := (key hG).1 (hsG U S hS hU hc)
  have hY' := (key hY).1 (hsY U S hS hU hc)
  refine (key hE).2 ?_
  -- The square of section spaces over a map `s` to the nerve.
  let N (H : Bᵒᵖ ⥤ SSet.{u}) := relativeNerveProjection H
  have : PreservesLimits (relativeNerveFunctor (C := Bᵒᵖ)) :=
    RelativeNerve.adjunction.rightAdjoint_preservesLimits
  have hN : IsPullback (relativeNerveMap a) (relativeNerveMap b) (relativeNerveMap p)
      (relativeNerveMap q) :=
    (h.map (relativeNerveFunctor (C := Bᵒᵖ))).map (Over.forget _)
  let σ {H H' : Bᵒᵖ ⥤ SSet.{u}} (η : H ⟶ H') {A : SSet.{u}} (s : A ⟶ nerve Bᵒᵖ) :=
    sectionSpacePostcompose (N H) (N H') (relativeNerveMap η) (relativeNerveMap_projection η) s
  have hpb {A : SSet.{u}} (s : A ⟶ nerve Bᵒᵖ) : IsPullback (σ a s) (σ b s) (σ p s) (σ q s) :=
    isPullback_sectionSpacePostcompose hN _ _ _ _ _ _ _ _ s
  have kan {H : Bᵒᵖ ⥤ SSet.{u}} (hH : ∀ V, (H.obj V).KanComplex) {A : SSet.{u}}
      (s : A ⟶ nerve Bᵒᵖ) : (sectionSpace (N H) s).KanComplex :=
    kanComplex_sectionSpace_left (leftFibrations_relativeNerveProjection H hH) s
  have fib {A : SSet.{u}} (s : A ⟶ nerve Bᵒᵖ) : Fibration (σ p s) := by
    have := kan hG s
    refine fibration_of_leftFibrations_of_kanComplex _ (leftFibrations.of_isPullback
      (sectionSpacePostcompose_isPullback _ _ _ _ _) (leftFibrations_ihom_map A ?_))
    exact (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_relativeNerveMap p hp)
  let s : nerve (Set.Iic U : Type u)ᵒᵖ ⟶ nerve Bᵒᵖ := (nerveOfSet (Set.Iic U)).hom
  let i := nerveOfSetMap (T := Set.Iic U) hU
  let r (H : Bᵒᵖ ⥤ SSet.{u}) := sectionSpaceRestriction i (N H) s
  have nat {H H' : Bᵒᵖ ⥤ SSet.{u}} (η : H ⟶ H') : r H ≫ σ η (i ≫ s) = σ η s ≫ r H' :=
    sectionSpaceRestriction_postcompose (P := Over.mk (N H)) (Q := Over.mk (N H'))
      (Over.homMk (relativeNerveMap η) (relativeNerveMap_projection η)) s i
  have k₁ := kan hF s
  have k₂ := kan hF (i ≫ s)
  have k₃ := kan hG s
  have k₄ := kan hG (i ≫ s)
  have k₅ := kan hY s
  have k₆ := kan hY (i ≫ s)
  have k₇ := kan hE s
  have k₈ := kan hE (i ≫ s)
  have f₁ := fib s
  have f₂ := fib (i ≫ s)
  have k₉ : (pullback (σ p s) (σ q s)).KanComplex :=
    kanComplex_of_isPullback (IsPullback.of_hasPullback _ _)
  have k₁₀ : (pullback (σ p (i ≫ s)) (σ q (i ≫ s))).KanComplex :=
    kanComplex_of_isPullback (IsPullback.of_hasPullback _ _)
  change HasSimplicialHomotopyInverse (r E)
  refine hasSimplicialHomotopyInverse_of_iso_square _ _ (hpb s).isoPullback.inv
    (hpb (i ≫ s)).isoPullback.inv ?_ (hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (r Y) (r F) (r G) (nat q) (nat p) hY' hF' hG')
  refine (hpb (i ≫ s)).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_fst, pullback.lift_fst, nat,
      IsPullback.isoPullback_inv_fst_assoc]
  · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_snd, pullback.lift_snd, nat,
      IsPullback.isoPullback_inv_snd_assoc]

end

end HigherToposTheory
