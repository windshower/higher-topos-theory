module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ActualMarkedTrialCone
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TrialLegMarkedAction
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientMarkedUniverseComparison
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.CoconeComponentsRetract
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteComponentsGoal
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ActualMarkedTrialCone
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientTwoTipLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TrialLegMarkedAction
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TrialLegReadback
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.OriginalMarkedCone
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientMarkedUniverseComparison
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientOriginalFlagLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ShrunkMarkedConeDiagram
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedSmallUniverse
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeTrialModel
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation

public section

open CategoryTheory EnrichedCategory Opposite SSet
open HigherToposTheory.MarkedSSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {P : Type (u + 1)} [PartialOrder P]

private abbrev originalCone := simplicialLeftCone (nerve P).op ⟶ ambientOppositeCatInfinity.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem originalConeValue (c : originalCone (P := P)) (x : oppositeFlags (WithTop P)) :
    (markedPresheafFromTopFlagCone P c).value x =
      ambientMarkedValue ((labelFromTopFlagCone P c).obj x) := by
  unfold markedPresheafFromTopFlagCone
  rw [MarkedSimplicialPresheafDiagram.restrict_value]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem originalConeStageValue (c : originalCone (P := P)) (p : P) :
    (baseMarkedCone (markedPresheafFromTopFlagCone P c)).value (op ⟨p⟩) =
      ambientMarkedValue ((labelFromTopFlagCone P c).obj (flagStage p)) := by
  unfold baseMarkedCone
  rw [MarkedSimplicialPresheafDiagram.restrict_value]
  exact originalConeValue c (flagStage p)

private abbrev stageValue (c : originalCone (P := P)) (p : P) :=
  (baseMarkedCone (markedPresheafFromTopFlagCone P c)).value (op ⟨p⟩)

private instance smallOriginalConeStage (c : originalCone (P := P)) (p : P) :
    FunctorToTypes.Small.{u} (stageValue c p).obj := by
  unfold stageValue
  rw [originalConeStageValue]
  exact smallAmbientMarkedValue _

private instance smallOriginalConeTip (c : originalCone (P := P)) :
    FunctorToTypes.Small.{u} ((markedPresheafFromTopFlagCone P c).value (coneTip P)).obj := by
  rw [originalConeValue]
  exact smallAmbientMarkedValue _

set_option backward.isDefEq.respectTransparency false in
private theorem naturalOriginalConeStage (c : originalCone (P := P)) (p : P) :
    IsNaturallyMarkedQuasicategory (stageValue c p) := by
  unfold stageValue
  rw [originalConeStageValue]
  exact isNaturallyMarkedQuasicategory_ambientMarkedValue _

set_option backward.isDefEq.respectTransparency false in
private theorem naturalOriginalConeTip (c : originalCone (P := P)) :
    IsNaturallyMarkedQuasicategory ((markedPresheafFromTopFlagCone P c).value (coneTip P)) := by
  rw [originalConeValue]
  exact isNaturallyMarkedQuasicategory_ambientMarkedValue _

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev V := markedUniverseLift.{u}
private abbrev liftFF := fullyFaithfulSSetULift.{u,u+1}

set_option backward.isDefEq.respectTransparency false in
private theorem lift_shrunk_leg_comp {R B : MarkedSSet.{u+1}} [FunctorToTypes.Small.{u} R.obj]
    [FunctorToTypes.Small.{u} B.obj] {Q : MarkedSSet.{u}}
    (a : shrinkMarked R ⟶ Q) (t : B ⟶ R) :
    V.map (shrinkMarkedMap t ≫ a) =
      (shrinkMarkedIso B).hom ≫ t ≫ (shrinkMarkedIso R).inv ≫ V.map a := by
  rw [Functor.map_comp]
  symm
  rw [← Category.assoc (shrinkMarkedIso B).hom t, ← shrinkMarkedIso_naturality t,
    Category.assoc, Iso.hom_inv_id_assoc]


private theorem comp_cast_inverse {M N Q A : SSet.{u}} (h : M = N) (f : A ⟶ N) (g : N ⟶ Q) :
    (f ≫ eqToHom h.symm) ≫ eqToHom h ≫ g = f ≫ g := by
  subst M
  simp

private theorem post_cast_inverse {A M N : SSet.{u}} (h : M = N) (f : A ⟶ M) :
    (f ≫ eqToHom h) ≫ eqToHom h.symm = f := by
  subst N
  simp

section TrialComponents

variable [CategoryTheory.IsFiltered P]

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem trialActualComponents
    (c : originalCone (P := P)) (Q : MarkedSSet.{u}) (hQ : IsNaturallyMarkedQuasicategory Q)
    [FunctorToTypes.Small.{u} (globalMarkedConeCoend P (baseMarkedCone
      (markedPresheafFromTopFlagCone P c))).obj]
    (a : shrinkMarked (globalMarkedConeCoend P (baseMarkedCone
      (markedPresheafFromTopFlagCone P c))) ⟶ Q)
    (A : SSet.{u})
    (h : ∀ f : A ⟶ Q.obj, ∃ (p : P) (g : A ⟶ (shrinkMarked (stageValue c p)).obj),
      let _ : Q.obj.Quasicategory := hQ.1
      functionSpaceIsoClass (g ≫ (shrinkMarkedMap
        (globalBoundLeg (baseMarkedCone (markedPresheafFromTopFlagCone P c)) p) ≫ a).hom) =
          functionSpaceIsoClass f) :
    let G := markedPresheafFromTopFlagCone P c
    let R := globalMarkedConeCoend P (baseMarkedCone G)
    let aH : R ⟶ V.obj Q := (shrinkMarkedIso R).inv ≫ V.map a
    CatInfinityCoconeComponents A (ambientFlagCone
      (ambientLabelOfMarkedPresheaf
        (replaceMarkedConeTip G (V.obj Q) aH)
        (trialFlagLabelObj (labelFromTopFlagCone P c) (ambientTrialLabel Q hQ))
        (trialFlagLabelValue (labelFromTopFlagCone P c) (ambientTrialLabel Q hQ)
          (V.obj Q) aH (ambientTrialMarkingIso Q hQ)))) := by
  intro G R aH
  let : Q.obj.Quasicategory := hQ.1
  let tip := ambientTrialLabel Q hQ
  let v := trialFlagLabelObj (labelFromTopFlagCone P c) tip
  let e := trialFlagLabelValue (labelFromTopFlagCone P c) tip (V.obj Q) aH (ambientTrialMarkingIso Q hQ)
  let φ := ambientLabelOfMarkedPresheaf (replaceMarkedConeTip G (V.obj Q) aH) v e
  let d := ambientFlagCone φ
  change CatInfinityCoconeComponents A d
  have ha : catInfinityUnderlying (catInfinityCoconeApex d) = Q.obj :=
    congrArg ambientUnderlyingObj (ambientFlagCone_apex φ)
  intro f
  obtain ⟨p, g, hg⟩ := h (f ≫ eqToHom ha)
  let x := flagTip (P := P)
  let y := flagStage p
  let z := oppositePosetPoint p
  let t := globalBoundLeg (baseMarkedCone G) p
  let l := ambientOppositeHomVertexMap ((φ.map x y).app (op ⦋0⦌)
    ((CategoryTheory.Functor.const _).obj (edge (a := (p : WithTop P)) le_top)))
  have hs : catInfinityUnderlying ((simplicialLeftConeDiagram.app (nerve P).op ≫ d).app (op ⦋0⦌) z) =
      ambientUnderlyingObj (φ.obj y) := congrArg ambientUnderlyingObj (ambientFlagCone_stage φ p)
  let g' : A ⟶ ambientUnderlyingObj (φ.obj y) :=
    liftFF.preimage (U.map g ≫ (shrinkMarkedIso (stageValue c p)).hom.hom ≫ (e y).hom.hom)
  have ht : U.map (g ≫ (shrinkMarkedMap t ≫ a).hom) =
      U.map g ≫ (shrinkMarkedIso (stageValue c p)).hom.hom ≫ (t ≫ aH).hom := by
    have h' := congrArg MarkedSSet.Hom.hom (lift_shrunk_leg_comp a t)
    rw [Functor.map_comp]
    exact congrArg (U.map g ≫ ·) h'
  have hov : U.map l = (e y).inv.hom ≫ (t ≫ aH).hom := by
    have h₀ : U.map l = (e y).inv.hom ≫ (t ≫ aH).hom ≫ (e x).hom.hom :=
      trialEndpointFlag_evaluation G (V.obj Q) aH v e p
    have h₁ : (e x).hom.hom = 𝟙 _ := rfl
    exact h₀.trans ((congrArg ((e y).inv.hom ≫ (t ≫ aH).hom ≫ ·) h₁).trans
      (congrArg ((e y).inv.hom ≫ ·) (Category.comp_id _)))
  have hg' : g' ≫ l = g ≫ (shrinkMarkedMap t ≫ a).hom := by
    apply liftFF.map_injective
    rw [Functor.map_comp, liftFF.map_preimage, ht, hov]
    have hv := congrArg MarkedSSet.Hom.hom (e y).hom_inv_id
    change (e y).hom.hom ≫ (e y).inv.hom = 𝟙 _ at hv
    simp only [Category.assoc, ← Category.assoc (e y).hom.hom (e y).inv.hom, hv, Category.id_comp]
  let gD := g' ≫ eqToHom hs.symm
  refine ⟨z, gD, ?_⟩
  have hread : catInfinityCoconeLeg d z ≫ eqToHom ha = eqToHom hs ≫ l :=
    ambientFlagCone_leg_readback φ p
  have hgd : (gD ≫ catInfinityCoconeLeg d z) ≫ eqToHom ha =
      g ≫ (shrinkMarkedMap t ≫ a).hom := by
    calc
      _ = gD ≫ (catInfinityCoconeLeg d z ≫ eqToHom ha) := Category.assoc _ _ _
      _ = gD ≫ eqToHom hs ≫ l := congrArg (gD ≫ ·) hread
      _ = g' ≫ l := comp_cast_inverse hs g' l
      _ = _ := hg'
  calc
    _ = functionSpaceIsoClass (((gD ≫ catInfinityCoconeLeg d z) ≫ eqToHom ha) ≫ eqToHom ha.symm) :=
      congrArg functionSpaceIsoClass (post_cast_inverse ha (gD ≫ catInfinityCoconeLeg d z)).symm
    _ = functionSpaceIsoClass ((g ≫ (shrinkMarkedMap t ≫ a).hom) ≫ eqToHom ha.symm) := by rw [hgd]
    _ = functionSpaceIsoClass f := by
      rw [← post_functionSpaceIsoClass, hg, post_functionSpaceIsoClass]
      exact congrArg functionSpaceIsoClass (post_cast_inverse ha f)

end TrialComponents



section ActualComponents

variable [Small.{u} P] [CategoryTheory.IsFiltered P]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every component of the finite test in the chosen coherent colimit
factors through a literal original stage of the filtered diagram. -/
private theorem finiteComponents_of_actualPosetColimit
    {I : Type u} [SmallCategory I] [CategoryTheory.IsFiltered I] (j : I ⥤ P) [j.Final]
    (c : originalCone (P := P)) (hc : IsLimitDiagram c) (A : SSet.{u}) [A.Finite] :
    CatInfinityCoconeComponents A c := by
  let p := simplicialLeftConeDiagram.app (nerve P).op ≫ c
  have hc' : IsInfinityLimit p (leftConeVertex p c rfl) := hc
  let G := markedPresheafFromTopFlagCone P c
  let F := baseMarkedCone G
  let N := G.value (coneTip P)
  let t := originalMarkedConeMap G
  let : ∀ p : P, FunctorToTypes.Small.{u} (stage F p).obj := smallOriginalConeStage c
  let : FunctorToTypes.Small.{u} N.obj := smallOriginalConeTip c
  obtain ⟨Q, a, b, hQ, hab, h⟩ := exists_trialOfShrunkMarkedCone j F
    (naturalOriginalConeStage c) (naturalOriginalConeTip c) t
  let R := globalMarkedConeCoend P F
  let aH : R ⟶ V.obj Q := (shrinkMarkedIso R).inv ≫ V.map a
  let bH : V.obj Q ⟶ N := V.map b ≫ (shrinkMarkedIso N).hom
  have habH : aH ≫ bH = t := trialFactorization_lift t a b hab
  have htrial : ∀ f : A ⟶ Q.obj, ∃ (p : P) (g : A ⟶ (shrinkMarked (stageValue c p)).obj),
      let _ : Q.obj.Quasicategory := hQ.1
      functionSpaceIsoClass (g ≫ (shrinkMarkedMap (globalBoundLeg F p) ≫ a).hom) =
        functionSpaceIsoClass f := by
    intro f
    obtain ⟨i, g, hg⟩ := h A f
    exact ⟨j.obj i, g, hg⟩
  obtain ⟨d, hd, ⟨cmp⟩, rfl⟩ := actualMarkedTrialCone c (ambientTrialLabel Q hQ) (V.obj Q)
    (ambientTrialMarkingIso Q hQ) aH bH habH
  exact CatInfinityCoconeComponents.of_comparison p rfl hd hc' cmp
    (trialActualComponents c Q hQ a A htrial)

end ActualComponents

private def posetULiftEquivalence (S : Type u) [PartialOrder S] : S ≌ ULift.{u+1,u} S where
  functor := upPoset S
  inverse := downPoset S
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem catInfinityCoconeComponents_liftedFilteredPoset (S : Type u) [PartialOrder S]
    [CategoryTheory.IsFiltered S]
    (c : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve S)) ⟶ filteredColimitCatInfinity.{u})
    (hc : IsColimitDiagram c) (A : SSet.{u}) [A.Finite] :
    CatInfinityCoconeComponents A (catInfinityOppositeCocone c) := by
  let eC := posetULiftEquivalence S
  let : CategoryTheory.IsFiltered (ULift.{u+1,u} S) := CategoryTheory.IsFiltered.of_equivalence eC
  let : Small.{u} (ULift.{u+1,u} S) := small_of_injective ULift.down_injective
  let e := posetNerveULiftIso S
  let cH := simplicialRightConeFunctor.map e.inv ≫ c
  have hcH : IsColimitDiagram cH := (HigherToposTheory.isColimitDiagram_iff_of_iso e.symm c).1 hc
  let cO := catInfinityOppositeCocone cH
  have hcO : IsLimitDiagram cO := (isLimitDiagram_catInfinityOppositeCocone_iff cH).2 hcH
  have h := finiteComponents_of_actualPosetColimit eC.functor cO hcO A
  apply CatInfinityCoconeComponents.of_reindex (SSet.opFunctor.map e.inv)
  rw [← catInfinityOppositeCocone_reindex]
  exact h


end

end HigherToposTheory.EndpointChain

namespace HigherToposTheory

open EndpointChain

/-- HTT Corollary 4.4.5.21. The chosen colimit of a small filtered diagram
of idempotent-complete small quasicategories is idempotent complete.
The comparison and factorization use the actual legs of the given cocone. -/
theorem isIdempotentComplete_of_smallFilteredCatInfinityCocone
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    (c : simplicialRightCone K ⟶ filteredColimitCatInfinity.{u}) (hc : IsColimitDiagram c)
    (hStage : ∀ j : K.op _⦋0⦌, IsIdempotentComplete
      (catInfinityUnderlying ((simplicialLeftConeDiagram.app K.op ≫
        catInfinityOppositeCocone c).app _ j))) :
    IsIdempotentComplete (catInfinityUnderlying (catInfinityCoconeApex (catInfinityOppositeCocone c))) := by
  apply isIdempotentComplete_of_smallFilteredCatInfinityCocone_of_threeSkeletonComponents _ hK c hc hStage
  intro P _ _ d hd
  exact catInfinityCoconeComponents_liftedFilteredPoset P d hd
    (filteredIdempotentThreeSkeleton : SSet.{u})


private noncomputable def forwardCatInfinityIso : catInfinity.{u} ≅ filteredColimitCatInfinity.{u} :=
  (opFunctorCompOpFunctorIso.app catInfinity.{u}).symm ≪≫
    SSet.opFunctor.mapIso catInfinity.oppositeIso.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_forwardCatInfinityCocone {K : SSet.{u+1}}
    (c : simplicialRightCone K ⟶ catInfinity.{u}) :
    catInfinityOppositeCocone (c ≫ forwardCatInfinityIso.hom) =
      oppositeCoconeDiagram c ≫ catInfinity.oppositeIso.hom := by
  rw [catInfinityOppositeCocone, oppositeCoconeDiagram_postcomp, Category.assoc]
  congr 1

private theorem forwardCatInfinityUnderlying (x : catInfinity.{u}.op _⦋0⦌) :
    catInfinityUnderlying (catInfinity.oppositeIso.hom.app (op ⦋0⦌) x) =
      (catInfinity.vertexEquiv (SSet.opObjEquiv x)).1 := by
  have h := catInfinity.oppositeIso_vertex (SSet.opObjEquiv x)
  rw [Equiv.symm_apply_apply] at h
  exact congrArg (fun o : SmallQuasicategory.{u}ᵒᵖ ↦ o.unop.1) h

set_option backward.isDefEq.respectTransparency false in
private theorem forwardCatInfinityCocone_stage {K : SSet.{u+1}}
    (c : simplicialRightCone K ⟶ catInfinity.{u}) (j : K.op _⦋0⦌) :
    catInfinityUnderlying ((simplicialLeftConeDiagram.app K.op ≫
        catInfinityOppositeCocone (c ≫ forwardCatInfinityIso.hom)).app (op ⦋0⦌) j) =
      (catInfinity.vertexEquiv
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) (SSet.opObjEquiv j))).1 := by
  rw [opposite_forwardCatInfinityCocone]
  have hd : simplicialLeftConeDiagram.app K.op ≫
      (oppositeCoconeDiagram (K := K) c ≫ catInfinity.oppositeIso.hom) =
      opFunctor.map (simplicialRightConeDiagram.app K ≫ c) ≫ catInfinity.oppositeIso.hom :=
    oppositeCoconeDiagram_restrict_assoc (K := K) c _
  rw [hd, NatTrans.comp_app_apply, forwardCatInfinityUnderlying]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem forwardCatInfinityCocone_apex {K : SSet.{u+1}}
    (c : simplicialRightCone K ⟶ catInfinity.{u}) :
    catInfinityUnderlying (catInfinityCoconeApex (catInfinityOppositeCocone (c ≫ forwardCatInfinityIso.hom))) =
      (catInfinity.vertexEquiv (yonedaEquiv (simplicialRightConePoint.app K ≫ c))).1 := by
  have h : simplicialLeftConePoint.app K.op ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConePoint.app K) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op =
      _ ≫ opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K (stdSimplex.obj ⦋0⦌)) ≫ _
    rw [oppositeUnderJoinSimplexIso_free, Iso.inv_hom_id_assoc]
  have hp : simplicialLeftConePoint.app K.op ≫ oppositeCoconeDiagram (K := K) c =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConePoint.app K ≫ c) := by
    rw [oppositeCoconeDiagram, ← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  rw [catInfinityCoconeApex, opposite_forwardCatInfinityCocone]
  rw [← Category.assoc, SSet.yonedaEquiv_comp, forwardCatInfinityUnderlying, hp]
  apply congrArg (fun x : catInfinity.{u} _⦋0⦌ ↦ (catInfinity.vertexEquiv x).1)
  let f := simplicialRightConePoint.app K ≫ c
  calc
    opObjEquiv (yonedaEquiv ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map f)) =
        f.app (op ⦋0⦌) (opObjEquiv (yonedaEquiv (stdSimplex.opIso ⦋0⦌).inv)) :=
      congrArg opObjEquiv (SSet.yonedaEquiv_comp _ _)
    _ = f.app (op ⦋0⦌) (yonedaEquiv (𝟙 (Δ[0] : SSet.{u+1}))) :=
      by
        apply congrArg (fun x : (Δ[0] : SSet.{u+1}) _⦋0⦌ ↦ f.app (op ⦋0⦌) x)
        apply (SSet.yonedaEquiv (X := (Δ[0] : SSet.{u+1}))).symm.injective
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
    _ = yonedaEquiv f := by rw [← SSet.yonedaEquiv_comp, Category.id_comp]

/-- HTT Corollary 4.4.5.21 in the Book's forward `Cat∞`. The stages and apex
are those of the supplied coherent colimit cocone. -/
theorem isIdempotentComplete_of_smallFilteredCatInfinityColimit
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    (c : simplicialRightCone K ⟶ catInfinity.{u}) (hc : IsColimitDiagram c)
    (hStage : ∀ j : K _⦋0⦌, IsIdempotentComplete
      (catInfinity.vertexEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) j)).1) :
    IsIdempotentComplete
      (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).1 := by
  let : ambientOppositeCatInfinity.{u}.Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u+1} ambientOppositeQuasicategories.{u}) _ _
      ambientOppositeQuasicategories_kanComplex
  let : filteredColimitCatInfinity.{u}.Quasicategory := quasicategory_op
  have hc' : IsColimitDiagram (c ≫ forwardCatInfinityIso.hom) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso forwardCatInfinityIso.hom) c).2 hc
  have h := isIdempotentComplete_of_smallFilteredCatInfinityCocone hK
    (c ≫ forwardCatInfinityIso.hom) hc' (fun j ↦ by
      rw [forwardCatInfinityCocone_stage]
      exact hStage (SSet.opObjEquiv j))
  rw [forwardCatInfinityCocone_apex] at h
  exact h

end HigherToposTheory
