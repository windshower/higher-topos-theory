module

public import HigherToposTheory.Chapter2.CartesianIntervalNerves
public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
public import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
public import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import all HigherToposTheory.Chapter3.MarkedCartesianFibrations
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedSimplicialSets
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting

/-!
# Constant Kan probes for marked unstraightening

The point-base marked comparison gives the Kan marking lift over a constant base probe. The relative Cartesian criterion then recognizes the required marks by testing coherent isomorphisms with constant image.
-/

public section

/-! ### Lifts for maps with invertible underlying components -/

section

open CategoryTheory MorphismProperty SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem markedComponent_comp {B : SmallSimplicialCategory.{u}}
    {U V W : MarkedSimplicialPresheafDiagram B} (a : U ⟶ V) (b : V ⟶ W) (x : B) :
    component (a ≫ b) x = component a x ≫ component b x := by
  apply MarkedSSet.hom_ext
  exact SimplicialPresheafDiagram.component_comp a.hom b.hom x

set_option backward.isDefEq.respectTransparency false in
/-- For a diagram map with invertible underlying transformation, componentwise
Cartesian trivial cofibrations supply the diagram lift. The underlying fillers
are forced by the top arrow, so the component lifts preserve its coherence. -/
private theorem projectiveTrivialCofibrations_of_iso_forget
    {B : SmallSimplicialCategory.{u}} {U V : MarkedSimplicialPresheafDiagram B}
    (f : U ⟶ V) [IsIso ((forget (B := B)).map f)]
    (hf : ∀ x : B, (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations) (component f x)) :
    projectiveTrivialCofibrations B f := by
  intro F G p hp
  constructor
  intro a b sq
  let f₀ := (forget (B := B)).map f
  let m : V.diagram ⟶ F.diagram := inv f₀ ≫ a.hom
  have hm : f.hom ≫ m = a.hom := by
    change f₀ ≫ inv f₀ ≫ a.hom = a.hom
    rw [IsIso.hom_inv_id_assoc]
  have hn : m ≫ p.hom = b.hom := by
    have w := congrArg MarkedSimplicialPresheafDiagram.Hom.hom sq.w
    change a.hom ≫ p.hom = f₀ ≫ b.hom at w
    change (inv f₀ ≫ a.hom) ≫ p.hom = b.hom
    rw [Category.assoc, w, IsIso.inv_hom_id_assoc]
  let l : V ⟶ F :=
    ⟨m, fun x e he ↦ by
      have : IsIso (SimplicialPresheafDiagram.component f₀ x) := by
        let I : SimplicialPresheafDiagram B ⥤ SSet.{u} :=
          { obj := fun a ↦ a.presheaf.value x
            map := fun f ↦ SimplicialPresheafDiagram.component f x
            map_id := fun a ↦ SimplicialPresheafDiagram.component_id a x
            map_comp := fun f g ↦ SimplicialPresheafDiagram.component_comp f g x }
        have : IsIso f₀ := inferInstanceAs (IsIso ((forget (B := B)).map f))
        exact I.map_isIso f₀
      have w := congrArg (fun g : U ⟶ G ↦ component g x) sq.w
      rw [markedComponent_comp, markedComponent_comp] at w
      let s : CommSq (component a x) (component f x) (component p x) (component b x) := ⟨w⟩
      have := hp x _ (hf x)
      have h₁ := congrArg MarkedSSet.Hom.hom s.fac_left
      have h₂ : SimplicialPresheafDiagram.component f₀ x ≫ SimplicialPresheafDiagram.component m x =
          SimplicialPresheafDiagram.component a.hom x :=
        (SimplicialPresheafDiagram.component_comp f₀ m x).symm.trans
          (congrArg (fun a ↦ SimplicialPresheafDiagram.component a x) hm)
      have h : s.lift.hom = SimplicialPresheafDiagram.component m x := by
        apply (cancel_epi (SimplicialPresheafDiagram.component f₀ x)).1
        exact h₁.trans h₂.symm
      rw [← h]
      exact s.lift.map_mem he⟩
  exact CommSq.HasLift.mk' ⟨l, MarkedSimplicialPresheafDiagram.Hom.ext hm,
    MarkedSimplicialPresheafDiagram.Hom.ext hn⟩

end HigherToposTheory

end

/-! ### Kan marking over the point -/

section

open CategoryTheory MorphismProperty SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

universe u

noncomputable section

def pointProbe : MarkedSSet.{u} ⥤ MarkedSSetOver (Δ[0] : SSet.{u}) where
  obj M := MarkedSSetOver.mk M (stdSimplex.isTerminalObj₀.from M.obj)
  map {M N} f := Over.homMk f (MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem pointProbe_straightening_component {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    HEq (component ((coherentMarkedStraighteningFunctor straighteningPointIdentity).map (pointProbe.map f))
      straighteningPointObject) (markedPointStraighteningFunctor.map f) := by
  with_unfolding_all rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pointProbe_straightening_kan_lifts (K : SSet.{u}) [K.KanComplex] :
    projectiveTrivialCofibrations _ ((coherentMarkedStraighteningFunctor straighteningPointIdentity).map
      (pointProbe.map (flatToSharp.app K))) := by
  let j := flatToSharp.app K
  let f := (coherentMarkedStraighteningFunctor straighteningPointIdentity).map (pointProbe.map j)
  let T := markedPointStraighteningFunctor.{u}
  let t := markedPointStraighteningComparisonNat.{u}
  have H (M : MarkedSSet.{u}) : absoluteCartesianEquivalences (t.app M) :=
    markedPointStraighteningComparison_cartesianEquivalence M
  have hj : absoluteCartesianEquivalences j :=
    absoluteCartesianEquivalences_of_markedAnodyne _ (markedAnodyne_flatToSharp _)
  have hF : absoluteCartesianEquivalences (T.map j) :=
    absoluteCartesianEquivalences.of_postcomp _ _ (H _) ((t.naturality j).symm ▸
      absoluteCartesianEquivalences.comp_mem _ _ (H _) hj)
  have hId : f.hom = 𝟙 _ := by
    change (coherentStraighteningFunctor straighteningPointIdentity.{u}).map
      (Over.homMk (𝟙 K) _ : Over.mk (straighteningToPoint K) ⟶ Over.mk (straighteningToPoint K)) = _
    have h : (Over.homMk (𝟙 K) (stdSimplex.isTerminalObj₀.hom_ext _ _) :
        Over.mk (straighteningToPoint K) ⟶ Over.mk (straighteningToPoint K)) = 𝟙 _ :=
      Over.OverMorphism.ext rfl
    rw [h, CategoryTheory.Functor.map_id]
    rfl
  have : IsIso ((forget (B := coherentRealization.obj (Δ[0] : SSet.{u}))).map f) := by
    change IsIso f.hom
    rw [hId]
    infer_instance
  apply projectiveTrivialCofibrations_of_iso_forget f
  intro x
  rw [pointObject_unique x]
  have eq : component f straighteningPointObject = T.map j :=
    eq_of_heq (pointProbe_straightening_component j)
  refine ⟨eq.symm ▸ hF, ?_⟩
  change Mono (SimplicialPresheafDiagram.component f.hom straighteningPointObject)
  rw [hId, SimplicialPresheafDiagram.component_id]
  infer_instance

end
end HigherToposTheory

end

/-! ### Kan marking over a constant base map -/

section

open CategoryTheory MorphismProperty SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

universe u

set_option backward.isDefEq.respectTransparency false in
theorem constantKan_straightening_lifts
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    (s : (Δ[0] : SSet.{u}) ⟶ S) (K : SSet.{u}) [K.KanComplex] :
    projectiveTrivialCofibrations B
      ((coherentMarkedStraighteningFunctor φ).map (sliceCell (flatToSharp.app K) (straighteningToPoint K ≫ s))) := by
  let i := coherentRealization.map s ≫ φ
  let f := pointProbe.map (flatToSharp.app K)
  let T := projectiveTrivialCofibrations B
  have hh := projectiveTrivialCofibrations_extend i _ (pointProbe_straightening_kan_lifts K)
  have en : coherentMarkedStraighteningFunctor i ≅
      coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[0] : SSet.{u}))) ⋙ extend i :=
    (eqToIso (congrArg coherentMarkedStraighteningFunctor (Category.id_comp i).symm)) ≪≫
      coherentMarkedStraighteningTargetChange (𝟙 _) i
  have es := coherentMarkedStraighteningSourceChange s φ
  have h : T ((coherentMarkedStraighteningFunctor i).map f) :=
    (T.arrow_iso_iff (Arrow.isoMk' ((coherentMarkedStraighteningFunctor i).map f)
      ((coherentMarkedStraighteningFunctor (𝟙 _) ⋙ extend i).map f)
      (en.app _) (en.app _) (en.hom.naturality f).symm)).2 hh
  have h' : T ((Over.map (sharp.map s) ⋙ coherentMarkedStraighteningFunctor φ).map f) :=
    (T.arrow_iso_iff (Arrow.isoMk' ((Over.map (sharp.map s) ⋙ coherentMarkedStraighteningFunctor φ).map f)
      ((coherentMarkedStraighteningFunctor i).map f)
      (es.app _) (es.app _) (es.hom.naturality f).symm)).2 h
  have hsEq : (Over.map (sharp.map s)).obj (pointProbe.obj (flat.obj K)) =
      MarkedSSetOver.mk (flat.obj K) ((flatToSharp.app K).hom ≫ (straighteningToPoint K ≫ s)) := by
    have hsrc : straighteningToPoint K ≫ s =
        (flatToSharp.app K).hom ≫ (straighteningToPoint K ≫ s) := by
      rw [show (flatToSharp.app K).hom = 𝟙 _ from rfl, Category.id_comp]
    with_unfolding_all
      change MarkedSSetOver.mk (flat.obj K) (straighteningToPoint K ≫ s) = _
    exact congrArg (MarkedSSetOver.mk (flat.obj K)) hsrc
  have htEq : (Over.map (sharp.map s)).obj (pointProbe.obj (sharp.obj K)) =
      MarkedSSetOver.mk (sharp.obj K) (straighteningToPoint K ≫ s) := by with_unfolding_all rfl
  let sourceIso := eqToIso hsEq
  let targetIso := eqToIso htEq
  let u := sliceCell (flatToSharp.app K) (straighteningToPoint K ≫ s)
  have he : Arrow.mk ((Over.map (sharp.map s)).map f) ≅ Arrow.mk u := by
    refine Arrow.isoMk' _ _ sourceIso targetIso ?_
    apply Over.OverMorphism.ext
    have hs : sourceIso.hom.left = 𝟙 _ := by
      change (eqToHom hsEq).left = _
      rw [Over.eqToHom_left]
      rfl
    have ht : targetIso.hom.left = 𝟙 _ := by
      change (eqToHom htEq).left = _
      rw [Over.eqToHom_left]
      rfl
    rw [Over.comp_left, Over.comp_left, hs, ht]
    change (flatToSharp.app K) ≫ 𝟙 _ = 𝟙 _ ≫ (flatToSharp.app K)
    rw [Category.comp_id, Category.id_comp]
  exact (T.arrow_iso_iff ((coherentMarkedStraighteningFunctor φ).mapArrow.mapIso he)).1 h'

end HigherToposTheory

end

/-! ### Coherent isomorphisms in the interval -/

section

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial map from the walking coherent isomorphism to the standard interval
factors through one of the interval vertices. -/
private theorem coherentIso_to_interval_is_constant (q : coherentIso.{u} ⟶ (Δ[1] : SSet.{u})) :
    ∃ v : (Δ[1] : SSet.{u}) _⦋0⦌, q = SSet.const v := by
  let v := q.app (op ⦋0⦌) coherentIso.x₀
  have edgeLe {x y : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge x y) : x 0 ≤ y 0 := by
    have hx := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) e.src_eq
    have hy := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) e.tgt_eq
    change e.edge 0 = x 0 at hx
    change e.edge 1 = y 0 at hy
    rw [← hx, ← hy]
    exact stdSimplex.monotone_apply _ (by decide)
  have hv (x : WalkingIso.{u}) : (q.app (op ⦋0⦌) (ComposableArrows.mk₀ x)) 0 = v 0 := by
    induction x using WalkingIso.rec
    · rfl
    · exact le_antisymm (edgeLe (coherentIso.inv.map q)) (edgeLe (coherentIso.hom.map q))
  refine ⟨v, ?_⟩
  apply NatTrans.ext
  funext d
  obtain ⟨⟨n⟩⟩ := d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro t
  have h := q.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋n⦌ t).op x
  have he := congrArg (fun y : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ y 0) h
  have hx : coherentIso.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ t).op x =
      ComposableArrows.mk₀ (x.obj t) := ComposableArrows.ext₀ rfl
  rw [hx] at he
  change (q.app (op ⦋0⦌) (ComposableArrows.mk₀ (x.obj t))) 0 = (q.app (op ⦋n⦌) x) t at he
  change (q.app (op ⦋n⦌) x) t = v 0
  exact he.symm.trans (hv (x.obj t))

end HigherToposTheory

end

/-! ### Recognizing the Cartesian marking -/

section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.MarkedSSet

universe u

set_option backward.isDefEq.respectTransparency false in
/-- In the relative Cartesian criterion, the Kan marking family can be supplied by
walking isomorphisms with constant image, if the horn and triangle families lift. -/
theorem markedAnodyne_rlp_of_horns_triangle_constantIso
    {X Y : MarkedSSet.{u}} (p : X ⟶ Y)
    (hi : ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      HasLiftingProperty (flat.map Λ[n, i].ι) p)
    (hl : ∀ n, HasLiftingProperty (lastHornInclusion n) p)
    (hcomp : HasLiftingProperty (markSubcomplexToSharp Λ[2, 1]) p)
    (hiso : ∀ (g : coherentIso.{u} ⟶ X.obj), (∃ v : Y.obj _⦋0⦌, g ≫ p.hom = SSet.const v) →
      SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ g ∈ X.marked) :
    markedAnodyne.rlp p := by
  have hf : InnerFibration p.hom := (innerFibration_iff_hasLiftingProperty_innerHorn _).2 hi
  have hC := (hasLiftingProperty_lastHornInclusion_zero_iff p).1 (hl 0)
  have hcart := (forall_hasLiftingProperty_lastHornInclusion_succ_iff p).1 fun n ↦ hl (n + 1)
  have htriangle := (hasLiftingProperty_markSubcomplexToSharp_horn_two_iff p 1).1 hcomp
  apply (rlp_markedAnodyne_iff p).2
  refine ⟨hf, fun e ↦ ⟨fun he ↦ ⟨p.map_mem he, hcart e he⟩, ?_⟩, hC⟩
  rintro ⟨hpe, he⟩
  obtain ⟨e', he'm, he'₀, he'₁⟩ :=
    hC (stdSimplex.δ 0 ≫ e) (e ≫ p.hom) hpe (Category.assoc _ _ _).symm
  have he' := hcart e' he'm
  obtain ⟨τ, hτ₀, hτ₁, hτp⟩ := exists_triangle_of_isCartesianEdge p.hom he' he'₀ he'₁
  have hu : stdSimplex.δ 2 ≫ τ ∈ X.marked := by
    let P := pullback p.hom (e ≫ p.hom)
    let q₁ := pullback.snd p.hom (e ≫ p.hom)
    have : P.Quasicategory := quasicategory_of_innerFibration q₁
    have pb := IsPullback.of_hasPullback p.hom (e ≫ p.hom)
    let t₁ : (Δ[2] : SSet.{u}) ⟶ P := pullback.lift τ (stdSimplex.σ 0) hτp
    have hcart₁ (i : Fin 3) (hi : IsCartesianEdge p.hom (stdSimplex.δ i ≫ τ)) :
        IsCartesianEdge q₁ (stdSimplex.δ i ≫ t₁) :=
      isCartesianEdge_of_isPullback pb _ (by rw [Category.assoc, pullback.lift_fst]; exact hi)
    have hf₁ : IsCartesianEdge q₁ (stdSimplex.δ 2 ≫ t₁) :=
      (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last q₁ t₁
        (hcart₁ 0 (by rw [hτ₀]; exact he'))).2 (hcart₁ 1 (by rw [hτ₁]; exact he))
    let f₁ := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t₁))
    have hinv₁ : Nonempty f₁.InvStruct := by
      refine invStruct_of_cartesian_of_map q₁ f₁ ?_ ?_
      · rw [← isCartesianEdge_iff_shared]
        have h : SSet.yonedaEquiv.symm f₁.edge = stdSimplex.δ 2 ≫ t₁ :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
        rwa [h]
      · refine ⟨(Edge.InvStruct.invStructId
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).ofEq ?_⟩
        rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
          Category.assoc, pullback.lift_snd, stdSimplex_δ_two_comp_σ_zero,
          stdSimplex.yonedaEquiv_σ_comp]
    obtain ⟨k, hk⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension (stdSimplex.δ 2 ≫ t₁)).1 hinv₁
    obtain ⟨v, hv⟩ := coherentIso_to_interval_is_constant (k ≫ q₁)
    have hc : ∃ y : Y.obj _⦋0⦌, (k ≫ pullback.fst p.hom (e ≫ p.hom)) ≫ p.hom = SSet.const y := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, show pullback.snd p.hom (e ≫ p.hom) = q₁ from rfl,
        hv, SSet.const_comp]
      exact ⟨_, rfl⟩
    have hh := hiso (k ≫ pullback.fst p.hom (e ≫ p.hom)) hc
    rwa [← Category.assoc, hk, Category.assoc, pullback.lift_fst] at hh
  rw [← hτ₁]
  refine htriangle τ (fun j hj ↦ ?_) (by rw [hτ₁]; exact hpe)
  fin_cases j
  · rw [show stdSimplex.δ ((fun i ↦ i) ⟨0, by decide⟩ : Fin 3) ≫ τ = e' from hτ₀]
    exact he'm
  · exact absurd rfl hj
  · exact hu

end HigherToposTheory.MarkedSSet

end
