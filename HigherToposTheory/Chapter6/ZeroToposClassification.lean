module

public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter6.SubterminalPresheaves
public import Mathlib.Order.Nucleus
public import Mathlib.Order.UpperLower.Hom
public import Mathlib.CategoryTheory.Category.GaloisConnection

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.LocalizationColimits
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.DiscreteDiagrams
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
import all HigherToposTheory.Chapter5.CompactOpenSpaces
import all HigherToposTheory.Chapter4.StrongRetractionColimit
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.FilteredVertexCones
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter2.NCategoryTruncation
import all HigherToposTheory.Chapter6.ZeroTopoiLocales
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Zero-topoi and locales

[HTT Corollary 6.4.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=662),
April 2017, printed p. 644. We use the sieve presentation of proposition-valued
presheaves from the proof of Theorem 6.4.2.1. The localization of its poset nerve
is expressed by a Galois insertion whose reflector preserves finite meets.
At a regular cardinal `κ` above the size of the order, a `κ`-filtered diagram has
a greatest image value. This gives a common continuity rank for the
reflector and inclusion, including on the literal subterminal presheaves.
-/

@[expose] public section

open CategoryTheory Order SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- The preorder of objects of the site, ordered by existence of an arrow. -/
def SieveSupport (C : SSet.{u}) := C.HomotopyCategory

instance (C : SSet.{u}) : Preorder (SieveSupport C) where
  le x y := Nonempty ((show C.HomotopyCategory from x) ⟶ (show C.HomotopyCategory from y))
  le_refl x := ⟨𝟙 (show C.HomotopyCategory from x)⟩
  le_trans _ _ _ h k := ⟨h.some ≫ k.some⟩

/-- Literal sieves and lower sets of the site preorder carry the same inclusion order. -/
def InfinitySieve.lowerSetOrderIso (C : SSet.{u}) :
    InfinitySieve C ≃o LowerSet (SieveSupport C) where
  toFun S := ⟨{x | S.obj x}, fun _ _ h hy ↦ S.closed h.some hy⟩
  invFun S := ⟨fun x ↦ x ∈ S, fun {_ _} f hx ↦ S.lower' ⟨f⟩ hx⟩
  left_inv _ := InfinitySieve.ext fun _ ↦ Iff.rfl
  right_inv _ := SetLike.coe_injective rfl
  map_rel_iff' := Iff.rfl

section FilteredPosetNerves

open Opposite

/-- At a rank `κ` larger than the target order, a `κ`-filtered diagram has a greatest
value attained at a vertex. The discrete family is indexed by the image,
with one chosen representative per value. -/
theorem exists_greatest_posetNerveEval {K : SSet.{u}} {P : Type u} [PartialOrder P]
    {κ : Cardinal.{v}} (hK : HigherToposTheory.IsKappaFiltered K κ)
    (p : K ⟶ nerve P) (hP : HasCardinalLT P κ) :
    ∃ x : K _⦋0⦌, IsGreatest (Set.range (posetNerveEval p)) (posetNerveEval p x) := by
  classical
  let value := posetNerveEval p
  let rep (a : Set.range value) : K _⦋0⦌ := a.property.choose
  have hrep (a : Set.range value) : value (rep a) = a := a.property.choose_spec
  have hImage : HasCardinalLT (Set.range value) κ :=
    hP.of_injective Subtype.val Subtype.val_injective
  obtain ⟨x, hx⟩ := ((isKappaFiltered_iff_shared K κ).1 hK).exists_commonTarget hImage rep
  refine ⟨x, Set.mem_range_self x, ?_⟩
  intro a ha
  obtain ⟨e⟩ := hx ⟨a, ha⟩
  have heq : value (rep ⟨a, ha⟩) = a := hrep ⟨a, ha⟩
  rw [← heq]
  exact leOfHom (CategoryTheory.nerve.homEquiv (e.map p))

/-- A filtered colimit in a nerve of size less than the filtering rank has
literal apex equal to a greatest value of its diagram. -/
theorem isGreatest_rightConeApex_of_isKappaFiltered {K : SSet.{u}}
    {P : Type u} [PartialOrder P] {κ : Cardinal.{v}}
    (hK : HigherToposTheory.IsKappaFiltered K κ) (hP : HasCardinalLT P κ)
    (c : simplicialRightCone K ⟶ nerve P) (hc : IsColimitDiagram c) :
    IsGreatest (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
      (rightConeApex c) := by
  obtain ⟨x, hx⟩ :=
    exists_greatest_posetNerveEval hK (simplicialRightConeDiagram.app K ≫ c) hP
  have hApex := ((isColimitDiagram_nerve_iff c).1 hc).unique hx.isLUB
  rw [hApex]
  exact hx

/-- A poset nerve admits filtered colimits at every regular rank above its
cardinality. The cocone is obtained by adjoining the greatest diagram value. -/
theorem hasKappaFilteredColimits_nerve {P : Type u} [PartialOrder P] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hP : HasCardinalLT P κ) :
    HasKappaFilteredColimits (nerve P) κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit {K} hK p := by
    obtain ⟨x, hx⟩ := exists_greatest_posetNerveEval hK p hP
    let pt : (Δ[0] : SSet.{u}) ⟶ nerve P := SSet.const (p.app (op ⦋0⦌) x)
    have hp : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z :=
      fun y _ ↦ hx.2 (Set.mem_range_self y)
    let e := nervePosetJoinHomEquiv K (Δ[0] : SSet.{u}) P
    let c := e.symm ⟨(p, pt), hp⟩
    have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
      nervePosetJoinHomEquiv_symm_inl _
    have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
      nervePosetJoinHomEquiv_symm_inr _
    refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
      (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBase, hPoint]
    exact hx.isLUB

/-- Every monotone map from a poset of size less than `κ` preserves actual
`κ`-filtered colimit cones. -/
theorem isKappaContinuous_nerveMap {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hP : HasCardinalLT P κ)
    (f : P →o Q) : IsKappaContinuous (nerveMap f.monotone.functor) κ where
  domain := hasKappaFilteredColimits_nerve hκ hP
  codomain := inferInstance
  preserves_colimit {K} hK c hc := by
    obtain ⟨⟨x, hx⟩, hUpper⟩ := isGreatest_rightConeApex_of_isKappaFiltered hK hP c hc
    apply (isColimitDiagram_nerve_iff _).2
    change IsLUB (Set.range (f ∘ posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
      (f (rightConeApex c))
    apply IsGreatest.isLUB
    refine ⟨⟨x, congrArg f hx⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact f.monotone (hUpper (Set.mem_range_self y))

end FilteredPosetNerves

section PosetNerveAdjunction

open Opposite

private noncomputable def opPosetMappingDegree {A : Type u} [PartialOrder A]
    (x y : (nerve A) _⦋0⦌) (n : ℕ) :
    (LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm y : (nerve A).op _⦋0⦌) (opObjEquiv.symm x) _⦋n⦌) ≃
      (nerveEquiv x ⟶ nerveEquiv y) := by
  let x' := (opObjEquiv.symm y : (nerve A).op _⦋0⦌)
  let y' := (opObjEquiv.symm x : (nerve A).op _⦋0⦌)
  let e := nerveOrderDualIso A
  let m := rightMappingSpaceMap e.hom x' y'
  let : IsIso m := isIso_rightMappingSpaceMap_of_iso e x' y'
  let j := (rightMappingSpaceIso x' y').symm ≪≫ asIso m
  let equiv := (j.app (op ⦋n⦌)).toEquiv.trans
    (nerveRightMappingSpaceEquiv (e.hom.app (op ⦋0⦌) x') (e.hom.app (op ⦋0⦌) y') n)
  exact equiv.trans ⟨fun f ↦ homOfLE (leOfHom f), fun f ↦ homOfLE (leOfHom f),
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

private theorem nerveMap_isQuasicategoryLeftAdjoint_of_galois
    {A B : Type u} [PartialOrder A] [PartialOrder B] {l : A →o B} {r : B →o A}
    (h : GaloisConnection l r) :
    IsQuasicategoryLeftAdjoint (nerveMap l.monotone.functor) (nerveMap r.monotone.functor) := by
  apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
  let η : AdjunctionUnitTransformation (nerveMap l.monotone.functor)
      (nerveMap r.monotone.functor) := nerveNatTransHomotopy h.adjunction.unit
  refine ⟨η, fun x y ↦ ?_⟩
  have hIso : IsIso (η.mappingSpaceComparison x y) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    rintro ⟨⟨n⟩⟩
    apply (isIso_iff_bijective _).2
    let E := opPosetMappingDegree ((nerveMap l.monotone.functor).app (op ⦋0⦌) x) y n
    let F := opPosetMappingDegree x ((nerveMap r.monotone.functor).app (op ⦋0⦌) y) n
    have hAdj := h.adjunction.homEquiv (nerveEquiv x) (nerveEquiv y)
    have hSub := E.injective.subsingleton
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ?_⟩
    refine ⟨E.symm (hAdj.symm (F b)), ?_⟩
    exact F.injective (Subsingleton.elim _ _)
  exact Functor.map_isIso _ _

private theorem nerveMap_isFullyFaithful_of_orderReflection
    {A B : Type u} [PartialOrder A] [PartialOrder B] (r : B →o A)
    (h : ∀ b b', r b ≤ r b' → b ≤ b') :
    SimplicialMap.IsFullyFaithful (nerveMap r.monotone.functor) := by
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
  intro x y
  let m := rightMappingSpaceMap (nerveMap r.monotone.functor) x y
  have : IsIso m := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    rintro ⟨⟨n⟩⟩
    apply (isIso_iff_bijective _).2
    let E := nerveRightMappingSpaceEquiv x y n
    let F := nerveRightMappingSpaceEquiv ((nerveMap r.monotone.functor).app (op ⦋0⦌) x)
      ((nerveMap r.monotone.functor).app (op ⦋0⦌) y) n
    let : Subsingleton _ := E.injective.subsingleton
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ?_⟩
    have hb : r (nerveEquiv x) ≤ r (nerveEquiv y) := leOfHom (F b)
    exact ⟨E.symm (homOfLE (h _ _ hb)), F.injective (Subsingleton.elim _ _)⟩
  exact hasSimplicialHomotopyInverse_of_isIso m

end PosetNerveAdjunction

section PresheafComparison

open Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

private theorem exists_hom_intervalPresheaf_of_le {K : SSet.{u}}
    {f g : K ⟶ (Δ[1] : SSet.{u})}
    (h : ∀ x : K _⦋0⦌, stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) x) = 0 →
      stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) x) = 0) :
    Nonempty (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _ ) f) ⟶
      HomotopyCategory.mk ((functionSpaceVertexEquiv _ _ ) g)) := by
  let I : SSet.{u} := Δ[1]
  let A := InfinitySieve.ofCharMap (fst K I ≫ g)
  let B := InfinitySieve.ofCharMap (fst K I ≫ f)
  let E := InfinitySieve.ofCharMap (snd K I)
  let S : InfinitySieve (K ⊗ I) :=
    ⟨fun x ↦ A.obj x ∨ B.obj x ∧ E.obj x,
      fun {_ _} a hx ↦ hx.elim (fun ha ↦ Or.inl (A.closed a ha))
        (fun hb ↦ Or.inr ⟨B.closed a hb.1, E.closed a hb.2⟩)⟩
  let F := InfinitySieve.charMapEquiv _ S
  have hzero (x : (K ⊗ I) _⦋0⦌) :
      stdSimplex.obj₀Equiv (F.app (op ⦋0⦌) x) = 0 ↔ S.obj (HomotopyCategory.mk x) := by
    have hs := congrArg (fun T : InfinitySieve (K ⊗ I) ↦ T.obj (HomotopyCategory.mk x))
      ((InfinitySieve.charMapEquiv _).symm_apply_apply S)
    exact Iff.of_eq hs
  have h₀ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0 : I _⦋0⦌)) ≫ F = f := by
    apply presheaves.maps_to_interval_eq_of_vertex_zero
    intro x
    change stdSimplex.obj₀Equiv (F.app _ _) = 0 ↔ _
    rw [hzero]
    change (stdSimplex.obj₀Equiv (g.app _ x) = 0 ∨
      stdSimplex.obj₀Equiv (f.app _ x) = 0 ∧
        stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 0) = 0) ↔ _
    rw [Equiv.apply_symm_apply]
    exact ⟨fun hx ↦ hx.elim (h x) And.left, fun hx ↦ Or.inr ⟨hx, rfl⟩⟩
  have h₁ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1 : I _⦋0⦌)) ≫ F = g := by
    apply presheaves.maps_to_interval_eq_of_vertex_zero
    intro x
    change stdSimplex.obj₀Equiv (F.app _ _) = 0 ↔ _
    rw [hzero]
    change (stdSimplex.obj₀Equiv (g.app _ x) = 0 ∨
      stdSimplex.obj₀Equiv (f.app _ x) = 0 ∧
        stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 1) = 0) ↔ _
    rw [Equiv.apply_symm_apply]
    simp only [show (1 : Fin 2) ≠ 0 by decide, and_false, or_false]
  let e := edgeOfMap (curry F)
  have hs : (curry F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (functionSpaceVertexEquiv _ _) f := by
    rw [← Equiv.symm_apply_eq, curry_vertex, h₀]
  have ht : (curry F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (functionSpaceVertexEquiv _ _) g := by
    rw [← Equiv.symm_apply_eq, curry_vertex, h₁]
  have he := HomotopyCategory.homMk e
  change HomotopyCategory.mk ((curry F).app _ (stdSimplex.obj₀Equiv.symm 0)) ⟶
    HomotopyCategory.mk ((curry F).app _ (stdSimplex.obj₀Equiv.symm 1)) at he
  rw [hs, ht] at he
  exact ⟨he⟩

/-- For the mounted subterminal presheaves, the existence of an original
presheaf arrow is exactly inclusion of the support sieves. -/
theorem presheaves.supportSieve_le_iff {C : SSet.{u}}
    {U V : (presheaves C) _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    (hV : IsTruncatedObject (-1) V) :
    supportSieve U ≤ supportSieve V ↔
      Nonempty (HomotopyCategory.mk U ⟶ HomotopyCategory.mk V) := by
  constructor
  · intro h
    let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
    let f := liftSubterminalPresheaf hU
    let g := liftSubterminalPresheaf hV
    have he := exists_hom_intervalPresheaf_of_le (f := f ≫ subterminalClassifier)
      (g := g ≫ subterminalClassifier) (fun v hv ↦ by
        let x : C _⦋0⦌ := opObjEquiv v.down
        have hx : v = liftedVertex x := ULift.ext (Equiv.symm_apply_apply _ _).symm
        rw [hx, liftSubterminalPresheaf_zero] at hv ⊢
        exact fun hu ↦ hv (h _ hu))
    let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
    let F := SSet.mapHomotopyCategory ((ihom K).map subterminalClassifier)
    have hMap : ∀ T : SSet.{u + 1},
        SimplicialMap.IsCategoricalEquivalence ((ihom T).map subterminalClassifier) :=
      ((categoricalEquivalence_functorSpaces_tfae subterminalClassifier).out 1 2).1
        classifier_categoricalEquivalence
    have hF := hMap K
    let : F.IsEquivalence := hF.isEquivalence_mapHomotopyCategory
    have he' : Nonempty (F.obj (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _) f)) ⟶
        F.obj (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _) g))) := by
      change Nonempty (HomotopyCategory.mk (((ihom K).map subterminalClassifier).app _
          ((functionSpaceVertexEquiv _ _) f)) ⟶ HomotopyCategory.mk
            (((ihom K).map subterminalClassifier).app _ ((functionSpaceVertexEquiv _ _) g)))
      rwa [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post]
    let e := (SSet.mapHomotopyCategory ((ihom K).map subterminalInclusion)).map
      (F.preimage he'.some)
    change HomotopyCategory.mk (((ihom K).map subterminalInclusion).app _
        ((functionSpaceVertexEquiv _ _) f)) ⟶ HomotopyCategory.mk
          (((ihom K).map subterminalInclusion).app _ ((functionSpaceVertexEquiv _ _) g)) at e
    rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post,
      show f ≫ subterminalInclusion = vertexEquiv C U from liftSubterminalPresheaf_inclusion hU,
      show g ≫ subterminalInclusion = vertexEquiv C V from liftSubterminalPresheaf_inclusion hV] at e
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at e
    change HomotopyCategory.mk ((vertexEquiv C).symm ((vertexEquiv C) U)) ⟶
      HomotopyCategory.mk ((vertexEquiv C).symm ((vertexEquiv C) V)) at e
    simpa only [Equiv.symm_apply_apply] using Nonempty.intro e
  · rintro ⟨e⟩ c
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
    change Nonempty ((kanValue U x).obj _⦋0⦌) → Nonempty ((kanValue V x).obj _⦋0⦌)
    let E := evalAtVertex (liftedVertex x) spaces.{u}
    have he := (SSet.mapHomotopyCategory E).map e
    change HomotopyCategory.mk (E.app _ U) ⟶ HomotopyCategory.mk (E.app _ V) at he
    dsimp only [E] at he
    rw [eval_presheaf, eval_presheaf] at he
    have hm := spaceNonempty_of_hom he
    change Nonempty ((spaces.vertexEquiv (spaces.ofKan (kanValue U x))).obj _⦋0⦌) →
      Nonempty ((spaces.vertexEquiv (spaces.ofKan (kanValue V x))).obj _⦋0⦌) at hm
    simpa only [spaces.vertexEquiv_ofKan] using hm

/-- The full subcategory of (−1)-truncated presheaves. -/
abbrev SubterminalPresheaves (C : SSet.{u}) := truncatedObjects (-1) (presheaves C)

/-- The map of the literal subterminal presheaf category to the sieve nerve,
taking each presheaf to its support. The lift only aligns ambient universes. -/
noncomputable def presheaves.subterminalSupportMap (C : SSet.{u}) :
    (SubterminalPresheaves C).toSSet ⟶ nerve (ULift.{u + 1} (InfinitySieve C)) :=
  (nervePosetHomEquiv _ _).symm ⟨fun x ↦ ULift.up (supportSieve x.val), fun e ↦ by
    let T := (SubterminalPresheaves C).toSSet
    let x := T.δ 1 e
    let y := T.δ 0 e
    let a : Edge x y := Edge.mk' e
    let i := (SubterminalPresheaves C).ι
    exact (supportSieve_le_iff
      ((mem_fullSubcategory_obj_zero _ _).1 x.property)
      ((mem_fullSubcategory_obj_zero _ _).1 y.property)).2
        ⟨HomotopyCategory.homMk (a.map i)⟩⟩

theorem presheaves.subterminalSupportMap_vertex (C : SSet.{u})
    (x : (SubterminalPresheaves C).toSSet _⦋0⦌) :
    posetNerveEval (subterminalSupportMap C) x = ULift.up (supportSieve x.val) := by
  change (nervePosetHomEquiv _ (ULift.{u + 1} (InfinitySieve C)) (subterminalSupportMap C)).val x = _
  unfold subterminalSupportMap
  rw [Equiv.apply_symm_apply]

private theorem nonempty_rightMappingSpace_iff_hom {D : SSet.{u}} [D.Quasicategory]
    (x y : D _⦋0⦌) :
    Nonempty ((rightMappingSpace x y) _⦋0⦌) ↔
      Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  let e := (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    ((rightMappingSpaceIso x y).hom.app (op ⦋0⦌)))).trans
      (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y)
  constructor
  · rintro ⟨a⟩
    exact ⟨HomotopyCategory.homMk (e a)⟩
  · rintro ⟨a⟩
    obtain ⟨edge, _⟩ := exists_edge_of_homotopyCategory_hom a
    exact ⟨e.symm edge⟩

private theorem homotopyInverse_of_subterminal {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) (hA : IsHomotopyTruncated (-1) A) (hB : IsHomotopyTruncated (-1) B)
    (h : Nonempty (B _⦋0⦌) → Nonempty (A _⦋0⦌)) : HasSimplicialHomotopyInverse f := by
  by_cases hb : Nonempty (B _⦋0⦌)
  · let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have hcontract (T : SSet.{u}) [T.KanComplex]
        (ht : IsHomotopyTruncated (-1) T) (hne : Nonempty (T _⦋0⦌)) :
        HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from T) := by
      rcases isHomotopyTruncated_neg_one_iff.1 ht with hi | hc
      · exact ((nonempty_isInitial_iff_isEmpty.1 hi).false hne.some).elim
      · exact hc
    apply hasSimplicialHomotopyInverse_of_comp_right (f := f) (hcontract B hB hb)
    rw [stdSimplex.isTerminalObj₀.hom_ext
      (f ≫ stdSimplex.isTerminalObj₀.from B) (stdSimplex.isTerminalObj₀.from A)]
    exact hcontract A hA (h hb)
  · obtain ⟨ia⟩ := nonempty_isInitial_iff_isEmpty.2
        (show IsEmpty (A _⦋0⦌) from ⟨fun a ↦ hb ⟨f.app (op ⦋0⦌) a⟩⟩)
    obtain ⟨ib⟩ := nonempty_isInitial_iff_isEmpty.2 (not_nonempty_iff.mp hb)
    rw [show f = (ia.uniqueUpToIso ib).hom from ia.hom_ext _ _]
    exact hasSimplicialHomotopyInverse_of_isIso _

/-- The support comparison is a categorical equivalence with the nerve of
the actual sieve order, including the mapping spaces. -/
theorem presheaves.subterminalSupportMap_categoricalEquivalence (C : SSet.{u}) :
    categoricalEquivalences (subterminalSupportMap C) := by
  let T := (SubterminalPresheaves C).toSSet
  let P := ULift.{u + 1} (InfinitySieve C)
  let f := subterminalSupportMap C
  let i := (SubterminalPresheaves C).ι
  have htr (x : T _⦋0⦌) : IsTruncatedObject (-1) x.val :=
    (mem_fullSubcategory_obj_zero _ _).1 x.property
  have hff : SimplicialMap.IsFullyFaithful f := by
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
    intro x y
    let x' := f.app (op ⦋0⦌) x
    let y' := f.app (op ⦋0⦌) y
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace x' y').KanComplex := rightMappingSpace_kanComplex _ _
    apply homotopyInverse_of_subterminal
    · exact isTruncatedObject_in_truncatedObjects (-1) y x
    · exact rightMappingSpace_truncated_of_nCategory (isNCategory_zero_nerve P)
        (by decide : (-1 : ℤ) ≤ 0) x' y'
    · intro h
      obtain ⟨e⟩ := h
      have hle := leOfHom (nerveRightMappingSpaceEquiv x' y' 0 e)
      change posetNerveEval f x ≤ posetNerveEval f y at hle
      rw [subterminalSupportMap_vertex, subterminalSupportMap_vertex] at hle
      obtain ⟨a⟩ := (supportSieve_le_iff (htr x) (htr y)).1 hle
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
        (truncatedObjectProperty (-1) (presheaves C))).ordinary
      exact (nonempty_rightMappingSpace_iff_hom x y).2 ⟨ff.preimage a⟩
  apply (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
  refine ⟨⟨fun y ↦ ?_⟩,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hff⟩
  let v := HomotopyCategory.objEquiv y
  let S := (nerveEquiv v : P).down
  let x : T _⦋0⦌ := ⟨ofSieve S, (mem_fullSubcategory_obj_zero _ _).2 (ofSieve_isTruncatedObject S)⟩
  refine ⟨HomotopyCategory.mk x, ⟨eqToIso (HomotopyCategory.objEquiv.injective ?_)⟩⟩
  apply nerveEquiv.injective
  change posetNerveEval f x = nerveEquiv v
  rw [subterminalSupportMap_vertex]
  change ULift.up (supportSieve (ofSieve S)) = nerveEquiv v
  rw [supportSieve_ofSieve]

/-- A categorical equivalence from a quasicategory to a poset nerve is
a trivial fibration. A walking isomorphism in the target is constant. -/
theorem trivialKanFibrations_of_categoricalEquivalences_nerve_poset
    {X : SSet.{u}} [X.Quasicategory] {A : Type u} [PartialOrder A]
    (f : X ⟶ nerve A) (hf : categoricalEquivalences f) :
    trivialKanFibrations f := by
  have hIso : quasicategoryIsofibrations f := by
    refine (quasicategoryIsofibrations_iff f).2
      ⟨(innerFibration_nerve_iff_quasicategory f).2 inferInstance, ⟨?_⟩⟩
    intro a b sq
    let lift : coherentIso ⟶ X :=
      SSet.const (SSet.yonedaEquiv a)
    have hLeft : coherentIso.sourceInclusion ≫ lift = a := by
      rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hAtSource : posetNerveEval (lift ≫ f) coherentIso.x₀ =
        posetNerveEval b coherentIso.x₀ := by
      have hRes : coherentIso.sourceInclusion ≫ (lift ≫ f) =
          coherentIso.sourceInclusion ≫ b := by
        rw [← Category.assoc, hLeft, sq.w]
      have h := congrArg (fun g ↦ posetNerveEval g (stdSimplex.obj₀Equiv.symm 0)) hRes
      rw [coherentIso.sourceInclusion_eq_const] at h
      exact h
    refine CommSq.HasLift.mk' ⟨lift, hLeft, nerve_poset_hom_ext fun x ↦ ?_⟩
    have hb (x : coherentIso _⦋0⦌) :
        posetNerveEval b coherentIso.x₀ = posetNerveEval b x := by
      let e : WalkingIso.zero ≅ CategoryTheory.nerveEquiv x :=
        Codiscrete.iso _ _
      let h₁ := (CategoryTheory.nerve.homEquiv
        (x := coherentIso.x₀) (y := x)).symm e.hom
      let h₂ := (CategoryTheory.nerve.homEquiv
        (x := x) (y := coherentIso.x₀)).symm e.inv
      exact le_antisymm (leOfHom (CategoryTheory.nerve.homEquiv (h₁.map b)))
        (leOfHom (CategoryTheory.nerve.homEquiv (h₂.map b)))
    exact nerveEquiv.injective (hAtSource.trans (hb x))
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨(categoricalFibrations_iff_quasicategoryIsofibrations f).2 hIso,
    hf⟩

/-- The literal support comparison lifts all simplicial monomorphisms. -/
theorem presheaves.subterminalSupportMap_trivialKanFibrations (C : SSet.{u}) :
    trivialKanFibrations (subterminalSupportMap C) :=
  trivialKanFibrations_of_categoricalEquivalences_nerve_poset _
    (subterminalSupportMap_categoricalEquivalence C)

/-- Colimit cones on the sieve nerve lift along the literal support map, and
the support map preserves every colimit of the resulting filtering rank. -/
theorem presheaves.subterminalSupportMap_isKappaContinuous (C : SSet.{u})
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsKappaContinuous (subterminalSupportMap C) κ where
  domain := {
    quasicategory := inferInstance
    isRegular := hκ
    exists_colimit {K} hK p := by
      let f := subterminalSupportMap C
      have hLifted := hS.of_injective ULift.down ULift.down_injective
      obtain ⟨c, hc, hc'⟩ := (hasKappaFilteredColimits_nerve hκ hLifted).exists_colimit hK (p ≫ f)
      have hf := subterminalSupportMap_trivialKanFibrations C
      have hrlp : (CategoryTheory.MorphismProperty.monomorphisms _).rlp f := by
        rw [SSet.rlp_monomorphisms]
        exact hf
      let sq : CommSq p (simplicialJoinInl K Δ[0]) f c := ⟨hc.symm⟩
      let : sq.HasLift := (hrlp (simplicialJoinInl K Δ[0]) (mono_rightConeInclusion K)).sq_hasLift sq
      refine ⟨sq.lift, sq.fac_left, (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (subterminalSupportMap_categoricalEquivalence C) sq.lift).1 ?_⟩
      change IsColimitDiagram (sq.lift ≫ f)
      rwa [sq.fac_right] }
  codomain := inferInstance
  preserves_colimit _ c hc := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (subterminalSupportMap_categoricalEquivalence C) c).2 hc

end PresheafComparison

/-- The actual reflector and inclusion in the poset model of a localization
of proposition-valued presheaves. The last equation is preservation of
binary meets by the reflector, computed in the ambient sieve order. -/
structure SieveReflection (C : SSet.{u}) (P : Type u) [PartialOrder P] where
  reflect : LowerSet (SieveSupport C) → P
  inclusion : P → LowerSet (SieveSupport C)
  adj : GaloisConnection reflect inclusion
  counit (p : P) : reflect (inclusion p) = p
  map_inf (a b : LowerSet (SieveSupport C)) :
    inclusion (reflect (a ⊓ b)) = inclusion (reflect a) ⊓ inclusion (reflect b)

namespace SieveReflection

variable {C : SSet.{u}} {P : Type u} [PartialOrder P]

/-- The adjunction on the original reflector and inclusion. -/
def adjunction (R : SieveReflection C P) :
    R.adj.monotone_l.functor ⊣ R.adj.monotone_u.functor :=
  R.adj.adjunction

/-- The underlying closure sends a sieve to its reflection viewed in the ambient site. -/
def nucleus (R : SieveReflection C P) : Nucleus (LowerSet (SieveSupport C)) where
  toFun := R.inclusion ∘ R.reflect
  map_inf' := R.map_inf
  idempotent' a := by
    change R.inclusion (R.reflect (R.inclusion (R.reflect a))) ≤ R.inclusion (R.reflect a)
    rw [R.counit]
  le_apply' := R.adj.le_u_l

/-- The target of the original reflector is the order of fixed points of its closure. -/
def rangeOrderIso (R : SieveReflection C P) : P ≃o Set.range R.nucleus where
  toFun p := ⟨R.inclusion p, R.inclusion p, congrArg R.inclusion (R.counit p)⟩
  invFun a := R.reflect a.1
  left_inv := R.counit
  right_inv a := Subtype.ext (Nucleus.mem_range.1 a.2)
  map_rel_iff' := by
    intro p q
    change R.inclusion p ≤ R.inclusion q ↔ p ≤ q
    rw [← R.adj, R.counit]

theorem isLocale (R : SieveReflection C P) : IsLocale P :=
  IsLocale.of_orderIso R.rangeOrderIso.symm (Order.Frame.isLocale (Set.range R.nucleus))

private theorem preservesFiniteLimitDiagram_of_galois {A B : Type u}
    [SemilatticeInf A] [OrderTop A] [PartialOrder B] {l : A →o B} {r : B →o A}
    (adj : GaloisConnection l r) (counit : ∀ b, l (r b) = b)
    (map_inf : ∀ a b, r (l (a ⊓ b)) = r (l a) ⊓ r (l b))
    {K : SSet.{u}} [K.Finite] (q : simplicialLeftCone K ⟶ nerve A)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ nerveMap l.monotone.functor) := by
  classical
  let : Fintype (K _⦋0⦌) := Fintype.ofFinite _
  let v := posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q)
  have hv : IsGLB (Set.range v) (Finset.univ.inf v) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact Finset.inf_le (Finset.mem_univ x)
    · intro a ha
      exact Finset.le_inf fun x _ ↦ ha ⟨x, rfl⟩
  have hApex : leftConeApex q = Finset.univ.inf v :=
    ((isLimitDiagram_nerve_iff q).1 hq).unique hv
  let J : InfTopHom A A :=
    ⟨⟨r ∘ l, map_inf⟩, top_unique (adj.le_u_l ⊤)⟩
  have hMeet : r (l (Finset.univ.inf v)) =
      Finset.univ.inf (fun x ↦ r (l (v x))) :=
    map_finset_inf J _ _
  apply (isLimitDiagram_nerve_iff _).2
  change IsGLB (Set.range (fun x ↦ l (v x))) (l (leftConeApex q))
  rw [hApex]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact l.monotone (Finset.inf_le (Finset.mem_univ x))
  · intro w hw
    have hle : r w ≤ r (l (Finset.univ.inf v)) := by
      rw [hMeet]
      exact Finset.le_inf fun x _ ↦ r.monotone (hw ⟨x, rfl⟩)
    simpa only [counit] using l.monotone hle

/-- The nerve of the given reflector preserves every finite limit cone,
including the empty cone. -/
theorem preservesFiniteLimitDiagram (R : SieveReflection C P)
    {K : SSet.{u}} [K.Finite]
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ nerve (LowerSet (SieveSupport C)))
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ nerveMap R.adj.monotone_l.functor) := by
  exact preservesFiniteLimitDiagram_of_galois (l := ⟨R.reflect, R.adj.monotone_l⟩)
    (r := ⟨R.inclusion, R.adj.monotone_u⟩) R.adj R.counit R.map_inf q hq

/-- A single regular rank supports colimits on both nerves and continuity of
both actual adjoints of a sieve reflection. -/
theorem exists_continuity_rank (R : SieveReflection C P) :
    ∃ κ : Cardinal.{u},
      IsKappaContinuous (nerveMap R.adj.monotone_l.functor) κ ∧
      IsKappaContinuous (nerveMap R.adj.monotone_u.functor) κ := by
  obtain ⟨κ, hκ, hSize⟩ := HasCardinalLT.exists_regular_cardinal.{u}
    (LowerSet (SieveSupport C) ⊕ P)
  exact ⟨κ, isKappaContinuous_nerveMap hκ (hSize.of_injective _ Sum.inl_injective)
      ⟨R.reflect, R.adj.monotone_l⟩,
    isKappaContinuous_nerveMap hκ (hSize.of_injective _ Sum.inr_injective)
      ⟨R.inclusion, R.adj.monotone_u⟩⟩

/-- The order comparison used after the literal support map. -/
def liftedSieveOrderIso (C : SSet.{u}) :
    ULift.{u + 1} (InfinitySieve C) ≃o ULift.{u + 1} (LowerSet (SieveSupport C)) :=
  ULift.orderIso.trans ((InfinitySieve.lowerSetOrderIso C).trans ULift.orderIso.symm)

/-- The nerve comparison between the lifted sieve and lower-set orders. -/
def liftedSieveNerveIso (C : SSet.{u}) :
    nerve (ULift.{u + 1} (InfinitySieve C)) ≅ nerve (ULift.{u + 1} (LowerSet (SieveSupport C))) where
  hom := nerveMap (liftedSieveOrderIso C).monotone.functor
  inv := nerveMap (liftedSieveOrderIso C).symm.monotone.functor
  hom_inv_id := nerve_poset_hom_ext fun x ↦
    nerveEquiv.injective ((liftedSieveOrderIso C).symm_apply_apply (nerveEquiv x))
  inv_hom_id := nerve_poset_hom_ext fun x ↦
    nerveEquiv.injective ((liftedSieveOrderIso C).apply_symm_apply (nerveEquiv x))

/-- The original reflector on the universe-lifted lower-set order. -/
def liftedReflect (R : SieveReflection C P) :
    ULift.{u + 1} (LowerSet (SieveSupport C)) →o ULift.{u + 1} P :=
  (⟨R.reflect, R.adj.monotone_l⟩ : LowerSet (SieveSupport C) →o P).uliftMap

/-- The original inclusion with values in the universe-lifted sieve order. -/
def liftedInclusion (R : SieveReflection C P) :
    ULift.{u + 1} P →o ULift.{u + 1} (InfinitySieve C) :=
  (⟨(liftedSieveOrderIso C).symm, (liftedSieveOrderIso C).symm.monotone⟩ :
      ULift.{u + 1} (LowerSet (SieveSupport C)) →o ULift.{u + 1} (InfinitySieve C)).comp
    (⟨R.inclusion, R.adj.monotone_u⟩ : P →o LowerSet (SieveSupport C)).uliftMap

/-- The original sieve reflector, applied to the support of a subterminal
presheaf. Its target is lifted to the presheaf universe. -/
noncomputable def presheafReflector (R : SieveReflection C P) :
    (SubterminalPresheaves C).toSSet ⟶ nerve (ULift.{u + 1} P) :=
  presheaves.subterminalSupportMap C ≫
    (liftedSieveNerveIso C).hom ≫ nerveMap R.liftedReflect.monotone.functor

/-- The support reflector and a lift of the original sieve inclusion have a
strict counit and preserve filtered colimits at the same regular rank.
The support reflector also preserves every finite limit cone. -/
theorem exists_presheafReflection_at_rank (R : SieveReflection C P)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ)
    (hP : HasCardinalLT P κ) :
    ∃ i : nerve (ULift.{u + 1} P) ⟶ (SubterminalPresheaves C).toSSet,
      i ≫ presheaves.subterminalSupportMap C = nerveMap R.liftedInclusion.monotone.functor ∧
      i ≫ R.presheafReflector = 𝟙 _ ∧
      IsQuasicategoryLeftAdjoint R.presheafReflector i ∧ SimplicialMap.IsFullyFaithful i ∧
      IsKappaContinuous i κ ∧ IsKappaContinuous R.presheafReflector κ ∧
      ∀ (K : SSet.{u + 1}) [K.Finite] (q : simplicialLeftCone K ⟶
        (SubterminalPresheaves C).toSSet), IsLimitDiagram q →
          IsLimitDiagram (q ≫ R.presheafReflector) := by
  let S := presheaves.subterminalSupportMap C
  let O := (liftedSieveNerveIso C).hom
  let L := nerveMap R.liftedReflect.monotone.functor
  let I := nerveMap R.liftedInclusion.monotone.functor
  have hTriv := presheaves.subterminalSupportMap_trivialKanFibrations C
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hTriv
  let i := I ≫ s
  have hi : i ≫ S = I := by rw [Category.assoc, hs, Category.comp_id]
  have hε : i ≫ R.presheafReflector = 𝟙 _ := by
    change i ≫ S ≫ O ≫ L = _
    rw [← Category.assoc, ← Category.assoc, hi]
    apply nerve_poset_hom_ext
    intro x
    apply nerveEquiv.injective
    change ULift.up (R.reflect (R.inclusion (nerveEquiv x).down)) = nerveEquiv x
    exact congrArg ULift.up (R.counit _)
  have hAdj : IsQuasicategoryLeftAdjoint R.presheafReflector i := by
    have hS := isQuasicategoryLeftAdjoint_trivial_section hTriv s hs
    let left : ULift.{u + 1} (InfinitySieve C) →o ULift.{u + 1} P :=
      R.liftedReflect.comp ⟨liftedSieveOrderIso C, (liftedSieveOrderIso C).monotone⟩
    have hGalois : GaloisConnection left R.liftedInclusion := by
      intro a b
      exact (R.adj ((liftedSieveOrderIso C) a).down b.down).trans
        ((liftedSieveOrderIso C).le_symm_apply)
    have h := nerveMap_isQuasicategoryLeftAdjoint_of_galois hGalois
    exact HigherToposTheory.isQuasicategoryLeftAdjoint_comp S (O ≫ L) s I hS h
  have hFull : SimplicialMap.IsFullyFaithful i := by
    have hS := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences S
      (presheaves.subterminalSupportMap_categoricalEquivalence C)
    apply (SimplicialMap.postcomp_geometricEquivalence_iff i S hS).1.1
    rw [hi]
    apply nerveMap_isFullyFaithful_of_orderReflection
    intro a b hab
    have hIncl : R.inclusion a.down ≤ R.inclusion b.down :=
      (liftedSieveOrderIso C).monotone hab
    change a.down ≤ b.down
    simpa only [R.counit] using R.adj.monotone_l hIncl
  have hSource := presheaves.subterminalSupportMap_isKappaContinuous C hκ hS
  have hLifted : HasCardinalLT (ULift.{u + 1} (InfinitySieve C)) κ :=
    hS.of_injective ULift.down ULift.down_injective
  have hLower : HasCardinalLT (ULift.{u + 1} (LowerSet (SieveSupport C))) κ :=
    hLifted.of_injective _ (liftedSieveOrderIso C).symm.injective
  have hI := isKappaContinuous_nerveMap hκ
    (hP.of_injective ULift.down ULift.down_injective) R.liftedInclusion
  refine ⟨i, hi, hε, hAdj, hFull, ⟨hI.domain, inferInstance, ?_⟩,
    hSource.comp ((isKappaContinuous_nerveMap hκ hLifted
      ⟨liftedSieveOrderIso C, (liftedSieveOrderIso C).monotone⟩).comp (isKappaContinuous_nerveMap hκ hLower
        R.liftedReflect)), ?_⟩
  · intro K hK c hc
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (presheaves.subterminalSupportMap_categoricalEquivalence C) (c ≫ i)).1
    let c' : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ _ := c
    change IsColimitDiagram (K := K) ((c' ≫ i) ≫ S)
    rw [Category.assoc c' i S, hi]
    exact hI.preserves_colimit hK c hc
  · intro K _ q hq
    have hS := (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (presheaves.subterminalSupportMap_categoricalEquivalence C) q).2 hq
    have hO : IsIso O := Iso.isIso_hom _
    have hSO := (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso O) (q ≫ S)).2 hS
    have hLimit := preservesFiniteLimitDiagram_of_galois
      (l := R.liftedReflect)
      (r := (⟨R.inclusion, R.adj.monotone_u⟩ : P →o LowerSet (SieveSupport C)).uliftMap)
      (fun a b ↦ R.adj a.down b.down)
      (fun b ↦ congrArg ULift.up (R.counit b.down))
      (fun a b ↦ congrArg ULift.up (R.map_inf a.down b.down)) _ hSO
    let q' : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ _ := q
    change IsLimitDiagram (K := K) (((q' ≫ S) ≫ O) ≫ L) at hLimit
    change IsLimitDiagram (K := K) (q' ≫ S ≫ O ≫ L)
    rwa [← Category.assoc q' S (O ≫ L), ← Category.assoc (q' ≫ S) O L]

/-- Both nerves and the literal subterminal-presheaf presentation admit a
common regular rank for the two maps of any given sieve reflection. -/
theorem exists_presheafReflection (R : SieveReflection C P) :
    ∃ (κ : Cardinal.{u}) (i : nerve (ULift.{u + 1} P) ⟶ (SubterminalPresheaves C).toSSet),
      i ≫ presheaves.subterminalSupportMap C = nerveMap R.liftedInclusion.monotone.functor ∧
      i ≫ R.presheafReflector = 𝟙 _ ∧
      IsQuasicategoryLeftAdjoint R.presheafReflector i ∧ SimplicialMap.IsFullyFaithful i ∧
      IsKappaContinuous i κ ∧ IsKappaContinuous R.presheafReflector κ ∧
      ∀ (K : SSet.{u + 1}) [K.Finite] (q : simplicialLeftCone K ⟶
        (SubterminalPresheaves C).toSSet), IsLimitDiagram q →
          IsLimitDiagram (q ≫ R.presheafReflector) := by
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal.{u}
    (InfinitySieve C ⊕ P)
  exact ⟨κ, R.exists_presheafReflection_at_rank hκ
    (h.of_injective _ Sum.inl_injective) (h.of_injective _ Sum.inr_injective)⟩

/-- A sieve reflection induces a localization of the literal full
subcategory of subterminal presheaves. -/
theorem presheafReflector_isLocalizationFunctor (R : SieveReflection C P) :
    IsLocalizationFunctor R.presheafReflector := by
  obtain ⟨_, i, _, _, hAdj, hFull, _⟩ := R.exists_presheafReflection
  exact ⟨i, hAdj, hFull⟩

end SieveReflection

/-- The literal subterminal-presheaf category has finite limits. Construct the
cone from the greatest lower bound of the support values, then lift it
along the support comparison with the original diagram fixed. -/
theorem presheaves.subterminalPresheaves_admitsFiniteLimits (C : SSet.{u}) :
    AdmitsFiniteColimits (SubterminalPresheaves C).toSSet.op := by
  apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
  intro K _ p
  let f := subterminalSupportMap C
  let g := (SieveReflection.liftedSieveNerveIso C).hom
  let A := ULift.{u + 1} (LowerSet (SieveSupport C))
  let v := posetNerveEval (p ≫ f ≫ g)
  let b : A := sInf (Set.range v)
  let pt : (Δ[0] : SSet.{u + 1}) ⟶ nerve A := SSet.const (nerveEquiv.symm b)
  have hOrder : ∀ x y, posetNerveEval pt x ≤ v y := by
    intro x y
    change nerveEquiv (nerveEquiv.symm b) ≤ v y
    rw [Equiv.apply_symm_apply]
    exact sInf_le (Set.mem_range_self y)
  let m := (nervePosetJoinHomEquiv Δ[0] K A).symm ⟨(pt, p ≫ f ≫ g), hOrder⟩
  have hBase : simplicialJoinInr Δ[0] K ≫ m = p ≫ f ≫ g :=
    nervePosetJoinHomEquiv_symm_inr _
  have hPoint : simplicialJoinInl Δ[0] K ≫ m = pt := nervePosetJoinHomEquiv_symm_inl _
  have hLim : IsLimitDiagram m := by
    apply (isLimitDiagram_nerve_iff _).2
    change IsGLB (Set.range (posetNerveEval (simplicialJoinInr Δ[0] K ≫ m)))
      (posetNerveEval (simplicialJoinInl Δ[0] K ≫ m) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBase, hPoint]
    change IsGLB (Set.range v) (nerveEquiv (nerveEquiv.symm b))
    rw [Equiv.apply_symm_apply]
    exact isGLB_sInf _
  have hIso : IsIso g := Iso.isIso_hom _
  have hf : (CategoryTheory.MorphismProperty.monomorphisms _).rlp (f ≫ g) := by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations.comp_mem _ _ (subterminalSupportMap_trivialKanFibrations C)
      (trivialKanFibrations.of_isIso g)
  let sq : CommSq p (simplicialJoinInr Δ[0] K) (f ≫ g) m := ⟨hBase.symm⟩
  let : sq.HasLift := (hf _ (mono_inr Δ[0] K)).sq_hasLift sq
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨sq.lift, sq.fac_left⟩
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 ?_⟩
  have h := categoricalEquivalences.comp_mem _ _
    (subterminalSupportMap_categoricalEquivalence C) (categoricalEquivalences.of_isIso g)
  apply (isLimitDiagram_comp_iff_of_categoricalEquivalences h _).1
  change IsLimitDiagram ((simplicialOvercategoryVertexEquiv p
    ((simplicialOvercategoryVertexEquiv p).symm ⟨sq.lift, sq.fac_left⟩)).val ≫ (f ≫ g))
  rwa [Equiv.apply_symm_apply, sq.fac_right]

/-- The support reflector is left exact in the mounted Book predicate. -/
theorem SieveReflection.presheafReflector_isLeftExact {C : SSet.{u}}
    {P : Type u} [PartialOrder P] (R : SieveReflection C P) :
    IsLeftExact R.presheafReflector := by
  obtain ⟨_, _, _, _, _, _, _, _, hLim⟩ := R.exists_presheafReflection
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    (presheaves.subterminalPresheaves_admitsFiniteLimits C) _).2 hLim


section ActualLocalization

open Opposite

private theorem posetNerveEval_le_of_edge {X : SSet.{u}} {A : Type u} [PartialOrder A]
    (p : X ⟶ nerve A) {x y : X _⦋0⦌} (e : Edge x y) :
    posetNerveEval p x ≤ posetNerveEval p y :=
  leOfHom (CategoryTheory.nerve.homEquiv (e.map p))

set_option backward.isDefEq.respectTransparency false in
private theorem map_inf_of_preserves_finite_cones {A : Type u} [SemilatticeInf A]
    (f : nerve A ⟶ nerve A)
    (hf : ∀ (K : SSet.{u}) [K.Finite] (q : simplicialJoin (Δ[0] : SSet) K ⟶ nerve A),
      IsLimitDiagram q → IsLimitDiagram (q ≫ f)) (a b : A) :
    posetNerveEval f (nerveEquiv.symm (a ⊓ b)) =
      posetNerveEval f (nerveEquiv.symm a) ⊓ posetNerveEval f (nerveEquiv.symm b) := by
  let K : SSet.{u} := endpointPair
  let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1
    ((isKappaSmall_const_iff _ Cardinal.aleph0.{u}).2 ((hasCardinalLT_aleph0_iff _).2 inferInstance))
  let v (x : K _⦋0⦌) : A := if x.down then b else a
  let p := (nervePosetHomEquiv K A).symm ⟨v, fun _ ↦ le_rfl⟩
  have hp (x : K _⦋0⦌) : posetNerveEval p x = v x :=
    congrArg (fun z ↦ z.val x) ((nervePosetHomEquiv K A).apply_symm_apply _)
  let pt : (Δ[0] : SSet.{u}) ⟶ nerve A := SSet.const (nerveEquiv.symm (a ⊓ b))
  let q := (nervePosetJoinHomEquiv Δ[0] K A).symm ⟨(pt, p), fun x y ↦ by
    change nerveEquiv (nerveEquiv.symm (a ⊓ b)) ≤ posetNerveEval p y
    rw [Equiv.apply_symm_apply, hp]
    rcases y with ⟨y⟩
    cases y
    · exact inf_le_left
    · exact inf_le_right⟩
  have hBase : simplicialJoinInr Δ[0] K ≫ q = p := nervePosetJoinHomEquiv_symm_inr _
  have hPoint : simplicialJoinInl Δ[0] K ≫ q = pt := nervePosetJoinHomEquiv_symm_inl _
  have hRange : Set.range v = {a, b} := by
    ext z
    constructor
    · rintro ⟨⟨x⟩, rfl⟩
      cases x <;> simp [v]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨⟨false⟩, rfl⟩
      · exact ⟨⟨true⟩, rfl⟩
  have hq : IsLimitDiagram q := by
    apply (isLimitDiagram_nerve_iff _).2
    change IsGLB (Set.range (posetNerveEval (simplicialJoinInr Δ[0] K ≫ q)))
      (posetNerveEval (simplicialJoinInl Δ[0] K ≫ q) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBase, hPoint, show posetNerveEval p = v from funext hp, hRange]
    change IsGLB {a, b} (nerveEquiv (nerveEquiv.symm (a ⊓ b)))
    rw [Equiv.apply_symm_apply]
    exact isGLB_pair
  let m : A → A := fun x ↦ posetNerveEval f (nerveEquiv.symm x)
  have hmf (x : K _⦋0⦌) : posetNerveEval (p ≫ f) x = m (v x) := by
    have hx := congrArg nerveEquiv.symm (hp x)
    change nerveEquiv.symm (nerveEquiv (p.app (op ⦋0⦌) x)) = _ at hx
    rw [Equiv.symm_apply_apply] at hx
    change posetNerveEval f (p.app _ x) = _
    rw [hx]
  have hr : Set.range (posetNerveEval (p ≫ f)) = {m a, m b} := by
    rw [show posetNerveEval (p ≫ f) = m ∘ v from funext hmf, Set.range_comp, hRange]
    simp
  have h := (isLimitDiagram_nerve_iff _).1 (hf K q hq)
  change IsGLB (Set.range (posetNerveEval (simplicialJoinInr Δ[0] K ≫ q ≫ f)))
    (posetNerveEval (simplicialJoinInl Δ[0] K ≫ q ≫ f) (stdSimplex.obj₀Equiv.symm 0)) at h
  rw [← Category.assoc, hBase, hr, ← Category.assoc, hPoint] at h
  exact h.unique isGLB_pair

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Transport an arbitrary left exact localization of literal subterminal
presheaves along the support comparison. Its given inclusion identifies the
target with the nerve of the fixed sieves of the induced nucleus. -/
theorem presheaves.leftExactLocalization_fixedSieves {C : SSet.{u}}
    {X : SSet.{u + 1}} [X.Quasicategory]
    {L : (SubterminalPresheaves C).toSSet ⟶ X}
    {i : X ⟶ (SubterminalPresheaves C).toSSet}
    (hAdj : IsQuasicategoryLeftAdjoint L i) (hi : SimplicialMap.IsFullyFaithful i)
    (hL : IsLeftExact L) :
    ∃ (s : nerve (ULift.{u + 1} (LowerSet (SieveSupport C))) ⟶
        (SubterminalPresheaves C).toSSet),
      s ≫ (subterminalSupportMap C ≫ (SieveReflection.liftedSieveNerveIso C).hom) = 𝟙 _ ∧
      IsQuasicategoryLeftAdjoint (s ≫ L)
        (i ≫ subterminalSupportMap C ≫ (SieveReflection.liftedSieveNerveIso C).hom) ∧
      (∀ (K : SSet.{u + 1}) [K.Finite]
        (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶
          nerve (ULift.{u + 1} (LowerSet (SieveSupport C)))),
        IsLimitDiagram q → IsLimitDiagram (q ≫ (s ≫ L))) ∧
      ∃ (j : Nucleus (LowerSet (SieveSupport C)))
        (e : X ⟶ nerve (ULift.{u + 1} (Set.range j))),
        categoricalEquivalences e ∧
        e ≫ nerveMap
          (show Monotone (fun x : ULift.{u + 1} (Set.range j) ↦
            (ULift.up x.down.val : ULift.{u + 1} (LowerSet (SieveSupport C))))
            from fun _ _ h ↦ h).functor =
          i ≫ subterminalSupportMap C ≫ (SieveReflection.liftedSieveNerveIso C).hom ∧
        ∀ a, posetNerveEval
          ((s ≫ L) ≫ (i ≫ subterminalSupportMap C ≫ (SieveReflection.liftedSieveNerveIso C).hom))
          (nerveEquiv.symm (ULift.up a)) = ULift.up (j a) := by
  let A := ULift.{u + 1} (LowerSet (SieveSupport C))
  let F : (SubterminalPresheaves C).toSSet ⟶ nerve A :=
    subterminalSupportMap C ≫ (SieveReflection.liftedSieveNerveIso C).hom
  have hF : trivialKanFibrations F := trivialKanFibrations.comp_mem _ _
    (subterminalSupportMap_trivialKanFibrations C) (trivialKanFibrations.of_isIso _)
  have hFe : categoricalEquivalences F := categoricalEquivalences.comp_mem _ _
    (subterminalSupportMap_categoricalEquivalence C) (categoricalEquivalences.of_isIso _)
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hF
  let l := s ≫ L
  let r := i ≫ F
  have h : IsQuasicategoryLeftAdjoint l r := HigherToposTheory.isQuasicategoryLeftAdjoint_comp
    s L F i (isQuasicategoryLeftAdjoint_section_trivial hF s hs) hAdj
  have hr : SimplicialMap.IsFullyFaithful r :=
    (SimplicialMap.postcomp_geometricEquivalence_iff i F
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F hFe)).1.2 hi
  obtain ⟨η, _⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l r).1 h
  let : X.op.Quasicategory := quasicategory_op
  let : (nerve A).op.Quasicategory := quasicategory_op
  obtain ⟨ε, _⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.op
  let m : A → A := fun a ↦ posetNerveEval (l ≫ r) (nerveEquiv.symm a)
  have hUnit (a : A) : a ≤ m a := by
    have hle := posetNerveEval_le_of_edge (𝟙 (nerve A)) (η.component (nerveEquiv.symm a))
    change nerveEquiv (nerveEquiv.symm a) ≤ m a at hle
    rwa [Equiv.apply_symm_apply] at hle
  have hFix (x : X _⦋0⦌) : m (posetNerveEval r x) = posetNerveEval r x := by
    apply le_antisymm _ (hUnit _)
    let edge := Edge.ofSimplicialObjectHomotopy ε.opCounit.toSimplicialObjectHomotopy x
    have he := posetNerveEval_le_of_edge r edge
    change posetNerveEval r ((r ≫ l).app (op ⦋0⦌) x) ≤ posetNerveEval r x at he
    change posetNerveEval r (l.app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv (r.app (op ⦋0⦌) x)))) ≤ _
    rwa [Equiv.symm_apply_apply]
  have hLimitLeft (K : SSet.{u + 1}) [K.Finite]
      (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ nerve A)
      (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ l) := by
    have hqs : IsLimitDiagram (K := K) (q ≫ s) := by
      apply (isLimitDiagram_comp_iff_of_categoricalEquivalences hFe _).1
      rwa [Category.assoc, hs, Category.comp_id]
    rw [show q ≫ l = (q ≫ s) ≫ L from (Category.assoc q s L).symm]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams
      (subterminalPresheaves_admitsFiniteLimits C) L).1 hL K (q ≫ s) hqs
  have hLimit (K : SSet.{u + 1}) [K.Finite]
      (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ nerve A)
      (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ l ≫ r) := by
    have hqi := hAdj.isLimitDiagram_comp _ (hLimitLeft K q hq)
    simpa only [r, Category.assoc] using
      (isLimitDiagram_comp_iff_of_categoricalEquivalences hFe _).2 hqi
  let j : Nucleus (LowerSet (SieveSupport C)) := {
    toFun := fun a ↦ (m (ULift.up a)).down
    map_inf' := fun a b ↦ congrArg ULift.down (map_inf_of_preserves_finite_cones (l ≫ r) hLimit
      (ULift.up a) (ULift.up b))
    idempotent' := fun a ↦ le_of_eq (congrArg ULift.down (hFix
      (l.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up a)))))
    le_apply' := fun a ↦ hUnit (ULift.up a) }
  let B := ULift.{u + 1} (Set.range j)
  let k : B →o A := ⟨fun x ↦ ULift.up x.down.val, fun _ _ h ↦ h⟩
  let v (x : X _⦋0⦌) : B := ULift.up ⟨(posetNerveEval r x).down,
    ⟨(posetNerveEval r x).down, congrArg ULift.down (hFix x)⟩⟩
  let e := (nervePosetHomEquiv X B).symm ⟨v, fun z ↦
    (nervePosetHomEquiv X A r).property z⟩
  have he (x : X _⦋0⦌) : posetNerveEval e x = v x :=
    congrArg (fun a ↦ a.val x) ((nervePosetHomEquiv X B).apply_symm_apply _)
  have hek : e ≫ nerveMap k.monotone.functor = r := by
    apply nerve_poset_hom_ext
    intro x
    apply nerveEquiv.injective
    change k (posetNerveEval e x) = posetNerveEval r x
    rw [he]
    rfl
  have heff : SimplicialMap.IsFullyFaithful e := by
    let k' := nerveMap k.monotone.functor
    have hk : SimplicialMap.IsFullyFaithful k' :=
      nerveMap_isFullyFaithful_of_orderReflection k (fun _ _ h ↦ h)
    have hcomp : SimplicialMap.IsFullyFaithful (e ≫ k') := (congrArg SimplicialMap.IsFullyFaithful hek).mpr hr
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
    intro x y
    let x' := e.app (op ⦋0⦌) x
    let y' := e.app (op ⦋0⦌) y
    let f := LeanFormalizations.Quasicategories.rightMappingSpaceMap e x y
    let g := LeanFormalizations.Quasicategories.rightMappingSpaceMap k' x' y'
    have hg := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hk x' y'
    have hfg := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hcomp x y
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hfg
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x' y'
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (k'.app (op ⦋0⦌) x') (k'.app (op ⦋0⦌) y')
    apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1
    exact categoricalEquivalences.of_postcomp f g
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan g).2 hg)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan (f ≫ g)).2 hfg)
  have heSurj : (SSet.mapHomotopyCategory e).EssSurj := by
    constructor
    intro y
    let b : B := nerveEquiv (HomotopyCategory.objEquiv y)
    let x := l.app (op ⦋0⦌) (nerveEquiv.symm (k b))
    refine ⟨HomotopyCategory.mk x, ⟨eqToIso (HomotopyCategory.objEquiv.injective ?_)⟩⟩
    apply nerveEquiv.injective
    change posetNerveEval e x = b
    rw [he]
    apply ULift.ext
    apply Subtype.ext
    exact Nucleus.mem_range.1 b.down.property
  refine ⟨s, hs, h, hLimitLeft, j, e, ?_, hek, fun _ ↦ rfl⟩
  apply (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
  exact ⟨heSurj,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 heff⟩

set_option backward.isDefEq.respectTransparency false in
private theorem absolute_ranked_colimit_nerve {K D : SSet.{u}} [D.Quasicategory]
    {A : Type u} [PartialOrder A] {κ : Cardinal.{v}} (hK : IsKappaFiltered K κ)
    (hA : HasCardinalLT A κ) (q : simplicialRightCone K ⟶ nerve A)
    (hq : IsColimitDiagram q) (F : nerve A ⟶ D) : IsColimitDiagram (q ≫ F) := by
  let p := simplicialRightConeDiagram.app K ≫ q
  let I := Set.range (posetNerveEval p)
  let j := (show Monotone (Subtype.val : I → A) from fun _ _ h ↦ h).functor
  let f := (nervePosetHomEquiv K I).symm
    ⟨fun x ↦ ⟨posetNerveEval p x, Set.mem_range_self x⟩,
      fun e ↦ (nervePosetHomEquiv K A p).property e⟩
  have hf (x : K _⦋0⦌) : posetNerveEval f x =
      ⟨posetNerveEval p x, Set.mem_range_self x⟩ :=
    congrArg (fun w ↦ w.val x) ((nervePosetHomEquiv K I).apply_symm_apply _)
  have hfp : f ≫ nerveMap j = p := by
    apply nerve_poset_hom_ext
    intro x
    apply nerveEquiv.injective
    change (posetNerveEval f x).val = _
    rw [hf]
    rfl
  have hCof : IsCofinal f := by
    apply isCofinal_of_surjective_labels
    · exact (isFiltered_iff K).2 ⟨hK.1, fun {T} hT g ↦ by
        let : T.Finite := hT
        exact hK.2.2 (hasCardinalLT_of_finite _ κ hK.2.1.aleph0_le) g⟩
    · rintro ⟨a, x, rfl⟩
      exact ⟨x, hf x⟩
  obtain ⟨hm, hu⟩ := isGreatest_rightConeApex_of_isKappaFiltered hK hA q hq
  let t : I := ⟨rightConeApex q, hm⟩
  let ht : CategoryTheory.Limits.IsTerminal t :=
    CategoryTheory.Limits.IsTerminal.ofUniqueHom (fun x ↦ homOfLE (hu x.property))
      (fun _ _ ↦ Subsingleton.elim _ _)
  let Qt : simplicialRightCone (nerve I) ⟶ nerve I := terminalNerveCone ht
  have hbase : simplicialRightConeDiagram.app (nerve I) ≫ Qt = 𝟙 _ := terminalNerveCone_inl ht
  have hpoint : simplicialRightConePoint.app (nerve I) ≫ Qt = nervePoint t := terminalNerveCone_inr ht
  have hq' : simplicialRightConeFunctor.map f ≫ Qt ≫ nerveMap j = q := by
    apply nerve_poset_join_hom_ext
    · change simplicialRightConeDiagram.app K ≫
          (simplicialRightConeFunctor.map f ≫ Qt ≫ nerveMap j) = p
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
        ← Category.assoc (simplicialRightConeDiagram.app (nerve I)), hbase, Category.id_comp]
      exact hfp
    · apply nerve_poset_hom_ext
      intro x
      have hx : x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst x
      apply nerveEquiv.injective
      change posetNerveEval (simplicialRightConePoint.app K ≫
        (simplicialRightConeFunctor.map f ≫ Qt ≫ nerveMap j)) _ = rightConeApex q
      rw [← Category.assoc, ← simplicialRightConePoint.naturality, Category.assoc]
      change posetNerveEval (simplicialRightConePoint.app (nerve I) ≫ Qt ≫ nerveMap j) _ = _
      rw [← Category.assoc, hpoint, nervePoint_eq_const]
      change (nerveEquiv (nerveEquiv.symm t)).val = rightConeApex q
      rw [Equiv.apply_symm_apply]
  have h := (hCof.isColimitDiagram_reindex_iff (Qt ≫ (nerveMap j ≫ F))).2
    (isColimitDiagram_terminalNerveCone ht (nerveMap j ≫ F))
  simpa only [← Category.assoc, hq'] using h

set_option backward.isDefEq.respectTransparency false in
/-- A colimit at a regular rank above the size of an equivalent poset is
preserved by every functor. The original diagram factors cofinally through
its image, whose greatest element gives the terminal cocone. -/
theorem isColimitDiagram_comp_of_smallPoset {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {A : Type u} [PartialOrder A]
    {κ : Cardinal.{v}} (hK : IsKappaFiltered K κ) (hA : HasCardinalLT A κ)
    {e : C ⟶ nerve A} (he : categoricalEquivalences e)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q) (F : C ⟶ D) :
    IsColimitDiagram (q ≫ F) := by
  obtain ⟨g, hg, _⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hq' := (isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq
  have h := absolute_ranked_colimit_nerve hK hA (q ≫ e) hq' (g ≫ F)
  have h' : IsColimitDiagram (q ≫ ((e ≫ g) ≫ F)) := by
    rw [Category.assoc e, ← Category.assoc]
    exact h
  have hHom := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg
  simpa only [Category.id_comp] using
    (isColimitDiagram_comp_iff_of_areHomotopic (hHom.comp_right F) q).1 h'

/-- Every point of a quasicategory equivalent to a poset smaller than `κ`
is `κ`-compact. This uses the original, space-valued covariant Yoneda test. -/
theorem isKappaCompactObject_of_smallPoset {C : SSet.{u}} [C.Quasicategory]
    {A : Type u} [PartialOrder A] {κ : Cardinal.{v}}
    (hA : HasCardinalLT A κ) (hCol : HasKappaFilteredColimits C κ)
    {e : C ⟶ nerve A} (he : categoricalEquivalences e) (x : C _⦋0⦌) :
    IsKappaCompactObject.{u, v, w} κ x := by
  refine ⟨hCol.of_indexSize, ?_⟩
  intro K _ hK c hc
  let f := (SSet.uliftFunctor.{u + 1, u}).map e ≫ (EndpointChain.posetNerveULiftIso A).hom
  have hf : categoricalEquivalences f := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map he) (categoricalEquivalences.of_isIso _)
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  have hLiftK := (isKappaFiltered_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
      ((isKappaFiltered_iff_shared K κ).1 hK))
  exact isColimitDiagram_comp_of_smallPoset hLiftK
    (hA.of_injective ULift.down ULift.down_injective) hf (IndAmbient.liftCone c)
    ((IndAmbient.isColimitDiagram_liftCone_iff c).2 hc) (printedCovariantYonedaRestriction x)


/-- The compact-generation form of HTT Proposition 5.4.2.2(3).
The fully faithful functor presents an essentially small full subcategory.
Every vertex is equivalent to the apex of an actual small filtered colimit
whose diagram factors through that subcategory. -/
def IsKappaAccessibleQuasicategory (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  HasSmallKappaFilteredColimits.{u, v, w} C κ ∧
    ∃ (B : SSet.{u}) (_ : B.Quasicategory) (_ : FunctorToTypes.Small.{w} B)
      (f : B ⟶ C), SimplicialMap.IsFullyFaithful f ∧
      (∀ b : B _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) b)) ∧
      ∀ x : C _⦋0⦌, ∃ (K : SSet.{u}) (_ : FunctorToTypes.Small.{w} K)
        (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ C),
        simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
        Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
          HomotopyCategory.mk x)

/-- The lifted nerve of a small poset is degreewise small. -/
theorem small_nerve_liftedPoset (P : Type u) [PartialOrder P] :
    FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} P)) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (ULift.{u + 1} P) n)
    apply small_of_injective (f := fun (x : ComposableArrows (ULift.{u + 1} P) n)
      (i : Fin (n + 1)) ↦ (x.obj i).down)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton)

/-- An ambient quasicategory equivalent to the nerve of a small poset is
accessible at every regular rank above the size of that poset. -/
theorem isKappaAccessibleQuasicategory_of_smallPoset {C : SSet.{u + 1}} [C.Quasicategory]
    {P : Type u} [PartialOrder P] {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hP : HasCardinalLT P κ)
    {e : C ⟶ nerve (ULift.{u + 1} P)} (he : categoricalEquivalences e) :
    IsKappaAccessibleQuasicategory.{u + 1, v, u} C κ := by
  let B := nerve (ULift.{u + 1} P)
  have hp : HasCardinalLT (ULift.{u + 1} P) κ :=
    hP.of_injective ULift.down ULift.down_injective
  have htriv := trivialKanFibrations_of_categoricalEquivalences_nerve_poset e he
  have hCol : HasKappaFilteredColimits C κ := {
    quasicategory := inferInstance
    isRegular := hκ
    exists_colimit {K} hK d := by
      obtain ⟨q, hq, hColQ⟩ := (hasKappaFilteredColimits_nerve hκ hp).exists_colimit hK (d ≫ e)
      let sq : CommSq d (simplicialJoinInl K Δ[0]) e q := ⟨hq.symm⟩
      have hrlp := (trivialKanFibrations_eq_rlp_monomorphisms ▸ htriv)
      let : sq.HasLift := (hrlp _ (mono_rightConeInclusion K)).sq_hasLift sq
      refine ⟨sq.lift, sq.fac_left, (isColimitDiagram_comp_iff_of_categoricalEquivalences he _).1 ?_⟩
      rw [sq.fac_right]
      exact hColQ }
  obtain ⟨g, hg, hg'⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hge := (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, hg', hg⟩
  have hEss := (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).1 hge
  have hFully := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2 hEss.2
  refine ⟨hCol.of_indexSize, B, inferInstance, small_nerve_liftedPoset P, g, hFully,
    fun b ↦ isKappaCompactObject_of_smallPoset hp hCol he (g.app (op ⦋0⦌) b), ?_⟩
  intro x
  obtain ⟨y, hy⟩ := hEss.1.mem_essImage (HomotopyCategory.mk x)
  let b := HomotopyCategory.objEquiv y
  let K : SSet.{u + 1} := Δ[1]
  have hSmall : FunctorToTypes.Small.{u} K :=
    fun _ ↦ small_of_injective (f := SSet.stdSimplex.objEquiv) SSet.stdSimplex.objEquiv.injective
  let d : K ⟶ B := SSet.const b
  let c : simplicialRightCone K ⟶ C := SSet.const (g.app (op ⦋0⦌) b)
  refine ⟨K, hSmall,
    (isKappaFiltered_iff_shared _ _).2 (isKappaFiltered_stdSimplexOne hκ), d, c, ?_,
    isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋1⦌) _, ?_⟩
  · exact (SSet.comp_const _ _).trans (SSet.const_comp _ _).symm
  · have hc : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = g.app (op ⦋0⦌) b :=
      const_app_zero _ _
    have h : HomotopyCategory.mk b = y := HomotopyCategory.objEquiv.symm_apply_apply y
    rw [hc]
    change Nonempty ((SSet.mapHomotopyCategory g).obj (HomotopyCategory.mk b) ≅ _)
    rwa [h]

/-- HTT Definition 6.4.1.1 at rank zero. Accessibility of the localization is
expressed on the actual endofunctor, as in HTT Proposition 5.5.4.2(3)(ii),
with accessibility of its literal ambient category. -/
def IsLiteralZeroTopos (X : SSet.{u + 1}) : Prop :=
  ∃ (C : SSet.{u}) (_ : C.Quasicategory)
    (L : (SubterminalPresheaves C).toSSet ⟶ X)
    (i : X ⟶ (SubterminalPresheaves C).toSSet),
    IsQuasicategoryLeftAdjoint L i ∧ SimplicialMap.IsFullyFaithful i ∧ IsLeftExact L ∧
    (∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u}
      (SubterminalPresheaves C).toSSet κ) ∧
    ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ i) κ


end ActualLocalization

/-- The sieve-reflection specification for rank zero in HTT §6.4.2.
The reflective target is a poset because the proposition-valued presheaf
category is a poset up to categorical equivalence. -/
def IsZeroTopos (X : SSet.{u}) : Prop :=
  ∃ (C : SSet.{u}) (_ : C.Quasicategory) (P : Type u) (_ : PartialOrder P),
    Nonempty (SieveReflection C P) ∧
      ∃ f : X ⟶ nerve P, categoricalEquivalences f

noncomputable def nerveSupportEquiv (P : Type u) [PartialOrder P] :
    (nerve P).HomotopyCategory ≌ P :=
  Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of P)))

/-- The site preorder of a poset nerve is identified by the nerve adjunction. -/
noncomputable def nerveSieveSupportOrderIso (P : Type u) [PartialOrder P] :
    SieveSupport (nerve P) ≃o P where
  toFun x := (nerveSupportEquiv P).functor.obj x
  invFun p := (nerveSupportEquiv P).inverse.obj p
  left_inv x := by
    change (nerveSupportEquiv P).inverse.obj ((nerveSupportEquiv P).functor.obj x) = x
    change (((nerveAdjunction.counit.app (Cat.of P)) ≫
      inv (nerveAdjunction.counit.app (Cat.of P))).toFunctor.obj x) = x
    rw [IsIso.hom_inv_id]
    rfl
  right_inv p := by
    let e := nerveSupportEquiv P
    exact le_antisymm (leOfHom (e.counit.app p)) (leOfHom (e.counitInv.app p))
  map_rel_iff' := by
    intro x y
    change _ ↔ Nonempty ((show (nerve P).HomotopyCategory from x) ⟶ y)
    constructor
    · intro h
      exact ⟨(nerveSupportEquiv P).functor.preimage (homOfLE h)⟩
    · rintro ⟨f⟩
      exact leOfHom ((nerveSupportEquiv P).functor.map f)

noncomputable section

/-- The inclusion of a locale into the sieves of its own nerve takes a
point of the order to its principal sieve. -/
def principalLocaleSieve (P : Type u) [PartialOrder P] (p : P) :
    LowerSet (SieveSupport (nerve P)) :=
  ⟨{x | nerveSieveSupportOrderIso P x ≤ p},
    fun _ _ h hx ↦ ((nerveSieveSupportOrderIso P).monotone h).trans hx⟩

/-- The reflector takes the join of all objects in the input sieve. -/
def localeSieveJoin (P : Type u) [CompleteLattice P]
    (a : LowerSet (SieveSupport (nerve P))) : P :=
  sSup (nerveSieveSupportOrderIso P '' (a : Set (SieveSupport (nerve P))))

/-- Joining a sieve lands below a locale element exactly when the sieve lies in its principal sieve. -/
theorem localeSieveJoin_le_iff {P : Type u} [CompleteLattice P]
    (a : LowerSet (SieveSupport (nerve P))) (p : P) :
    localeSieveJoin P a ≤ p ↔ a ≤ principalLocaleSieve P p := by
  simp only [localeSieveJoin, sSup_le_iff, Set.forall_mem_image]
  rfl

private theorem image_lowerSet_inter {P : Type u} [PartialOrder P]
    (a b : LowerSet (SieveSupport (nerve P))) :
    nerveSieveSupportOrderIso P '' (↑(a ⊓ b) : Set (SieveSupport (nerve P))) =
      (nerveSieveSupportOrderIso P '' (a : Set (SieveSupport (nerve P)))) ∩
        (nerveSieveSupportOrderIso P '' (b : Set (SieveSupport (nerve P)))) := by
  exact Set.image_inter (nerveSieveSupportOrderIso P).injective

private theorem localeSieveJoin_inf {P : Type u} [Order.Frame P]
    (a b : LowerSet (SieveSupport (nerve P))) :
    localeSieveJoin P (a ⊓ b) = localeSieveJoin P a ⊓ localeSieveJoin P b := by
  let e := nerveSieveSupportOrderIso P
  let A := e '' (a : Set (SieveSupport (nerve P)))
  let B := e '' (b : Set (SieveSupport (nerve P)))
  change sSup (e '' (↑(a ⊓ b) : Set (SieveSupport (nerve P)))) = sSup A ⊓ sSup B
  rw [image_lowerSet_inter]
  apply le_antisymm
  · exact le_inf (sSup_le_sSup Set.inter_subset_left) (sSup_le_sSup Set.inter_subset_right)
  · rw [sSup_inf_eq]
    apply iSup₂_le
    intro x hx
    rw [inf_sSup_eq]
    apply iSup₂_le
    intro y hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    refine le_sSup (Set.mem_inter ?_ ?_)
    · exact ⟨e.symm (e s ⊓ e t), a.lower' (by
        rw [← e.map_rel_iff, e.apply_symm_apply]
        exact inf_le_left) hs, e.apply_symm_apply _⟩
    · exact ⟨e.symm (e s ⊓ e t), b.lower' (by
        rw [← e.map_rel_iff, e.apply_symm_apply]
        exact inf_le_right) ht, e.apply_symm_apply _⟩

/-- Every locale is a left exact reflective target of the sieve category of
its own nerve, with the join and principal-sieve maps. -/
def localeSieveReflection (P : Type u) [Order.Frame P] :
    SieveReflection (nerve P) P where
  reflect := localeSieveJoin P
  inclusion := principalLocaleSieve P
  adj := localeSieveJoin_le_iff
  counit p := by
    apply le_antisymm
    · exact (localeSieveJoin_le_iff _ _).2 le_rfl
    · let e := nerveSieveSupportOrderIso P
      exact le_sSup ⟨e.symm p, (e.apply_symm_apply p).le, e.apply_symm_apply p⟩
  map_inf a b := by
    rw [localeSieveJoin_inf]
    exact SetLike.coe_injective (Set.ext fun _ ↦ le_inf_iff)

/-- The sieve-reflection specification is equivalent to being the nerve of a
locale up to categorical equivalence, as in HTT Corollary 6.4.2.6. -/
theorem isZeroTopos_iff_exists_locale {X : SSet.{u}} :
    IsZeroTopos X ↔ ∃ (P : Type u) (_ : PartialOrder P), IsLocale P ∧
      ∃ f : X ⟶ nerve P, categoricalEquivalences f := by
  constructor
  · rintro ⟨_, _, P, hP, ⟨R⟩, h⟩
    exact ⟨P, hP, R.isLocale, h⟩
  · rintro ⟨P, hP, hL, h⟩
    obtain ⟨F, hF⟩ := hL.exists_frame
    subst hP
    let : Order.Frame P := F
    exact ⟨nerve P, inferInstance, P, F.toPartialOrder, ⟨localeSieveReflection P⟩, h⟩

/-- The two directions of the sieve classification with a ranked localization
of the literal subterminal presheaves. The right adjoint has the prescribed
sieve support and both functors preserve filtered colimits at one rank. -/
theorem exists_ranked_sieveReflection_iff_exists_locale {X : SSet.{u}} :
    (∃ (C : SSet.{u}) (_ : C.Quasicategory) (P : Type u) (_ : PartialOrder P)
        (R : SieveReflection C P) (κ : Cardinal.{u})
        (i : nerve (ULift.{u + 1} P) ⟶ (SubterminalPresheaves C).toSSet),
      i ≫ presheaves.subterminalSupportMap C = nerveMap R.liftedInclusion.monotone.functor ∧
      IsQuasicategoryLeftAdjoint R.presheafReflector i ∧ SimplicialMap.IsFullyFaithful i ∧
      IsLeftExact R.presheafReflector ∧
      IsKappaContinuous R.presheafReflector κ ∧ IsKappaContinuous i κ ∧
      ∃ f : X ⟶ nerve P, categoricalEquivalences f) ↔
    ∃ (P : Type u) (_ : PartialOrder P), IsLocale P ∧
      ∃ f : X ⟶ nerve P, categoricalEquivalences f := by
  rw [← isZeroTopos_iff_exists_locale]
  constructor
  · rintro ⟨C, hC, P, hP, R, _, _, _, _, _, _, _, _, hX⟩
    exact ⟨C, hC, P, hP, ⟨R⟩, hX⟩
  · rintro ⟨C, hC, P, hP, ⟨R⟩, hX⟩
    obtain ⟨κ, i, hi, _, hAdj, hFull, hI, hL, _⟩ := R.exists_presheafReflection
    exact ⟨C, hC, P, hP, R, κ, i, hi, hAdj, hFull, R.presheafReflector_isLeftExact, hL, hI, hX⟩

/-- At a regular rank bounding the sieve order, the literal ambient category
of subterminal presheaves is accessible. -/
theorem presheaves.subterminalPresheaves_isKappaAccessible (C : SSet.{u})
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsKappaAccessibleQuasicategory.{u + 1, v, u} (SubterminalPresheaves C).toSSet κ :=
  isKappaAccessibleQuasicategory_of_smallPoset hκ hS
    (subterminalSupportMap_categoricalEquivalence C)

/-- The literal locale presentation uses the join reflector and the same
principal-sieve inclusion to form an accessible left exact localization. -/
theorem localePresheafLocalization_at_rank (P : Type u) [Order.Frame P]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hS : HasCardinalLT (InfinitySieve (nerve P)) κ) (hP : HasCardinalLT P κ) :
    let R := localeSieveReflection P
    ∃ i : nerve (ULift.{u + 1} P) ⟶ (SubterminalPresheaves (nerve P)).toSSet,
      i ≫ presheaves.subterminalSupportMap (nerve P) = nerveMap R.liftedInclusion.monotone.functor ∧
      IsQuasicategoryLeftAdjoint R.presheafReflector i ∧ SimplicialMap.IsFullyFaithful i ∧
      IsLeftExact R.presheafReflector ∧
      IsKappaAccessibleQuasicategory.{u + 1, v, u} (SubterminalPresheaves (nerve P)).toSSet κ ∧
      IsKappaContinuous i κ ∧ IsKappaContinuous R.presheafReflector κ ∧
      IsKappaContinuous (R.presheafReflector ≫ i) κ := by
  intro R
  obtain ⟨i, hi, _, hAdj, hFull, hI, hL, _⟩ := R.exists_presheafReflection_at_rank hκ hS hP
  exact ⟨i, hi, hAdj, hFull, R.presheafReflector_isLeftExact,
    presheaves.subterminalPresheaves_isKappaAccessible _ hκ hS, hI, hL, hL.comp hI⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 6.4.2.6.** A quasicategory in the ambient presheaf
universe is a 0-topos exactly when it is equivalent to the nerve of a locale
small in the site universe. The locale's nerve is raised to the ambient
universe by degreewise lifting. -/
theorem isLiteralZeroTopos_iff_exists_locale {X : SSet.{u + 1}} [X.Quasicategory] :
    IsLiteralZeroTopos X ↔ ∃ (P : Type u) (_ : PartialOrder P), IsLocale P ∧
      ∃ e : X ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve P), categoricalEquivalences e := by
  constructor
  · rintro ⟨C, _, L, i, hAdj, hFull, hL, _, _⟩
    obtain ⟨_, _, _, _, j, e, he, _, _⟩ :=
      presheaves.leftExactLocalization_fixedSieves hAdj hFull hL
    exact ⟨Set.range j, inferInstance, Order.Frame.isLocale _,
      e ≫ (EndpointChain.posetNerveULiftIso (Set.range j)).inv,
      categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _)⟩
  · rintro ⟨P, hP, hLocale, e₀, he₀⟩
    obtain ⟨frame, hFrame⟩ := hLocale.exists_frame
    subst hP
    let : Order.Frame P := frame
    let C := nerve P
    let R := localeSieveReflection P
    let e := e₀ ≫ (EndpointChain.posetNerveULiftIso P).hom
    have he : categoricalEquivalences e :=
      categoricalEquivalences.comp_mem _ _ he₀ (categoricalEquivalences.of_isIso _)
    have ht := trivialKanFibrations_of_categoricalEquivalences_nerve_poset e he
    obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations ht
    have hse : categoricalEquivalences s := categoricalEquivalences.of_postcomp s e he (by
      rw [hs]
      exact categoricalEquivalences.id_mem _)
    obtain ⟨κ, hκ, hSize⟩ :=
      HasCardinalLT.exists_regular_cardinal.{u} (InfinitySieve C ⊕ P)
    have hS : HasCardinalLT (InfinitySieve C) κ := hSize.of_injective _ Sum.inl_injective
    have hP := hSize.of_injective _ Sum.inr_injective
    obtain ⟨i, _, hAdj, hFull, hLeft, hAcc, _, _, hCont⟩ := localePresheafLocalization_at_rank P hκ hS hP
    let L := R.presheafReflector ≫ s
    let G := e ≫ i
    have hAdj' : IsQuasicategoryLeftAdjoint L G :=
      HigherToposTheory.isQuasicategoryLeftAdjoint_comp R.presheafReflector s i e hAdj
        (isQuasicategoryLeftAdjoint_section_trivial ht s hs)
    have hFull' : SimplicialMap.IsFullyFaithful G :=
      (SimplicialMap.precomp_geometricEquivalence_iff e i
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).1.2 hFull
    have hLeft' : IsLeftExact L := by
      rw [isLeftExact_iff_preservesFiniteLimitDiagrams
        (presheaves.subterminalPresheaves_admitsFiniteLimits C)] at hLeft ⊢
      intro K _ q hq
      have h := (isLimitDiagram_comp_iff_of_categoricalEquivalences hse _).2 (hLeft K q hq)
      simpa only [L, Category.assoc] using h
    have hEqual : L ≫ G = R.presheafReflector ≫ i := by
      dsimp only [L, G]
      rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp]
    exact ⟨C, inferInstance, L, G, hAdj', hFull', hLeft', ⟨κ, hAcc⟩,
      ⟨κ, (congrArg (fun f ↦ IsKappaContinuous f κ) hEqual).mpr hCont |>.of_indexSize⟩⟩

end

end HigherToposTheory
