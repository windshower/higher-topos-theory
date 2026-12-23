module

public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter7.SmallColimitsLeftExact

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheafLimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Left exact filtered colimits in localizations and topoi

This file formalizes
[HTT Definition 7.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787),
[HTT Example 7.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787), and
[HTT Example 7.3.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=788)
(April 9, 2017, printed pp. 769–770):

- **HTT Definition 7.3.4.2** (`IsPresentableWithLeftExactFilteredColimits`): combines
  `IsPresentableQuasicategory` (in the compact-generation form of HTT Proposition 5.4.2.2(3) on
  `origin/main`, pending `5.4.2.2 (3) ⇒ (1)`) with `FilteredColimitsAreLeftExact`, proves
  equivalence with `HasLeftExactFilteredColimits` under small colimits and finite limits, and
  proves invariance under categorical equivalences and simplicial universe lifts (assuming
  `AdmitsFiniteColimits C.op` pending Cor. 5.5.2.4).
- **HTT Example 7.3.4.6** (`LeftExactColimit.exists_localization`,
  `HasLeftExactFilteredColimits.of_leftExactLocalization`,
  `IsLocalizationFunctor.hasLeftExactFilteredColimits`): if `C` has finite limits and left exact
  filtered colimits and `L : C ⟶ D` is a left exact localization (left adjoint to a fully faithful
  functor `R : D ⟶ C`), then `D` (and the full vertex image of `R`) also has left exact filtered
  colimits (omitting presentability of `D` pending Prop. 5.5.4.15). For every shape `I` carrying a
  left exact colimit functor on `C`, every colimit functor `Fun(I, D) ⟶ D` is homotopic to the
  composite `Fun(I, D) →[R_*] Fun(I, C) →[colim] C →[L] D`.
- **HTT Example 7.3.4.7 (`0 ≤ n < ∞`)** (`IsNTopos.hasLeftExactFilteredColimits`,
  `IsNTopos.filteredColimitsAreLeftExact`): every `n`-topos for finite `n` has left exact filtered
  colimits (without asserting presentability of `X`), complementing PR `#1500` which handles
  `n = ∞` (`IsInfinityTopos`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder
  isEquivalenceCylinder_iff)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

namespace FunctorFilteredColimits

/-! ### Private helpers on homotopies, universe lifts, and functor-category limits -/

section Helpers

private theorem exists_finiteLimitDiagram {C K : SSet.{u}} [C.Quasicategory] [K.Finite]
    (hC : AdmitsFiniteColimits C.op) (d : K ⟶ C) :
    ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K d
  exact ⟨(simplicialOvercategoryVertexEquiv d c).val,
    (simplicialOvercategoryVertexEquiv d c).property,
    (isInfinityLimit_iff_isLimitDiagram d c).1 hc⟩

private theorem admitsFiniteLimits_functor (S C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) : AdmitsFiniteColimits ((ihom S).obj C).op := by
  let : ((ihom S).obj C).Quasicategory := functorSimplicialSet_quasicategory S C
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨c, hc, hlim, -⟩ := exists_pointwiseLimitDiagram p
    (fun s ↦ exists_finiteLimitDiagram hC (p ≫ evalAtVertex s C))
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

private theorem isFiniteLimitDiagram_functor_iff {S C K : SSet.{u}} [C.Quasicategory]
    [K.Finite] (hC : AdmitsFiniteColimits C.op) (q : simplicialLeftCone K ⟶ (ihom S).obj C) :
    IsLimitDiagram q ↔ ∀ s : S _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex s C) :=
  isLimitDiagram_functor_iff q fun s ↦
    exists_finiteLimitDiagram (K := K) hC ((simplicialLeftConeDiagram.app K ≫ q) ≫ evalAtVertex s C)

private theorem isColimitDiagram_of_pointwise {K S C : SSet.{u}} [C.Quasicategory]
    {q : simplicialRightCone K ⟶ (ihom S).obj C}
    (hq : ∀ s : S _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex s C)) : IsColimitDiagram q :=
  (isColimitDiagram_functorSimplicialSet_iff q fun s ↦
    ⟨q ≫ evalAtVertex s C, (Category.assoc _ _ _).symm, hq s⟩).2 hq

private theorem isLeftExact_of_categoricalEquivalences {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e) : IsLeftExact e := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isCategoricalEquivalence
    Cardinal.isRegular_aleph0
    (.of_categoricalEquivalences _ ((SSet.categoricalEquivalences_op_iff e).2 he)))

private theorem isLeftExact_of_areHomotopic {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) (hf : IsLeftExact f) : IsLeftExact g := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  unfold IsLeftExact at hf ⊢
  rw [isKappaLeftExact_iff_op] at hf ⊢
  exact hf.of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h.op)

private theorem isLeftExact_ihom_map_of_rightAdjoint {I C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hD : AdmitsFiniteColimits D.op) : IsLeftExact ((ihom I).map R) := by
  let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
  let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory I C
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteLimits_functor I D hD) _).2 fun K _ q hq ↦ ?_
  refine isLimitDiagram_functor_of_pointwise _ fun i ↦ ?_
  rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
  exact hAdj.isLimitDiagram_comp _ ((isFiniteLimitDiagram_functor_iff hD q).1 hq i)

private theorem uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv {A C : SSet.{u}} (F : A ⟶ C) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C F)) =
      fst A (Δ[0] : SSet.{u}) ≫ F := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F Δ[0]

private theorem uncurry_yonedaEquiv_symm_vertex {A C : SSet.{u}} (x : ((ihom A).obj C) _⦋0⦌) :
    uncurry (SSet.yonedaEquiv.symm x) =
      fst A (Δ[0] : SSet.{u}) ≫ (functionSpaceVertexEquiv A C).symm x := by
  have h := uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv ((functionSpaceVertexEquiv A C).symm x)
  rwa [Equiv.apply_symm_apply] at h

private def transposeFamily {I T C : SSet.{u}} (f : T ⟶ (ihom I).obj C) :
    I ⟶ (ihom T).obj C :=
  curry ((β_ T I).hom ≫ uncurry f)

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_twice {I T C : SSet.{u}} (f : T ⟶ (ihom I).obj C) :
    transposeFamily (transposeFamily f) = f := by
  apply uncurry_injective
  rw [transposeFamily, uncurry_curry, transposeFamily, uncurry_curry, ← Category.assoc,
    SymmetricCategory.symmetry, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_apply {I T C : SSet.{u}} (f : T ⟶ (ihom I).obj C) (x : T _⦋0⦌) :
    transposeFamily f ≫ evalAtVertex x C = (functionSpaceVertexEquiv I C).symm (f.app (op ⦋0⦌) x) := by
  apply (functionSpaceVertexEquiv I C).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  have h1 : uncurry (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x)) =
      (I ◁ SSet.yonedaEquiv.symm x) ≫ uncurry f := by
    rw [← uncurry_natural_left, SSet.yonedaEquiv_symm_comp]
  rw [uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, h1, comp_evalAtVertex,
    transposeFamily, uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
      CartesianMonoidalCategory.whiskerLeft_snd, lift_fst]
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_pre {I J T C : SSet.{u}} (i : I ⟶ J) (f : J ⟶ (ihom T).obj C) :
    transposeFamily (i ≫ f) = transposeFamily f ≫ (pre i).app C := by
  apply uncurry_injective
  rw [transposeFamily, uncurry_curry, uncurry_pre_app, transposeFamily, uncurry_curry,
    uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem isomorphic_colimitConeApex_of_same_base {I C : SSet.{u}} [C.Quasicategory]
    {q r : simplicialRightCone I ⟶ C} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (hb : simplicialRightConeDiagram.app I ≫ q = simplicialRightConeDiagram.app I ≫ r) :
    Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
      SSet.HomotopyCategory.mk (colimitConeApex r)) := by
  let b := simplicialRightConeDiagram.app I ≫ r
  let e := simplicialUndercategoryVertexEquiv b
  let x := e.symm ⟨q, hb⟩
  let y := e.symm ⟨r, rfl⟩
  have hx : IsInfinityColimit b x := (isInfinityColimit_iff_isColimitDiagram b x).2
    (by simpa [x, e] using hq)
  have hy : IsInfinityColimit b y := (isInfinityColimit_iff_isColimitDiagram b y).2
    (by simpa [y, e] using hr)
  obtain ⟨hx'⟩ := ((isInfinityColimit_iff_isHInitial b x).1 hx).isInitial_homotopyCategory
  obtain ⟨hy'⟩ := ((isInfinityColimit_iff_isHInitial b y).1 hy).isInitial_homotopyCategory
  let p := simplicialUndercategoryProjection b
  have happ (w : (simplicialUndercategory b) _⦋0⦌) :
      p.app (op ⦋0⦌) w = colimitConeApex (e w).val := by
    have h := (SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm w) p).symm
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫ p) =
      SSet.yonedaEquiv (simplicialJoinInr I Δ[0] ≫ (simplicialUndercategoryVertexEquiv b w).val)
    rw [simplicialUndercategoryProjection_homEquiv, simplicialUndercategoryVertexEquiv_apply_val]
    rfl
  have hxApex : p.app (op ⦋0⦌) x = colimitConeApex q := by simp [happ, x, e]
  have hyApex : p.app (op ⦋0⦌) y = colimitConeApex r := by simp [happ, y, e]
  let hIso := (SSet.mapHomotopyCategory p).mapIso (hx'.uniqueUpToIso hy')
  exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hxApex.symm) ≪≫ hIso ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk hyApex)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem diagramVertexEquiv_eq {I C : SSet.{u}} (x : ((ihom I).obj C) _⦋0⦌) :
    (functionSpaceVertexEquiv I C).symm x = functorSimplicialSetVertexEquiv I C x := by
  apply (functorSimplicialSetVertexEquiv I C).symm.injective
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_apex_transpose {K C T : SSet.{u}} [C.Quasicategory]
    {s : functorSimplicialSet K C ⟶ (colimitDiagrams K C : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K C = 𝟙 _)
    (q : simplicialRightCone K ⟶ (ihom T).obj C)
    (hq : ∀ x : T _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex x C)) :
    AreHomotopic ((functionSpaceVertexEquiv T C).symm (colimitConeApex q))
      (transposeFamily (simplicialRightConeDiagram.app K ≫ q) ≫ colimitFunctorFromSection s) := by
  let p := simplicialRightConeDiagram.app K ≫ q
  let t : T ⟶ (ihom K).obj C := transposeFamily p
  let g : T ⟶ (ihom (simplicialRightCone K)).obj C := t ≫ s ≫ (colimitDiagrams K C).ι
  let r : simplicialRightCone K ⟶ (ihom T).obj C := transposeFamily g
  let : ((ihom T).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hr : IsColimitDiagram r := by
    refine isColimitDiagram_of_pointwise fun x ↦ ?_
    dsimp only [r]
    rw [transposeFamily_apply, diagramVertexEquiv_eq]
    exact (mem_colimitDiagrams_vertex _).1 ((t ≫ s).app (op ⦋0⦌) x).property
  have hb : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ r := by
    have hg : g ≫ (pre (simplicialRightConeDiagram.app K)).app C = t := by
      dsimp only [g]
      rw [Category.assoc, Category.assoc]
      change t ≫ s ≫ (colimitDiagrams K C).ι ≫
        (pre (simplicialJoinInl K (Δ[0] : SSet.{u}))).app C = t
      rw [← colimitDiagramRestriction_eq, hs]
      exact Category.comp_id t
    have h := transposeFamily_pre (simplicialRightConeDiagram.app K) r
    dsimp only [r] at h ⊢
    rw [transposeFamily_twice, hg] at h
    have h' := congrArg (fun f ↦ transposeFamily f) h
    dsimp only [t] at h'
    rw [transposeFamily_twice, transposeFamily_twice] at h'
    exact h'.symm
  have hrApex : (functionSpaceVertexEquiv T C).symm (colimitConeApex r) =
      t ≫ colimitFunctorFromSection s := by
    rw [colimitConeApex_eq_app_coneApex, ← transposeFamily_apply, transposeFamily_twice,
      colimitFunctor_eq_apex]
    simp only [g, Category.assoc]
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base (isColimitDiagram_of_pointwise hq) hr hb
  change AreHomotopic _ (t ≫ colimitFunctorFromSection s)
  rw [← hrApex, AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact ⟨e⟩

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_isEquivalenceCylinder {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (hH : IsEquivalenceCylinder H)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) : AreHomotopic f g := by
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  have hIso : SSet.functionSpaceIsoClass (ι₀ ≫ H) = SSet.functionSpaceIsoClass (ι₁ ≫ H) :=
    functionSpaceIsoClass_eq_of_cylinder H fun t ↦
      (isIso_homMk_iff_nonempty_invStruct _).1 ((isEquivalenceCylinder_iff H).1 hH t)
  rw [h₀, h₁] at hIso
  exact (areHomotopic_iff_functionSpaceIsoClass_eq f g).2 hIso

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_ihom_map_of_isEquivalenceCylinder {I A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (hH : IsEquivalenceCylinder H)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) :
    AreHomotopic ((ihom I).map f) ((ihom I).map g) := by
  let : ((ihom I).obj B).Quasicategory := functorSimplicialSet_quasicategory I B
  let H' : ((ihom I).obj A) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom I).obj B :=
    curry ((α_ I ((ihom I).obj A) Δ[1]).inv ≫ (uncurry (𝟙 ((ihom I).obj A)) ▷ Δ[1]) ≫ H)
  have h₀' : ι₀ ≫ H' = (ihom I).map f := by
    apply uncurry_injective
    dsimp only [H']
    rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((ihom I).map f),
      uncurry_natural_right, ← h₀, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  have h₁' : ι₁ ≫ H' = (ihom I).map g := by
    apply uncurry_injective
    dsimp only [H']
    rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((ihom I).map g),
      uncurry_natural_right, ← h₁, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  have hH' : IsEquivalenceCylinder H' := by
    refine (isEquivalenceCylinder_iff H').2 fun x ↦ ?_
    let F : I ⟶ A := (functionSpaceVertexEquiv I A).symm x
    have hEdge : uncurry (SSet.yonedaEquiv.symm (cylinderEdge H' x)) = (F ▷ Δ[1]) ≫ H := by
      have hcy : SSet.yonedaEquiv.symm (cylinderEdge H' x) =
          lift (SSet.const x) (𝟙 Δ[1]) ≫ H' := by
        rw [cylinderEdge, Equiv.symm_apply_apply]
      dsimp only [H'] at hcy ⊢
      rw [hcy, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      congr 1
    have hCyl : IsEquivalenceCylinder ((F ▷ Δ[1]) ≫ H) := by
      refine (isEquivalenceCylinder_iff _).2 fun i ↦ ?_
      have heq : cylinderEdge ((F ▷ Δ[1]) ≫ H) i = cylinderEdge H (F.app (op ⦋0⦌) i) := by
        rw [cylinderEdge, cylinderEdge, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
      rw [heq]
      exact (isEquivalenceCylinder_iff H).1 hH (F.app (op ⦋0⦌) i)
    have hCyl' : IsEquivalenceCylinder (uncurry (SSet.yonedaEquiv.symm (cylinderEdge H' x))) :=
      hEdge.symm ▸ hCyl
    rw [IsEquivalenceCylinder, MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply] at hCyl'
    exact hCyl'
  exact areHomotopic_of_isEquivalenceCylinder H' hH' h₀' h₁'

private theorem isKappaRightExact_aleph0_lift {A B : SSet.{u}} {f : A ⟶ B}
    (hf : IsKappaRightExact f Cardinal.aleph0.{u}) :
    IsKappaRightExact f Cardinal.aleph0.{max u w} := by
  refine ⟨hf.1, hf.2.1, Cardinal.isRegular_aleph0, fun E p hp hE ↦ ?_⟩
  have h1 : IsKappaFiltered E Cardinal.aleph0.{u} := by
    have h := (isKappaFiltered_lift_iff.{u, u, max u w} E Cardinal.aleph0.{u}).1
    rw [Cardinal.lift_aleph0] at h
    exact h hE
  have h2 := hf.2.2.2 p hp h1
  have h3 := (isKappaFiltered_lift_iff.{u, u, max u w} (pullback f p) Cardinal.aleph0.{u}).2 h2
  rwa [Cardinal.lift_aleph0] at h3

private theorem isLeftExact_uliftFunctor_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : IsLeftExact f) : IsLeftExact ((SSet.uliftFunctor.{w, u}).map f) := by
  change IsKappaLeftExact f Cardinal.aleph0.{u} at hf
  change IsKappaLeftExact ((SSet.uliftFunctor.{w, u}).map f) Cardinal.aleph0.{max u w}
  rw [isKappaLeftExact_iff_op] at hf ⊢
  rw [isKappaRightExact_iff_shared]
  exact (LeanFormalizations.Quasicategories.isKappaRightExact_ulift_iff.{u, w, max u w}
    (opFunctor.map f) Cardinal.aleph0.{max u w}).2
    ((isKappaRightExact_iff_shared _ _).1 (isKappaRightExact_aleph0_lift.{u, w} hf))

set_option backward.isDefEq.respectTransparency false in
private theorem uliftExp_evalAtVertex {I C : SSet.{u}} (x : I _⦋0⦌) :
    simplicialULiftExpComparison.{u, w} I C ≫
        evalAtVertex (ULift.up.{w} x : ((SSet.uliftFunctor.{w, u}).obj I) _⦋0⦌)
          ((SSet.uliftFunctor.{w, u}).obj C) =
      (SSet.uliftFunctor.{w, u}).map (evalAtVertex x C) := by
  let F := SSet.uliftFunctor.{w, u}
  rw [comp_evalAtVertex, simplicialULiftExpComparison, uncurry_curry]
  rw [← Category.id_comp (evalAtVertex x C), comp_evalAtVertex, uncurry_id_eq_ev, Functor.map_comp]
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono (Functor.OplaxMonoidal.δ F I ((ihom I).obj C))).1
  rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  · simp only [Category.assoc, lift_snd]
    exact (F.map_id _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem uliftExp_vertex {I C : SSet.{u}} (v : ((ihom I).obj C) _⦋0⦌) :
    functorSimplicialSetVertexEquiv ((SSet.uliftFunctor.{w, u}).obj I)
        ((SSet.uliftFunctor.{w, u}).obj C)
        ((simplicialULiftExpComparison.{u, w} I C).app (op ⦋0⦌)
          (ULift.up.{w} v : ((SSet.uliftFunctor.{w, u}).obj ((ihom I).obj C)) _⦋0⦌)) =
      (SSet.uliftFunctor.{w, u}).map (functorSimplicialSetVertexEquiv I C v) := by
  let F := SSet.uliftFunctor.{w, u}
  rw [← diagramVertexEquiv_eq, ← diagramVertexEquiv_eq]
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  have hL : uncurry (SSet.yonedaEquiv.symm
      ((simplicialULiftExpComparison.{u, w} I C).app (op ⦋0⦌)
        (ULift.up.{w} v : (F.obj ((ihom I).obj C)) _⦋0⦌))) =
      (F.obj I ◁ SSet.yonedaEquiv.symm (ULift.up.{w} v : (F.obj ((ihom I).obj C)) _⦋0⦌)) ≫
        uncurry (simplicialULiftExpComparison.{u, w} I C) := by
    rw [← uncurry_natural_left, SSet.yonedaEquiv_symm_comp]
  have hy : SSet.yonedaEquiv.symm (ULift.up.{w} v : (F.obj ((ihom I).obj C)) _⦋0⦌) =
      (uliftStdIso.{u, w} ⦋0⦌).inv ≫ F.map (SSet.yonedaEquiv.symm v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    apply ULift.ext
    change v = ((SSet.yonedaEquiv.symm v).app (op ⦋0⦌)
      (SSet.yonedaEquiv (uliftStdIso.{u, w} ⦋0⦌).inv).down)
    have h0 : (SSet.yonedaEquiv (uliftStdIso.{u, w} ⦋0⦌).inv).down =
        stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [h0]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv v).symm
  rw [hL, uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, simplicialULiftExpComparison,
    uncurry_curry, hy, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hμ : (F.obj I ◁ F.map (SSet.yonedaEquiv.symm v)) ≫
        Functor.LaxMonoidal.μ F I ((ihom I).obj C) =
      Functor.LaxMonoidal.μ F I Δ[0] ≫ F.map (I ◁ SSet.yonedaEquiv.symm v) :=
    Functor.LaxMonoidal.μ_natural_right F I (SSet.yonedaEquiv.symm v)
  change (F.obj I ◁ (uliftStdIso.{u, w} ⦋0⦌).inv) ≫
      (F.obj I ◁ F.map (SSet.yonedaEquiv.symm v)) ≫
      Functor.LaxMonoidal.μ F I ((ihom I).obj C) ≫ F.map ((ihom.ev I).app C) = _
  rw [← Category.assoc (F.obj I ◁ F.map (SSet.yonedaEquiv.symm v)), hμ, Category.assoc,
    ← Functor.map_comp, ← uncurry_eq, uncurry_yonedaEquiv_symm_vertex, Functor.map_comp,
    ← Category.assoc, ← Category.assoc,
    Category.assoc (F.obj I ◁ (uliftStdIso.{u, w} ⦋0⦌).inv), Functor.Monoidal.μ_fst]
  rw [whiskerLeft_fst]

set_option backward.isDefEq.respectTransparency false in
private theorem pre_comp_app {A B D C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    (pre g).app C ≫ (pre f).app C = (pre (f ≫ g)).app C := by
  apply uncurry_injective
  rw [uncurry_pre_app, ← Category.id_comp ((pre g).app C), uncurry_pre_app,
    ← Category.id_comp ((pre (f ≫ g)).app C), uncurry_pre_app,
    ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]

set_option backward.isDefEq.respectTransparency false in
private theorem pre_id_app {A C : SSet.{u}} :
    (pre (𝟙 A)).app C = 𝟙 ((ihom A).obj C) := by
  apply uncurry_injective
  rw [← Category.id_comp ((pre (𝟙 A)).app C), uncurry_pre_app,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem pre_evalAtVertex {A B C : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (pre f).app C ≫ evalAtVertex x C = evalAtVertex (f.app (op ⦋0⦌) x) C := by
  rw [comp_evalAtVertex, ← Category.id_comp (evalAtVertex (f.app (op ⦋0⦌) x) C),
    comp_evalAtVertex, ← Category.id_comp ((pre f).app C), uncurry_pre_app, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst]
    rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem pre_vertex {I J C : SSet.{u}} (f : I ⟶ J) (v : ((ihom J).obj C) _⦋0⦌) :
    functorSimplicialSetVertexEquiv I C (((pre f).app C).app (op ⦋0⦌) v) =
      f ≫ functorSimplicialSetVertexEquiv J C v := by
  rw [← diagramVertexEquiv_eq, ← diagramVertexEquiv_eq]
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv J C).surjective v
  rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem range_le_colimitDiagrams_of_vertices {K I C : SSet.{u}}
    (gamma : K ⟶ (ihom (simplicialRightCone I)).obj C)
    (h : ∀ v : K _⦋0⦌, IsColimitDiagram
      (functorSimplicialSetVertexEquiv (simplicialRightCone I) C (gamma.app (op ⦋0⦌) v))) :
    Subcomplex.range gamma ≤ colimitDiagrams I C := by
  rintro ⟨d⟩ _ ⟨y, rfl⟩
  change gamma.app (op d) y ∈ (colimitDiagrams I C).obj (op d)
  rw [mem_colimitDiagrams]
  intro vertex
  have hnat := (ConcreteCategory.congr_hom (gamma.naturality vertex.op) y).symm
  change ((ihom (simplicialRightCone I)).obj C).map vertex.op (gamma.app (op d) y) =
    gamma.app (op ⦋0⦌) (K.map vertex.op y) at hnat
  change IsColimitDiagram (functorSimplicialSetVertexEquiv (simplicialRightCone I) C
    (((ihom (simplicialRightCone I)).obj C).map vertex.op (gamma.app (op d) y)))
  rw [hnat]
  exact h (K.map vertex.op y)

set_option backward.isDefEq.respectTransparency false in
private def LeftExactColimit.of_shapeIso {I J C : SSet.{u}} [C.Quasicategory]
    (e : J ≅ I) (M : LeftExactColimit J C) : LeftExactColimit I C := by
  let eCone : simplicialRightCone J ≅ simplicialRightCone I :=
    simplicialRightConeFunctor.mapIso e
  let preI : (ihom I).obj C ≅ (ihom J).obj C :=
    { hom := (pre e.hom).app C
      inv := (pre e.inv).app C
      hom_inv_id := (pre_comp_app e.inv e.hom).trans (by rw [e.inv_hom_id, pre_id_app])
      inv_hom_id := (pre_comp_app e.hom e.inv).trans (by rw [e.hom_inv_id, pre_id_app]) }
  let c : (ihom J).obj C ⟶ (ihom (simplicialRightCone J)).obj C :=
    M.chooseCone ≫ (colimitDiagrams J C).ι
  let gamma : (ihom I).obj C ⟶ (ihom (simplicialRightCone I)).obj C :=
    preI.hom ≫ c ≫ (pre eCone.inv).app C
  have hbase : gamma ≫ (pre (simplicialRightConeDiagram.app I)).app C = 𝟙 _ := by
    have hdiag : simplicialRightConeDiagram.app I ≫ eCone.inv =
        e.inv ≫ simplicialRightConeDiagram.app J :=
      (simplicialRightConeDiagram.naturality e.inv).symm
    have hpre : (pre eCone.inv).app C ≫ (pre (simplicialRightConeDiagram.app I)).app C =
        (pre (simplicialRightConeDiagram.app J)).app C ≫ preI.inv := by
      rw [pre_comp_app, hdiag, ← pre_comp_app]
    have hM : M.chooseCone ≫ (colimitDiagrams J C).ι ≫
        (pre (simplicialRightConeDiagram.app J)).app C = 𝟙 ((ihom J).obj C) := by
      change M.chooseCone ≫ (colimitDiagrams J C).ι ≫
        (pre (simplicialJoinInl J (Δ[0] : SSet.{u}))).app C = 𝟙 (functorSimplicialSet J C)
      rw [← colimitDiagramRestriction_eq]
      exact M.restrict_chooseCone
    calc
      gamma ≫ (pre (simplicialRightConeDiagram.app I)).app C
          = preI.hom ≫ (M.chooseCone ≫ (colimitDiagrams J C).ι ≫
              (pre (simplicialRightConeDiagram.app J)).app C) ≫ preI.inv := by
            simp only [gamma, c, Category.assoc, hpre]
      _ = 𝟙 _ := by rw [hM, Category.id_comp, preI.hom_inv_id]
  have hcolim : Subcomplex.range gamma ≤ colimitDiagrams I C := by
    refine range_le_colimitDiagrams_of_vertices gamma fun v ↦ ?_
    have hga : gamma.app (op ⦋0⦌) v =
        ((pre eCone.inv).app C).app (op ⦋0⦌) (c.app (op ⦋0⦌) (preI.hom.app (op ⦋0⦌) v)) := by
      simp only [gamma, NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hga, pre_vertex eCone.inv]
    exact (isColimitDiagram_iff_of_iso e.symm _).1
      ((mem_colimitDiagrams_vertex _).1 ((M.chooseCone.app (op ⦋0⦌) (preI.hom.app (op ⦋0⦌) v)).property))
  let choice := Subcomplex.lift gamma hcolim
  have hapex : colimitFunctorFromSection choice = preI.hom ≫ colimitFunctorFromSection M.chooseCone := by
    rw [colimitFunctor_eq_apex, ← Category.assoc]
    change (choice ≫ (colimitDiagrams I C).ι) ≫ evalAtVertex (coneApex I) C = _
    rw [Subcomplex.lift_ι]
    have hpt : eCone.inv.app (op ⦋0⦌) (coneApex I) = coneApex J := by
      have h : simplicialRightConePoint.app I ≫ simplicialRightConeFunctor.map e.inv =
          simplicialRightConePoint.app J :=
        (simplicialRightConePoint.naturality e.inv).symm.trans (Category.id_comp _)
      exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone J ↦
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
    rw [show gamma ≫ evalAtVertex (coneApex I) C =
        preI.hom ≫ c ≫ (pre eCone.inv).app C ≫ evalAtVertex (coneApex I) C by
        simp only [gamma, Category.assoc], pre_evalAtVertex, hpt, colimitFunctor_eq_apex]
    simp only [c, Category.assoc]
  refine ⟨choice, ?_, ?_⟩
  · rw [colimitDiagramRestriction_eq, ← Category.assoc, Subcomplex.lift_ι]
    exact hbase
  · rw [hapex]
    let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory I C
    let : ((ihom J).obj C).Quasicategory := functorSimplicialSet_quasicategory J C
    have : IsIso preI.hom := ⟨preI.inv, preI.hom_inv_id, preI.inv_hom_id⟩
    exact (isLeftExact_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso preI.hom)).comp M.leftExact

set_option backward.isDefEq.respectTransparency false in
private def LeftExactColimit.ulift {J C : SSet.{u}} [C.Quasicategory]
    (M : LeftExactColimit J C) :
    LeftExactColimit ((SSet.uliftFunctor.{w, u}).obj J) ((SSet.uliftFunctor.{w, u}).obj C) := by
  let F := SSet.uliftFunctor.{w, u}
  let : (F.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : ((ihom J).obj C).Quasicategory := functorSimplicialSet_quasicategory J C
  let : (F.obj ((ihom J).obj C)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (F.obj J)).obj (F.obj C)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : IsIso (simplicialULiftExpComparison.{u, w} J C) := isIso_simplicialULiftExpComparison J C
  let : IsIso (simplicialULiftExpComparison.{u, w} (simplicialRightCone J) C) :=
    isIso_simplicialULiftExpComparison _ C
  let eJ : F.obj ((ihom J).obj C) ≅ (ihom (F.obj J)).obj (F.obj C) :=
    asIso (simplicialULiftExpComparison.{u, w} J C)
  let eC : F.obj ((ihom (simplicialRightCone J)).obj C) ≅
      (ihom (F.obj (simplicialRightCone J))).obj (F.obj C) :=
    asIso (simplicialULiftExpComparison.{u, w} (simplicialRightCone J) C)
  let uIso : F.obj (simplicialRightCone J) ≅ simplicialRightCone (F.obj J) :=
    uliftJoinStdIso.{u, w} J ⦋0⦌
  let c : (ihom J).obj C ⟶ (ihom (simplicialRightCone J)).obj C :=
    M.chooseCone ≫ (colimitDiagrams J C).ι
  let gamma : (ihom (F.obj J)).obj (F.obj C) ⟶
      (ihom (simplicialRightCone (F.obj J))).obj (F.obj C) :=
    eJ.inv ≫ F.map c ≫ eC.hom ≫ (pre uIso.inv).app (F.obj C)
  have hbase : gamma ≫ (pre (simplicialRightConeDiagram.app (F.obj J))).app (F.obj C) = 𝟙 _ := by
    have hdiag : simplicialRightConeDiagram.app (F.obj J) ≫ uIso.inv =
        F.map (simplicialRightConeDiagram.app J) := by
      have h := uliftJoinStdIso_inl.{u, w} J ⦋0⦌
      change F.map (simplicialRightConeDiagram.app J) ≫ uIso.hom =
        simplicialRightConeDiagram.app (F.obj J) at h
      rw [← h, Category.assoc, uIso.hom_inv_id, Category.comp_id]
    have hpre1 : (pre uIso.inv).app (F.obj C) ≫
        (pre (simplicialRightConeDiagram.app (F.obj J))).app (F.obj C) =
        (pre (F.map (simplicialRightConeDiagram.app J))).app (F.obj C) := by
      rw [pre_comp_app, hdiag]
    have hpre2 : eC.hom ≫ (pre (F.map (simplicialRightConeDiagram.app J))).app (F.obj C) =
        F.map ((pre (simplicialRightConeDiagram.app J)).app C) ≫ eJ.hom :=
      (simplicialULiftExpComparison_pre.{u, w} (simplicialRightConeDiagram.app J) C).symm
    have hM : c ≫ (pre (simplicialRightConeDiagram.app J)).app C = 𝟙 ((ihom J).obj C) := by
      change (M.chooseCone ≫ (colimitDiagrams J C).ι) ≫
        (pre (simplicialJoinInl J (Δ[0] : SSet.{u}))).app C = 𝟙 (functorSimplicialSet J C)
      rw [Category.assoc, ← colimitDiagramRestriction_eq]
      exact M.restrict_chooseCone
    calc
      gamma ≫ (pre (simplicialRightConeDiagram.app (F.obj J))).app (F.obj C)
          = eJ.inv ≫ F.map c ≫ F.map ((pre (simplicialRightConeDiagram.app J)).app C) ≫ eJ.hom := by
            simp only [gamma, Category.assoc, hpre1, hpre2]
      _ = eJ.inv ≫ F.map (c ≫ (pre (simplicialRightConeDiagram.app J)).app C) ≫ eJ.hom := by
            rw [← Category.assoc (F.map c), ← Functor.map_comp]
      _ = 𝟙 _ := by rw [hM, F.map_id, Category.id_comp, eJ.inv_hom_id]
  have hcolim : Subcomplex.range gamma ≤ colimitDiagrams (F.obj J) (F.obj C) := by
    refine range_le_colimitDiagrams_of_vertices gamma fun v ↦ ?_
    let w₀ : ((ihom J).obj C) _⦋0⦌ := (eJ.inv.app (op ⦋0⦌) v).down
    have hga : gamma.app (op ⦋0⦌) v =
        ((pre uIso.inv).app (F.obj C)).app (op ⦋0⦌)
          ((simplicialULiftExpComparison.{u, w} (simplicialRightCone J) C).app (op ⦋0⦌)
            (ULift.up.{w} (c.app (op ⦋0⦌) w₀) :
              (F.obj ((ihom (simplicialRightCone J)).obj C)) _⦋0⦌)) := by
      simp only [gamma, eC, asIso_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
      rfl
    rw [hga, pre_vertex uIso.inv, uliftExp_vertex]
    exact (IndAmbient.isColimitDiagram_liftCone_iff.{u, w} _).2
      ((mem_colimitDiagrams_vertex _).1 (M.chooseCone.app (op ⦋0⦌) w₀).property)
  let choice := Subcomplex.lift gamma hcolim
  have hapex : colimitFunctorFromSection choice =
      eJ.inv ≫ F.map (colimitFunctorFromSection M.chooseCone) := by
    rw [colimitFunctor_eq_apex, ← Category.assoc]
    change (choice ≫ (colimitDiagrams (F.obj J) (F.obj C)).ι) ≫
      evalAtVertex (coneApex (F.obj J)) (F.obj C) = _
    rw [Subcomplex.lift_ι]
    have hpt : uIso.inv.app (op ⦋0⦌) (coneApex (F.obj J)) =
        (ULift.up.{w} (coneApex J) : (F.obj (simplicialRightCone J)) _⦋0⦌) := by
      have h := IndAmbient.liftCone_point.{u, w} (𝟙 (simplicialRightCone J))
      have h1 : IndAmbient.liftCone.{u, w} (𝟙 (simplicialRightCone J)) = uIso.inv := by
        change uIso.inv ≫ F.map (𝟙 (simplicialRightCone J)) = uIso.inv
        rw [F.map_id, Category.comp_id]
      have h2 : simplicialJoinInr J (Δ[0] : SSet.{u}) ≫ 𝟙 (simplicialRightCone J) =
          simplicialJoinInr J Δ[0] := Category.comp_id _
      rw [h1, h2] at h
      have h' := congrArg (fun f : (Δ[0] : SSet.{max u w}) ⟶ F.obj (simplicialRightCone J) ↦
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
      change uIso.inv.app (op ⦋0⦌) (coneApex (F.obj J)) =
        (F.map (simplicialJoinInr J Δ[0])).app (op ⦋0⦌)
          ((uliftStdIso.{u, w} ⦋0⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) at h'
      have h0 : ((uliftStdIso.{u, w} ⦋0⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).down =
          stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      rw [h']
      exact congrArg (fun a ↦ (ULift.up.{w} ((simplicialJoinInr J Δ[0]).app (op ⦋0⦌) a) :
        (F.obj (simplicialRightCone J)) _⦋0⦌)) h0
    have hM : c ≫ evalAtVertex (coneApex J) C = colimitFunctorFromSection M.chooseCone := by
      rw [colimitFunctor_eq_apex]
      simp only [c, Category.assoc]
    calc
      gamma ≫ evalAtVertex (coneApex (F.obj J)) (F.obj C)
          = eJ.inv ≫ F.map c ≫ eC.hom ≫
              evalAtVertex (ULift.up.{w} (coneApex J) : (F.obj (simplicialRightCone J)) _⦋0⦌)
                (F.obj C) := by
            simp only [gamma, Category.assoc, pre_evalAtVertex, hpt]
      _ = eJ.inv ≫ F.map c ≫ F.map (evalAtVertex (coneApex J) C) := by
            rw [show eC.hom ≫
                evalAtVertex (ULift.up.{w} (coneApex J) : (F.obj (simplicialRightCone J)) _⦋0⦌)
                  (F.obj C) = F.map (evalAtVertex (coneApex J) C) from
              uliftExp_evalAtVertex (coneApex J)]
      _ = eJ.inv ≫ F.map (colimitFunctorFromSection M.chooseCone) := by
            rw [← Functor.map_comp, hM]
  refine ⟨choice, ?_, ?_⟩
  · rw [colimitDiagramRestriction_eq, ← Category.assoc, Subcomplex.lift_ι]
    exact hbase
  · rw [hapex]
    exact (isLeftExact_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso eJ.inv)).comp (isLeftExact_uliftFunctor_map M.leftExact)

private theorem small_shrink {K : SSet.{max u v w}} [hK : FunctorToTypes.Small.{u} K] :
    ∃ _ : FunctorToTypes.Small.{max u v} K,
      FunctorToTypes.Small.{u} (FunctorToTypes.shrink.{max u v} K) := by
  have h : FunctorToTypes.Small.{max u v} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{max u v}.symm)
  exact ⟨h, fun d ↦ small_of_injective
    (((IndAmbient.shrinkLiftIso.{max u v, w} K).app d).toEquiv.injective.comp ULift.up_injective)⟩

private theorem admitsFiniteColimits_uliftFunctor {C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C) :
    AdmitsFiniteColimits ((SSet.uliftFunctor.{w, v}).obj C) := by
  intro K hK p
  let : ((SSet.uliftFunctor.{w, v}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : FunctorToTypes.Small.{v} K := fun _ ↦ inferInstance
  let J : SSet.{v} := FunctorToTypes.shrink.{v} K
  let e := IndAmbient.shrinkLiftIso.{v, w} K
  have hJ : J.Finite := by
    rw [← isKappaSmall_aleph0_iff.{v, 0}, ← isKappaSmall_ulift_iff.{v, w}]
    exact ((isKappaSmall_aleph0_iff K).2 hK).of_mono e.hom
  let ff := fullyFaithfulSSetULift.{v, w}
  obtain ⟨c, hc, hcolim⟩ := hC J (ff.preimage (e.hom ≫ p))
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{v, w} c, ?_,
    (isColimitDiagram_iff_of_iso e.symm _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{v, w} c).2 hcolim)⟩
  have h : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{v, w} c = e.hom ≫ p :=
    (IndAmbient.liftCone_diagram.{v, w} c).trans
      ((congrArg (SSet.uliftFunctor.{w, v}).map hc).trans (ff.map_preimage _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ IndAmbient.liftCone.{v, w} c)
      (simplicialRightConeDiagram.naturality e.inv).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h).trans (e.inv_hom_id_assoc p))))

private theorem admitsFiniteColimits_op_of_leftExactLocalization {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op) : AdmitsFiniteColimits D.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim⟩ := hAdj.exists_isLimitDiagram_of_leftExact hR hL p
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K _)
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

end Helpers

/-! ### Section 1: HTT Definition 7.3.4.2 and basic invariance -/

/-- **HTT Definition 7.3.4.2** (April 9, 2017, printed p. 769).
A presentable ∞-category `C` (at smallness universe `u`, HTT Definition 5.5.0.1) whose colimit
functors over every `u`-small filtered indexing ∞-category `I` all preserve finite limits. -/
@[expose] def IsPresentableWithLeftExactFilteredColimits (C : SSet.{v}) : Prop :=
  IsPresentableQuasicategory.{u, v} C ∧ FilteredColimitsAreLeftExact.{v, u} C

/-- Any presentable ∞-category satisfying HTT Definition 7.3.4.2 has a chosen left exact colimit
functor for every small filtered indexing ∞-category. -/
theorem IsPresentableWithLeftExactFilteredColimits.hasLeftExactFilteredColimits {C : SSet.{v}}
    [C.Quasicategory] (h : IsPresentableWithLeftExactFilteredColimits.{u, v} C) :
    HasLeftExactFilteredColimits.{v, u} C :=
  hasLeftExactFilteredColimits_of_admitsSmallColimits h.1.2 h.2

/-- In a quasicategory with small colimits and finite limits, the universal condition of HTT
Definition 7.3.4.2 (`FilteredColimitsAreLeftExact`) is equivalent to the existential condition
(`HasLeftExactFilteredColimits`). -/
theorem filteredColimitsAreLeftExact_iff_hasLeftExactFilteredColimits {C : SSet.{v}}
    [C.Quasicategory] (hColim : AdmitsSmallColimits.{u, v} C) (hLim : AdmitsFiniteColimits C.op) :
    FilteredColimitsAreLeftExact.{v, u} C ↔ HasLeftExactFilteredColimits.{v, u} C :=
  ⟨hasLeftExactFilteredColimits_of_admitsSmallColimits hColim,
    fun h ↦ h.filteredColimitsAreLeftExact hLim⟩

/-- Enlarging the ambient simplicial universe at a fixed smallness universe preserves
`HasLeftExactFilteredColimits`. -/
theorem HasLeftExactFilteredColimits.ulift {C : SSet.{max u v}} [C.Quasicategory]
    (h : HasLeftExactFilteredColimits.{max u v, u} C) :
    HasLeftExactFilteredColimits.{max u v w, u} ((SSet.uliftFunctor.{w, max u v}).obj C) := by
  intro I _ hI
  obtain ⟨_, _⟩ := small_shrink.{u, v, w} (K := I)
  let J : SSet.{max u v} := FunctorToTypes.shrink.{max u v} I
  let e := IndAmbient.shrinkLiftIso.{max u v, w} I
  have hJ : IsFiltered J := by
    have h1 := (isKappaFiltered_iff_of_iso e Cardinal.aleph0.{max u v w}).2 hI
    rw [isKappaFiltered_iff_shared,
      LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{max u v, w},
      ← isKappaFiltered_iff_shared] at h1
    have h2 := (isKappaFiltered_lift_iff.{max u v, max u v, max u v w} J
      Cardinal.aleph0.{max u v}).1
    rw [Cardinal.lift_aleph0] at h2
    exact h2 h1
  obtain ⟨M⟩ := h J hJ
  let : ((SSet.uliftFunctor.{w, max u v}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  exact ⟨(LeftExactColimit.ulift.{max u v, w} M).of_shapeIso e⟩

/-- Enlarging the ambient simplicial universe at a fixed smallness universe preserves
`FilteredColimitsAreLeftExact` (under small colimits and finite limits). -/
theorem FilteredColimitsAreLeftExact.ulift {C : SSet.{max u v}} [C.Quasicategory]
    (hColim : AdmitsSmallColimits.{u, max u v} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{max u v, u} C) :
    FilteredColimitsAreLeftExact.{max u v w, u} ((SSet.uliftFunctor.{w, max u v}).obj C) := by
  let : C.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{w, max u v}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  exact ((hasLeftExactFilteredColimits_of_admitsSmallColimits hColim h).ulift.{u, v, w}).filteredColimitsAreLeftExact
    (admitsFiniteColimits_uliftFunctor.{max u v, w} hLim)

/-- One-step simplicial universe lift preserves `IsPresentableWithLeftExactFilteredColimits`
(in the presence of finite limits). -/
theorem IsPresentableWithLeftExactFilteredColimits.ulift {C : SSet.{max u v}} [C.Quasicategory]
    (hLim : AdmitsFiniteColimits C.op)
    (h : IsPresentableWithLeftExactFilteredColimits.{u, max u v} C) :
    IsPresentableWithLeftExactFilteredColimits.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) :=
  ⟨(IsPresentableQuasicategory.ulift_iff.{u, v} C).2 h.1,
    h.2.ulift.{u, v, max u v + 1} h.1.2 hLim⟩

/-! ### Section 2: HTT Example 7.3.4.6 (Left exact localizations) -/

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 7.3.4.6, homotopy comparison on a fixed shape.**
Given a localization `L ⊣ R` (`R` fully faithful) and a left exact colimit functor on `C` of shape
`I`, every colimit functor `Fun(I, D) ⟶ D` is homotopic to the composite
`Fun(I, D) →[R_*] Fun(I, C) →[colim] C →[L] D`. -/
theorem areHomotopic_colimitFunctor_localization {I C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (M : LeftExactColimit I C)
    {s : functorSimplicialSet I D ⟶ (colimitDiagrams I D : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction I D = 𝟙 _) :
    AreHomotopic (colimitFunctorFromSection s)
      ((ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
  let g : (ihom I).obj D ⟶ (ihom (simplicialRightCone I)).obj D :=
    (ihom I).map R ≫ M.chooseCone ≫ (colimitDiagrams I C).ι ≫
      (ihom (simplicialRightCone I)).map L
  let r : simplicialRightCone I ⟶ (ihom ((ihom I).obj D)).obj D := transposeFamily g
  have hr (x : ((ihom I).obj D) _⦋0⦌) : IsColimitDiagram (r ≫ evalAtVertex x D) := by
    have hPost : r ≫ evalAtVertex x D =
        (functorSimplicialSetVertexEquiv (simplicialRightCone I) C
          ((M.chooseCone.app (op ⦋0⦌) (((ihom I).map R).app (op ⦋0⦌) x)).val)) ≫ L := by
      dsimp only [r, g]
      rw [transposeFamily_apply, diagramVertexEquiv_eq]
      change functorSimplicialSetVertexEquiv (simplicialRightCone I) D
        (((ihom (simplicialRightCone I)).map L).app (op ⦋0⦌)
          ((M.chooseCone.app (op ⦋0⦌) (((ihom I).map R).app (op ⦋0⦌) x)).val)) = _
      rw [← diagramVertexEquiv_eq, ← diagramVertexEquiv_eq]
      obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv (simplicialRightCone I) C).surjective
        ((M.chooseCone.app (op ⦋0⦌) (((ihom I).map R).app (op ⦋0⦌) x)).val)
      rw [← hF, functionSpaceVertexEquiv_post, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hPost]
    exact hAdj.isColimitDiagram_comp _
      ((mem_colimitDiagrams_vertex _).1 (M.chooseCone.app (op ⦋0⦌) _).property)
  have hbase : transposeFamily (simplicialRightConeDiagram.app I ≫ r) = (ihom I).map (R ≫ L) := by
    rw [transposeFamily_pre, transposeFamily_twice]
    dsimp only [g]
    have hnat : (ihom (simplicialRightCone I)).map L ≫
        (pre (simplicialRightConeDiagram.app I)).app D =
        (pre (simplicialRightConeDiagram.app I)).app C ≫ (ihom I).map L :=
      ((pre (simplicialRightConeDiagram.app I)).naturality L).symm
    have hM : M.chooseCone ≫ (colimitDiagrams I C).ι ≫
        (pre (simplicialRightConeDiagram.app I)).app C = 𝟙 ((ihom I).obj C) := by
      change M.chooseCone ≫ (colimitDiagrams I C).ι ≫
        (pre (simplicialJoinInl I (Δ[0] : SSet.{u}))).app C = 𝟙 (functorSimplicialSet I C)
      rw [← colimitDiagramRestriction_eq]
      exact M.restrict_chooseCone
    calc
      ((ihom I).map R ≫ M.chooseCone ≫ (colimitDiagrams I C).ι ≫
          (ihom (simplicialRightCone I)).map L) ≫
        (pre (simplicialRightConeDiagram.app I)).app D
          = (ihom I).map R ≫ (M.chooseCone ≫ (colimitDiagrams I C).ι ≫
              (pre (simplicialRightConeDiagram.app I)).app C) ≫ (ihom I).map L := by
            simp only [Category.assoc, hnat]
      _ = (ihom I).map (R ≫ L) := by
            rw [hM, Category.id_comp, Functor.map_comp]
  have hapex : (functionSpaceVertexEquiv _ D).symm (colimitConeApex r) =
      (ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L := by
    rw [colimitConeApex_eq_app_coneApex, ← transposeFamily_apply, transposeFamily_twice]
    dsimp only [g]
    rw [Category.assoc, Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex,
      ← Category.assoc ((colimitDiagrams I C).ι), ← Category.assoc M.chooseCone,
      ← colimitFunctor_eq_apex M.chooseCone]
  have h1 := areHomotopic_apex_transpose hs r hr
  rw [hapex, hbase] at h1
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hCyl : IsEquivalenceCylinder η.opCounit.h := by
    have h := η.isEquivalenceCylinder_whisker_opCounit hη hR (𝟙 D)
    simpa only [MonoidalCategory.id_whiskerRight, Category.id_comp] using h
  have hRL : AreHomotopic ((ihom I).map (R ≫ L)) (𝟙 ((ihom I).obj D)) := by
    have h := areHomotopic_ihom_map_of_isEquivalenceCylinder (I := I) η.opCounit.h hCyl
      η.opCounit.h₀ η.opCounit.h₁
    rwa [CategoryTheory.Functor.map_id] at h
  have h2 : AreHomotopic ((ihom I).map (R ≫ L) ≫ colimitFunctorFromSection s)
      (colimitFunctorFromSection s) := by
    simpa only [Category.id_comp] using hRL.comp_right (colimitFunctorFromSection s)
  exact (h1.trans h2).symm

/-- **HTT Example 7.3.4.6, shape-local form.**
If `C` has finite limits and a left exact colimit functor `M` of shape `I`, and `L ⊣ R` is a left
exact localization (`R` fully faithful, `L` left exact), then `D` has a left exact colimit functor
of shape `I`, homotopic to `Fun(I, D) →[R_*] Fun(I, C) →[colim] C →[L] D`. -/
theorem LeftExactColimit.exists_localization {I C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) (hL : IsLeftExact L)
    (hC : AdmitsFiniteColimits C.op) (M : LeftExactColimit I C) :
    ∃ N : LeftExactColimit I D,
      AreHomotopic (colimitFunctorFromSection N.chooseCone)
        ((ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L) := by
  have hColimD : ∀ d : I ⟶ D, ∃ q : simplicialJoin I (Δ[0] : SSet.{u}) ⟶ D,
      simplicialJoinInl I Δ[0] ≫ q = d ∧ IsColimitDiagram q :=
    IsLocalizationFunctor.hasColimitsOfShape ⟨R, hAdj, hR⟩ M.exists_isColimitDiagram
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits hColimD
  have hHom := areHomotopic_colimitFunctor_localization hAdj hR M hs
  have hD : AdmitsFiniteColimits D.op :=
    admitsFiniteColimits_op_of_leftExactLocalization hAdj hR hL hC
  let : (functorSimplicialSet I D).Quasicategory := functorSimplicialSet_quasicategory I D
  have hComp : IsLeftExact ((ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L) :=
    (isLeftExact_ihom_map_of_rightAdjoint hAdj hD).comp (M.leftExact.comp hL)
  exact ⟨⟨s, hs, isLeftExact_of_areHomotopic hHom.symm hComp⟩, hHom⟩

/-- **HTT Example 7.3.4.6.** If `C` has finite limits and left exact filtered colimits, and
`L : C ⟶ D` is a left exact localization (left adjoint to a fully faithful functor `R : D ⟶ C`),
then `D` also satisfies `HasLeftExactFilteredColimits`. -/
theorem HasLeftExactFilteredColimits.of_leftExactLocalization {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op)
    (h : HasLeftExactFilteredColimits.{u, v} C) : HasLeftExactFilteredColimits.{u, v} D := by
  intro I _ hI
  obtain ⟨M⟩ := h I hI
  obtain ⟨N, -⟩ := M.exists_localization hAdj hR hL hC
  exact ⟨N⟩

/-- **HTT Example 7.3.4.6** phrased with `FilteredColimitsAreLeftExact`. -/
theorem FilteredColimitsAreLeftExact.of_leftExactLocalization {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hColim : AdmitsSmallColimits.{v, u} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{u, v} C) : FilteredColimitsAreLeftExact.{u, v} D :=
  ((hasLeftExactFilteredColimits_of_admitsSmallColimits hColim h).of_leftExactLocalization
    hAdj hR hL hLim).filteredColimitsAreLeftExact
    (admitsFiniteColimits_op_of_leftExactLocalization hAdj hR hL hLim)

/-- **HTT Example 7.3.4.6** phrased directly with the Book's `IsLocalizationFunctor` predicate. -/
theorem IsLocalizationFunctor.hasLeftExactFilteredColimits {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D}
    (hLoc : IsLocalizationFunctor L) (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op)
    (h : HasLeftExactFilteredColimits.{u, v} C) : HasLeftExactFilteredColimits.{u, v} D := by
  obtain ⟨R, hAdj, hR⟩ := hLoc
  exact h.of_leftExactLocalization hAdj hR hL hC

/-- **HTT Example 7.3.4.6** for `IsLocalizationFunctor` and `FilteredColimitsAreLeftExact`. -/
theorem IsLocalizationFunctor.filteredColimitsAreLeftExact {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D}
    (hLoc : IsLocalizationFunctor L) (hL : IsLeftExact L)
    (hColim : AdmitsSmallColimits.{v, u} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{u, v} C) : FilteredColimitsAreLeftExact.{u, v} D := by
  obtain ⟨R, hAdj, hR⟩ := hLoc
  exact h.of_leftExactLocalization hAdj hR hL hColim hLim

/-- **Categorical equivalence invariance** of `HasLeftExactFilteredColimits` (in the presence of
finite limits). -/
theorem HasLeftExactFilteredColimits.of_categoricalEquivalences {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : AdmitsFiniteColimits C.op) (h : HasLeftExactFilteredColimits.{u, v} C) :
    HasLeftExactFilteredColimits.{u, v} D := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩
  have hAdj : IsQuasicategoryLeftAdjoint e s :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂)
  have hff : SimplicialMap.IsFullyFaithful s :=
    ((SimplicialMap.isGeometricEquivalence_iff s).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences s hs)).1
  exact h.of_leftExactLocalization hAdj hff (isLeftExact_of_categoricalEquivalences he) hC

/-- **HTT Example 7.3.4.6, vertex-image subcategory form.**
For a left exact localization `L ⊣ R`, the full subcategory `fullVertexImage R ⊆ C` spanned by the
image of `R` (categorically equivalent to both `D` and the essential image of `R`) also satisfies
`HasLeftExactFilteredColimits`. -/
theorem HasLeftExactFilteredColimits.fullVertexImage_of_leftExactLocalization {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op)
    (h : HasLeftExactFilteredColimits.{u, v} C) :
    HasLeftExactFilteredColimits.{u, v} (fullVertexImage R : SSet.{u}) := by
  have hD := admitsFiniteColimits_op_of_leftExactLocalization hAdj hR hL hC
  have he : categoricalEquivalences (toFullVertexImage R) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff R).2 hR).categoricalEquivalences
  exact (h.of_leftExactLocalization hAdj hR hL hC).of_categoricalEquivalences he hD

/-- **Categorical equivalence invariance** of `FilteredColimitsAreLeftExact` (under finite limits
and small colimits). -/
theorem FilteredColimitsAreLeftExact.of_categoricalEquivalences {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e)
    (hColim : AdmitsSmallColimits.{v, u} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{u, v} C) : FilteredColimitsAreLeftExact.{u, v} D := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩
  have hAdj : IsQuasicategoryLeftAdjoint e s :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂)
  have hff : SimplicialMap.IsFullyFaithful s :=
    ((SimplicialMap.isGeometricEquivalence_iff s).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences s hs)).1
  exact h.of_leftExactLocalization hAdj hff (isLeftExact_of_categoricalEquivalences he) hColim hLim

/-- **HTT Example 7.3.4.6, vertex-image subcategory form** for `FilteredColimitsAreLeftExact`. -/
theorem FilteredColimitsAreLeftExact.fullVertexImage_of_leftExactLocalization {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hColim : AdmitsSmallColimits.{v, u} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{u, v} C) :
    FilteredColimitsAreLeftExact.{u, v} (fullVertexImage R : SSet.{u}) := by
  have hDColim : AdmitsSmallColimits.{v, u} D := fun {_} _ d ↦
    IsLocalizationFunctor.hasColimitsOfShape ⟨R, hAdj, hR⟩ (fun p ↦ hColim p) d
  have hDLim := admitsFiniteColimits_op_of_leftExactLocalization hAdj hR hL hLim
  have he : categoricalEquivalences (toFullVertexImage R) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff R).2 hR).categoricalEquivalences
  exact (h.of_leftExactLocalization hAdj hR hL hColim hLim).of_categoricalEquivalences he
    hDColim hDLim

/-- **Categorical equivalence invariance** of HTT Definition 7.3.4.2
(`IsPresentableWithLeftExactFilteredColimits`) in the presence of finite limits. -/
theorem IsPresentableWithLeftExactFilteredColimits.of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e)
    (hLim : AdmitsFiniteColimits C.op)
    (h : IsPresentableWithLeftExactFilteredColimits.{u, v} C) :
    IsPresentableWithLeftExactFilteredColimits.{u, v} D :=
  ⟨h.1.of_categoricalEquivalences he, h.2.of_categoricalEquivalences he h.1.2 hLim⟩

end FunctorFilteredColimits

/-! ### Section 3: HTT Example 7.3.4.7 (Finite `n`-topoi, `0 ≤ n < ∞`) -/

open FunctorFilteredColimits

private theorem hasLeftExactFilteredColimits_presheaves_local (C : SSet.{u}) :
    HasLeftExactFilteredColimits.{max (u + 1) v, u} (PresheafAmbient.presheaves.{u, v} C) := by
  have hPrinted : HasLeftExactFilteredColimits.{u + 1, u} (printedPresheaves C) :=
    hasLeftExactFilteredColimits_functorCategory _ spaces.{u}
      admitsFiniteColimits_op_spaces hasLeftExactFilteredColimits_spaces
  exact hPrinted.ulift.{u, u + 1, v}

/-- **HTT Example 7.3.4.7 (`0 ≤ n < ∞`).** Filtered colimits in an `n`-topos are left exact
(`HasLeftExactFilteredColimits`). -/
theorem IsNTopos.hasLeftExactFilteredColimits {n : ℕ} {X : SSet.{max (u + 1) v}}
    (hX : IsNTopos.{u, v} n X) : HasLeftExactFilteredColimits.{max (u + 1) v, u} X := by
  obtain ⟨C, _, L, R, hAdj, hR, hL, _⟩ := hX
  have : X.Quasicategory := hL.2.1
  have hP := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C
  have hTruncColim :
      HasLeftExactFilteredColimits.{max (u + 1) v, u}
        (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C) : SSet.{max (u + 1) v}) :=
    hasLeftExactFilteredColimits_truncatedObjects hP
      (hasLeftExactFilteredColimits_presheaves_local C) ((n : ℤ) - 1)
  exact hTruncColim.of_leftExactLocalization hAdj hR hL
    (admitsFiniteColimits_op_truncatedObjects hP ((n : ℤ) - 1))

/-- **HTT Example 7.3.4.7 (`0 ≤ n < ∞`, HTT Definition 7.3.4.2 form).** Every small filtered
colimit functor `Fun(I, X) ⟶ X` in an `n`-topos is left exact. -/
theorem IsNTopos.filteredColimitsAreLeftExact {n : ℕ} {X : SSet.{max (u + 1) v}}
    (hX : IsNTopos.{u, v} n X) : FilteredColimitsAreLeftExact.{max (u + 1) v, u} X :=
  have := hX.quasicategory
  hX.hasLeftExactFilteredColimits.filteredColimitsAreLeftExact hX.admitsFiniteColimits_op

end

end HigherToposTheory
