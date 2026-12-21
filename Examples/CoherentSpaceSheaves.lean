module

import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.SpacesLimitExistence
import Mathlib.Topology.DiscreteQuotient

/-!
# Examples and Negative Controls for Coherent-Space Sheaves (HTT 7.3.3.1, 7.3.5.1, 7.3.5.2)

Concrete witnesses and counterexamples exercising
`HigherToposTheory/Chapter7/CoherentSpaceSheaves.lean`:

1. **Positive witness on the coherent space `Bool` (discrete topology) with values in `Δ[0]`**:
   - `Bool` is compact, quasi-separated, and prespectral (`[CompactSpace Bool]
     [QuasiSeparatedSpace Bool] [PrespectralSpace Bool]`).
   - `Δ[0]` is a quasicategory admitting all small limits (`∀ K d, ∃ c, IsInfinityLimit d c`).
   - Instantiates `IsSheaf`, `IsCompactOpenSheaf`,
     `isPointwiseRightKanExtension_of_compactOpenCover` (HTT Lemma `7.3.5.1` on the nontrivial
     two-element compact-open cover `W = {{true}, {false}}`),
     `isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf`,
     `trivialKanFibrations_coherentSheafRestriction`,
     `categoricalEquivalences_coherentSheafRestriction`,
     `isFullyFaithful_coherentSheafRestriction_comp_ι`, and
     `mem_essImage_coherentSheafRestriction_iff` (HTT Theorem `7.3.5.2`).
2. **Negative control 1 (failure of condition (1): `F₀(∅)` not final)**:
   - On `X = Bool` with target quasicategory `C = nerve (Discrete Bool)`, the constant presheaf
     at `Discrete.mk true` fails `IsCompactOpenSheaf` because `Discrete.mk true` is not final in
     `nerve (Discrete Bool)` (there is no morphism from `Discrete.mk false` to `Discrete.mk true`).
3. **Negative control 2 (condition (1) holds, condition (2) fails)**:
   - On `X = Bool` with target quasicategory `C = nerve (Fin 2)` (where `1 : Fin 2` is final),
     the contravariant presheaf sending `⊥, {true}, {false} ↦ 1` and `⊤ ↦ 0` satisfies
     condition (1) (`F₀(∅) = 1` is final) yet fails condition (2) on the disjoint union
     `{true} ⊔ {false} = ⊤`, because the square `0 → 1, 1 → 1` is not a pullback square in
     `nerve (Fin 2)`. Hence condition (2) is genuinely essential.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.PointwiseKanExtension (rightCommaLink)
open scoped Simplicial Classical

namespace HigherToposTheory.Examples.CoherentSpaceSheaves

noncomputable section

/-- Discrete `Bool` is prespectral (every open subset of a finite discrete space is compact). -/
private instance : PrespectralSpace Bool where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun a U ha hU ↦ ?_
    exact ⟨{a}, ⟨isOpen_discrete _, isCompact_singleton⟩, Set.mem_singleton a,
      Set.singleton_subset_iff.mpr ha⟩

/-- The compact open `{true}` in discrete `Bool`. -/
private def openTrue : CompactOpen Bool :=
  ⟨⟨{true}, isOpen_discrete _⟩, isCompact_singleton⟩

/-- The compact open `{false}` in discrete `Bool`. -/
private def openFalse : CompactOpen Bool :=
  ⟨⟨{false}, isOpen_discrete _⟩, isCompact_singleton⟩

/-- The nontrivial two-element compact-open cover `W = {{true}, {false}}` of `Bool`. -/
private def boolCover : Set (CompactOpen Bool) := {openTrue, openFalse}

private theorem boolCover_union :
    (⋃ w ∈ boolCover, (w.1 : Set Bool)) = Set.univ := by
  ext b
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  cases b
  · exact ⟨openFalse, Or.inr rfl, rfl⟩
  · exact ⟨openTrue, Or.inl rfl, rfl⟩

/-- Every vertex of `Δ[0]` is final. -/
private theorem isFinal_stdZero (z : (Δ[0] : SSet.{0}) _⦋0⦌) :
    IsFinal (Δ[0] : SSet.{0}) z := by
  intro n f _
  exact ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- `Δ[0]` admits all small limits: every overcategory over a diagram `d : K ⟶ Δ[0]` is
isomorphic to `Δ[0]` (terminal), so its unique vertex is final. -/
private theorem stdZero_hasSmallLimits (K : SSet.{0}) (d : K ⟶ (Δ[0] : SSet.{0})) :
    ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c := by
  have hTerm : IsTerminal (simplicialOvercategory d) :=
    IsTerminal.ofUniqueHom
      (fun T ↦ (simplicialOvercategoryHomEquiv d T).symm
        ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
      (fun T m ↦ (simplicialOvercategoryHomEquiv d T).injective
        (Subtype.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  let e : simplicialOvercategory d ≅ (Δ[0] : SSet.{0}) :=
    hTerm.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  let c : (simplicialOvercategory d) _⦋0⦌ := e.inv.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine ⟨c, ?_⟩
  have hFin0 : IsFinal (Δ[0] : SSet.{0}) (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    isFinal_stdZero _
  exact hFin0.map_iso e.symm

/-- Every diagram into `Δ[0]` is a limit diagram. -/
private theorem isLimitDiagram_stdZero {K : SSet.{0}} (c : simplicialLeftCone K ⟶ (Δ[0] : SSet.{0})) :
    IsLimitDiagram c := by
  let b : K ⟶ (Δ[0] : SSet.{0}) := simplicialJoinInr Δ[0] K ≫ c
  obtain ⟨v, hv⟩ := stdZero_hasSmallLimits K b
  have hvEq : (simplicialOvercategoryVertexEquiv b v).val = c :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hvEq]
  exact (isInfinityLimit_iff_isLimitDiagram b v).1 hv

/-! ### 1. Positive Witnesses for HTT 7.3.3.1, 7.3.5.1, and 7.3.5.2 -/

/-- The unique presheaf on `Bool` with values in `Δ[0]` is a sheaf (`HTT 7.3.3.1`). -/
example : IsSheaf (SSet.stdSimplex.isTerminalObj₀.from (nerve (Opens Bool)ᵒᵖ)) :=
  fun _ _ _ ↦ isLimitDiagram_stdZero _

/-- Its restriction to `CompactOpen Bool` satisfies `IsCompactOpenSheaf` and is a pointwise right
Kan extension from the two-element cover `W = {{true}, {false}}` (`HTT Lemma 7.3.5.1`). -/
example :
    let F₀ := SSet.stdSimplex.isTerminalObj₀.from (nerve (CompactOpen Bool)ᵒᵖ)
    let U₁ : CompactOpen Bool → Prop := fun V ↦ ∃ w ∈ boolCover, V ≤ w
    IsPointwiseRightKanExtension (posetObjProp U₁)
      ((fullSubcategory (nerve (CompactOpen Bool)ᵒᵖ) (posetObjProp U₁)).ι ≫ F₀) F₀ := by
  intro F₀
  have hF₀ : IsCompactOpenSheaf F₀ :=
    ⟨isFinal_stdZero _, fun _ _ ↦ isLimitDiagram_stdZero _⟩
  exact isPointwiseRightKanExtension_of_compactOpenCover F₀ hF₀ boolCover boolCover_union

/-- Full instantiation of **HTT Theorem 7.3.5.2** on `X = Bool` and `C = Δ[0]`:
trivial Kan fibration, categorical equivalence, full faithfulness, and essential image. -/
example :
    trivialKanFibrations (coherentSheafRestriction Bool (Δ[0] : SSet.{0})) ∧
    SSet.categoricalEquivalences (coherentSheafRestriction Bool (Δ[0] : SSet.{0})) ∧
    SimplicialMap.IsFullyFaithful
      ((sheavesOfSpace Bool (Δ[0] : SSet.{0})).ι ≫
        (pre (compactOpensInclusion Bool)).app (Δ[0] : SSet.{0})) :=
  ⟨trivialKanFibrations_coherentSheafRestriction Bool Δ[0] (fun _ d ↦ stdZero_hasSmallLimits _ d),
   categoricalEquivalences_coherentSheafRestriction Bool Δ[0] (fun _ d ↦ stdZero_hasSmallLimits _ d),
   isFullyFaithful_coherentSheafRestriction_comp_ι Bool Δ[0] (fun _ d ↦ stdZero_hasSmallLimits _ d)⟩

example :
    (SSet.mapHomotopyCategory
        ((sheavesOfSpace Bool (Δ[0] : SSet.{0})).ι ≫
          (pre (compactOpensInclusion Bool)).app (Δ[0] : SSet.{0}))).essImage
      (HomotopyCategory.mk
        (functionSpaceVertexEquiv (nerve (CompactOpen Bool)ᵒᵖ) (Δ[0] : SSet.{0})
          (SSet.stdSimplex.isTerminalObj₀.from (nerve (CompactOpen Bool)ᵒᵖ)))) := by
  rw [mem_essImage_coherentSheafRestriction_iff Bool Δ[0] (fun _ d ↦ stdZero_hasSmallLimits _ d)]
  exact ⟨isFinal_stdZero _, fun _ _ ↦ isLimitDiagram_stdZero _⟩

/-! ### 2. Negative Control 1: Failure of Condition (1) (`F₀(∅)` not final) -/

/-- Constant presheaf on `CompactOpen Bool` taking value `Discrete.mk true` in `nerve (Discrete Bool)`. -/
private def constTrueCompact :
    nerve (CompactOpen Bool)ᵒᵖ ⟶ nerve (Discrete Bool) :=
  nerveMap ((Functor.const _).obj (Discrete.mk true))

/-- In `nerve (Discrete Bool)`, `Discrete.mk true` is NOT final because there is no 1-simplex
from `Discrete.mk false` to `Discrete.mk true`. Hence `constTrueCompact` fails
`IsCompactOpenSheaf` (condition (1) fails). -/
example : ¬ IsCompactOpenSheaf constTrueCompact := by
  intro h
  have hFin : IsFinal (nerve (Discrete Bool)) (nerveVertex (Discrete.mk true)) := h.isFinal_empty
  obtain ⟨edge, h1, h0⟩ := hFin.exists_hom (nerveVertex (Discrete.mk false))
  have hsrc : edge.obj 0 = Discrete.mk false :=
    congrArg (fun c : ComposableArrows (Discrete Bool) 0 ↦ c.obj 0) h1
  have htgt : edge.obj 1 = Discrete.mk true :=
    congrArg (fun c : ComposableArrows (Discrete Bool) 0 ↦ c.obj 0) h0
  have hHom : Discrete.mk false ⟶ Discrete.mk true :=
    eqToHom hsrc.symm ≫ edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom htgt
  exact Bool.false_ne_true (Discrete.eq_of_hom hHom)

/-! ### 3. Negative Control 2: Condition (1) Holds, Condition (2) Fails -/

/-- Contravariant functor `(CompactOpen Bool)ᵒᵖ ⥤ Fin 2` sending `⊤ ↦ 0` and every proper
compact open (`⊥`, `{true}`, `{false}`) to `1`. -/
private def nonPullbackFunctor : (CompactOpen Bool)ᵒᵖ ⥤ Fin 2 where
  obj U := if U.unop = ⊤ then (0 : Fin 2) else (1 : Fin 2)
  map {U V} f := homOfLE (by
    have hle : V.unop ≤ U.unop := leOfHom f.unop
    by_cases hU : U.unop = ⊤
    · simp [hU]
    · have hV : V.unop ≠ ⊤ := fun hVt ↦ hU (top_unique (hVt ▸ hle))
      simp [hU, hV])
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Nerve of `nonPullbackFunctor`: satisfies condition (1) (`F₀(⊥) = 1` is final in `nerve (Fin 2)`),
yet fails condition (2) on `{true} ⊔ {false} = ⊤` (`0 → 1, 1 → 1` is not a pullback square). -/
private def nonPullbackPresheaf : nerve (CompactOpen Bool)ᵒᵖ ⟶ nerve (Fin 2) :=
  nerveMap nonPullbackFunctor

/-- Condition (1) DOES hold for `nonPullbackPresheaf`: `F₀(⊥) = 1` is final in `nerve (Fin 2)`. -/
example : IsFinal (nerve (Fin 2))
    (nonPullbackPresheaf.app (op ⦋0⦌) (posetOpVertex (⊥ : CompactOpen Bool))) := by
  have hBotNeTop : (⊥ : CompactOpen Bool) ≠ ⊤ := by
    intro h
    have : (true : Bool) ∈ ((⊥ : CompactOpen Bool).1 : Set Bool) := by rw [h]; trivial
    exact this
  have hEq : nonPullbackPresheaf.app (op ⦋0⦌) (posetOpVertex (⊥ : CompactOpen Bool)) =
      nerveEquiv.symm (1 : Fin 2) := by
    refine CategoryTheory.Functor.ext (fun _ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change (if (⊥ : CompactOpen Bool) = ⊤ then (0 : Fin 2) else 1) = 1
    simp [hBotNeTop]
  rw [hEq]
  exact (isFinal_nerve_iff_nonempty_isTerminal (1 : Fin 2)).2
    ⟨IsTerminal.ofUniqueHom (fun x ↦ homOfLE (Fin.le_last x)) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- Yet `nonPullbackPresheaf` FAILS `IsCompactOpenSheaf` because condition (2) fails on the
disjoint compact-open union `openTrue ⊔ openFalse = ⊤`. -/
example : ¬ IsCompactOpenSheaf nonPullbackPresheaf := by
  intro h
  have hPb := h.isPullback_union openTrue openFalse
  let Q : CompactOpen Bool → Prop := fun W ↦ W ≤ openTrue ∨ W ≤ openFalse
  have hLim : IsLimitDiagram (posetCone Q (openTrue ⊔ openFalse) ≫ nonPullbackPresheaf) :=
    (isLimitDiagram_posetCone_union_iff_isPullbackSquare Q nonPullbackPresheaf
      (w := openTrue ⊔ openFalse) (u := openTrue) (v := openFalse) (t := openTrue ⊓ openFalse)
      le_sup_left le_sup_right inf_le_left inf_le_right (fun _ h1 h2 ↦ le_inf h1 h2)
      (fun _ _ ↦ Iff.rfl)).2 hPb
  -- Let `K := nerve (posetSubBelow Q (openTrue ⊔ openFalse))ᵒᵖ` and `b` be the base of the cone:
  let K : SSet.{0} := nerve (posetSubBelow Q (openTrue ⊔ openFalse))ᵒᵖ
  let cone0 : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ nerve (Fin 2) :=
    posetCone Q (openTrue ⊔ openFalse) ≫ nonPullbackPresheaf
  let b : K ⟶ nerve (Fin 2) := simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ cone0
  -- The apex of `cone0` is `0 : Fin 2` (since `openTrue ⊔ openFalse = ⊤`):
  have hUnionTop : openTrue ⊔ openFalse = ⊤ := by
    apply CompactOpen.ext; apply Opens.ext; ext x; cases x <;> simp [openTrue, openFalse]
  have hApex0 : simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ cone0 = SSet.const (nerveVertex (0 : Fin 2)) := by
    rw [← Category.assoc, posetCone_inl, SSet.const_comp]
    congr 1
    refine CategoryTheory.Functor.ext (fun _ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change (if openTrue ⊔ openFalse = ⊤ then (0 : Fin 2) else 1) = 0
    simp [hUnionTop]
  -- Every object of `posetSubBelow Q (openTrue ⊔ openFalse)` is `≠ ⊤`, so `b = const (nerveVertex 1)`:
  have hbConst : b = SSet.const (nerveVertex (1 : Fin 2)) := by
    dsimp only [b, cone0]
    rw [← Category.assoc, posetCone_inr]
    apply NatTrans.ext
    funext d
    cases d with | op d =>
    cases d with | mk n =>
    apply ConcreteCategory.hom_ext
    intro x
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hNe : (x.obj i).unop.1 ≠ ⊤ := by
      intro hTop
      rcases (x.obj i).unop.2.2 with hT | hF
      · have : (false : Bool) ∈ (openTrue.1 : Set Bool) := hT (by rw [hTop]; trivial)
        exact Bool.false_ne_true this
      · have : (true : Bool) ∈ (openFalse.1 : Set Bool) := hF (by rw [hTop]; trivial)
        exact Bool.false_ne_true.symm this
    have hL : (((nerveMap (posetSubBelowIncl Q (openTrue ⊔ openFalse)) ≫ nonPullbackPresheaf).app
        (op ⦋n⦌)) x).obj i = (if (x.obj i).unop.1 = ⊤ then (0 : Fin 2) else 1) := rfl
    have hR : (((SSet.const (nerveVertex (1 : Fin 2))).app (op ⦋n⦌)) x).obj i = (1 : Fin 2) := by
      rw [SSet.const_app]
      rfl
    rw [hL, hR, ite_eq_right]
    exact fun h ↦ absurd h hNe
  -- `cone0` gives a final vertex `v₀` of `simplicialOvercategory b`, while the constant cone at
  -- `1 : Fin 2` gives another vertex `v₁` of `simplicialOvercategory b`:
  let v₀ : (simplicialOvercategory b) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv b).symm ⟨cone0, rfl⟩
  have hv₀ : IsFinal (simplicialOvercategory b) v₀ := by
    have hInf : IsInfinityLimit b v₀ := (isInfinityLimit_iff_isLimitDiagram b v₀).2 (by
      simpa [v₀] using hLim)
    exact hInf
  let v₁ : (simplicialOvercategory b) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv b).symm
      ⟨SSet.const (nerveVertex (1 : Fin 2)), by rw [SSet.comp_const, hbConst]⟩
  -- Since `v₀` is final in `simplicialOvercategory b`, there is an edge `e : v₁ ⟶ v₀` in
  -- `simplicialOvercategory b`; projecting to `nerve (Fin 2)` gives a morphism `1 ⟶ 0` in `Fin 2`!
  obtain ⟨e, he1, he0⟩ := hv₀.exists_hom v₁
  let proj : simplicialOvercategory b ⟶ nerve (Fin 2) := simplicialOvercategoryProjection b
  let edge : (nerve (Fin 2)) _⦋1⦌ := proj.app (op ⦋1⦌) e
  have hProjV (v : (simplicialOvercategory b) _⦋0⦌) :
      SSet.const (proj.app (op ⦋0⦌) v) =
        simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ (simplicialOvercategoryVertexEquiv b v).val := by
    rw [← SSet.yonedaEquiv_symm_zero]
    have h1 : SSet.yonedaEquiv.symm (proj.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ proj := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h1, simplicialOvercategoryVertexEquiv_apply_val]
    exact simplicialOvercategoryProjection_homEquiv b (SSet.yonedaEquiv.symm v)
  have hsrc : edge.obj 0 = 1 := by
    have hnat : (nerve (Fin 2)).δ 1 edge = proj.app (op ⦋0⦌) v₁ := by
      rw [← he1]
      exact (ConcreteCategory.congr_hom (proj.naturality (SimplexCategory.δ (1 : Fin 2)).op) e).symm
    have hV1 : proj.app (op ⦋0⦌) v₁ = nerveVertex (1 : Fin 2) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, hProjV v₁]
      simp [v₁, SSet.comp_const]
    exact congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0) (hnat.trans hV1)
  have htgt : edge.obj 1 = 0 := by
    have hnat : (nerve (Fin 2)).δ 0 edge = proj.app (op ⦋0⦌) v₀ := by
      rw [← he0]
      exact (ConcreteCategory.congr_hom (proj.naturality (SimplexCategory.δ (0 : Fin 2)).op) e).symm
    have hV0 : proj.app (op ⦋0⦌) v₀ = nerveVertex (0 : Fin 2) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, hProjV v₀]
      simpa [v₀] using hApex0
    exact congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0) (hnat.trans hV0)
  have hle : (1 : Fin 2) ≤ 0 :=
    leOfHom (eqToHom hsrc.symm ≫ edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom htgt)
  exact absurd hle (by decide)

/-! ### 4. Caller for `spaces.{u}` on a Lifted Small Coherent Space (`ULift.{u + 1} X₀`) -/

section SpacesCaller

universe u

/-- For any topological space `X₀ : Type u`, the lifted space `ULift.{u + 1} X₀` has `u`-small
open sets. -/
private theorem small_opens_ulift (X₀ : Type u) [TopologicalSpace X₀] :
    Small.{u} (Opens (ULift.{u + 1} X₀)) :=
  small_of_injective (f := fun U : Opens (ULift.{u + 1} X₀) ↦
      (ULift.up ⁻¹' (U : Set (ULift.{u + 1} X₀)) : Set X₀))
    (fun _ _ h ↦ Opens.ext (Set.ext fun x ↦ Set.ext_iff.mp h x.down))

/-- Lifting along `Homeomorph.ulift` preserves `QuasiSeparatedSpace`. -/
private instance quasiSeparatedSpace_ulift (X₀ : Type u) [TopologicalSpace X₀]
    [QuasiSeparatedSpace X₀] : QuasiSeparatedSpace (ULift.{u + 1} X₀) where
  inter_isCompact U V hUo hUc hVo hVc := by
    let e : ULift.{u + 1} X₀ ≃ₜ X₀ := Homeomorph.ulift
    have hInter : IsCompact ((e '' U) ∩ (e '' V)) :=
      QuasiSeparatedSpace.inter_isCompact (e '' U) (e '' V)
        (e.isOpen_image.2 hUo) (hUc.image e.continuous)
        (e.isOpen_image.2 hVo) (hVc.image e.continuous)
    have hEq : U ∩ V = e.symm '' ((e '' U) ∩ (e '' V)) := by
      ext ⟨x⟩
      simp [e]
    rw [hEq]
    exact hInter.image e.symm.continuous

/-- Lifting along `Homeomorph.ulift` preserves `PrespectralSpace`. -/
private instance prespectralSpace_ulift (X₀ : Type u) [TopologicalSpace X₀]
    [PrespectralSpace X₀] : PrespectralSpace (ULift.{u + 1} X₀) where
  isTopologicalBasis := by
    let e : ULift.{u + 1} X₀ ≃ₜ X₀ := Homeomorph.ulift
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun x U hx hU ↦ ?_
    obtain ⟨V₀, ⟨hV₀o, hV₀c⟩, hxV₀, hV₀sub⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
        (Set.mem_image_of_mem e hx) (e.isOpen_image.2 hU)
    refine ⟨e.symm '' V₀, ⟨e.symm.isOpen_image.2 hV₀o, hV₀c.image e.symm.continuous⟩, ?_, ?_⟩
    · exact ⟨e x, hxV₀, e.symm_apply_apply x⟩
    · rintro y ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hzw⟩ := hV₀sub hz
      simpa [e, ← hzw] using hw

/-- Every outgoing compact-open comma simplicial set `rightCommaLink (compactOpenProperty X) y`
over a lifted small topological space `X = ULift.{u + 1} X₀` is `u`-small
(`FunctorToTypes.Small.{u}`), via `posetRightCommaIso`. -/
private theorem small_rightCommaLink_ulift (X₀ : Type u) [TopologicalSpace X₀]
    (y : (nerve (Opens (ULift.{u + 1} X₀))ᵒᵖ) _⦋0⦌) :
    FunctorToTypes.Small.{u}
      (rightCommaLink (compactOpenProperty (ULift.{u + 1} X₀)) y) := by
  let X := ULift.{u + 1} X₀
  have : Small.{u} (Opens X) := small_opens_ulift X₀
  let U : Opens X := (y.obj 0).unop
  have hy : y = posetOpVertex U := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    rfl
  rw [hy]
  let e := posetRightCommaIso (fun W : Opens X ↦ IsCompact (W : Set X)) U
  intro d
  cases d with | op d =>
  cases d with | mk n =>
  let P := posetSubBelow (fun W : Opens X ↦ IsCompact (W : Set X)) U
  have : Small.{u} P := small_of_injective Subtype.val_injective
  have : Small.{u} (Fin (n + 1) → P) := inferInstance
  have : Small.{u} ((nerve Pᵒᵖ).obj (op ⦋n⦌)) :=
    small_of_injective
      (f := fun c : ComposableArrows Pᵒᵖ n ↦ fun i : Fin (n + 1) ↦ (c.obj i).unop)
      (fun c₁ c₂ h ↦ by
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        exact (op_unop _).symm.trans ((congrArg op (congrFun h i)).trans (op_unop _)))
  exact small_of_injective (f := (e.inv.app (op ⦋n⦌)))
    (fun a b hab ↦ by
      have h1 := congrArg (e.hom.app (op ⦋n⦌)) hab
      have hL := ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋n⦌)) a
      have hR := ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋n⦌)) b
      exact hL.symm.trans (h1.trans hR))

/-- For any lifted small topological space `X = ULift.{u + 1} X₀`, the quasicategory `spaces.{u}`
admits limits of all diagrams indexed by the outgoing compact-open comma shapes
`rightCommaLink (compactOpenProperty X) y`. -/
private theorem spaces_hasCompactOpenCommaLimits (X₀ : Type u) [TopologicalSpace X₀]
    (y : (nerve (Opens (ULift.{u + 1} X₀))ᵒᵖ) _⦋0⦌)
    (d : rightCommaLink (compactOpenProperty (ULift.{u + 1} X₀)) y ⟶ spaces.{u}) :
    ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c := by
  have : FunctorToTypes.Small.{u}
      (rightCommaLink (compactOpenProperty (ULift.{u + 1} X₀)) y) :=
    small_rightCommaLink_ulift X₀ y
  obtain ⟨q, hq, _, hLim⟩ := exists_limitDiagram_spaces d
  let c : (simplicialOvercategory d) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram d c).2 ?_⟩
  simpa [c] using hLim

/-- **HTT Theorem 7.3.5.2 instantiated for `C = spaces.{u}` on any lifted small coherent space
`ULift.{u + 1} X₀`**: restriction `Shv(ULift X₀; spaces.{u}) ⟶ compactOpenSheaves (ULift X₀) spaces.{u}`
is a trivial Kan fibration, a categorical equivalence, fully faithful into
`Fun(N(U₀(ULift X₀)ᵒᵖ), spaces.{u})`, with essential image `IsCompactOpenSheaf`. -/
example (X₀ : Type u) [TopologicalSpace X₀] [QuasiSeparatedSpace X₀] [PrespectralSpace X₀] :
    let X := ULift.{u + 1} X₀
    trivialKanFibrations (coherentSheafRestriction X spaces.{u}) ∧
    SSet.categoricalEquivalences (coherentSheafRestriction X spaces.{u}) ∧
    SimplicialMap.IsFullyFaithful
      ((sheavesOfSpace X spaces.{u}).ι ≫ (pre (compactOpensInclusion X)).app spaces.{u}) ∧
    ∀ F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u},
      (SSet.mapHomotopyCategory
          ((sheavesOfSpace X spaces.{u}).ι ≫
            (pre (compactOpensInclusion X)).app spaces.{u})).essImage
          (HomotopyCategory.mk
            (functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) spaces.{u} F₀)) ↔
        IsCompactOpenSheaf F₀ := by
  intro X
  exact
    ⟨trivialKanFibrations_coherentSheafRestriction X spaces.{u}
        (spaces_hasCompactOpenCommaLimits X₀),
     categoricalEquivalences_coherentSheafRestriction X spaces.{u}
        (spaces_hasCompactOpenCommaLimits X₀),
     isFullyFaithful_coherentSheafRestriction_comp_ι X spaces.{u}
        (spaces_hasCompactOpenCommaLimits X₀),
     fun F₀ ↦ mem_essImage_coherentSheafRestriction_iff X spaces.{u}
        (spaces_hasCompactOpenCommaLimits X₀) F₀⟩

/-- Concrete specialization to `X₀ = Bool` and `C = spaces.{0}` (`ULift.{1} Bool`). -/
example :
    let X := ULift.{1} Bool
    trivialKanFibrations (coherentSheafRestriction X spaces.{0}) ∧
    SSet.categoricalEquivalences (coherentSheafRestriction X spaces.{0}) := by
  intro X
  exact
    ⟨trivialKanFibrations_coherentSheafRestriction X spaces.{0}
        (spaces_hasCompactOpenCommaLimits Bool),
     categoricalEquivalences_coherentSheafRestriction X spaces.{0}
        (spaces_hasCompactOpenCommaLimits Bool)⟩

end SpacesCaller

end

end HigherToposTheory.Examples.CoherentSpaceSheaves
