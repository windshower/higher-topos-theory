module

import HigherToposTheory.Chapter7.BaseChangeRealization

/-!
# Worked Examples and Negative Controls for HTT §7.1.5 (`BaseChangeRealization`)

Concrete instantiations of **HTT Proposition 7.1.5.1**, **HTT Remark 7.1.5.3**, and the
**HTT Lemma 7.1.5.2** source erratum (`Hub #3548`):

1. **Positive witness for HTT Proposition 7.1.5.1** on the non-trivial continuous map
   `p : TopCat.of Bool ⟶ TopCat.of Bool` (the negation homeomorphism on a discrete 2-point
   paracompact Hausdorff space) and a non-constant cellular ordered-simplex presheaf
   `F = cellularPresheafOfSupport U hAnti` with `V = Fin 2`, `U ∅ = ⊤`, `U {0} = {false}`,
   `U {1} = {true}`, `U {0, 1} = ⊥`. This instantiates `isWeakEquivalence_baseChangeComparison`,
   `isWeakEquivalence_baseChangeComparison_cellular`, `pullbackPresheaf_isQuillenAdjunction`,
   `lanCellularIso`, and `baseChangeComparison_naturality`.
2. **Positive witness for HTT Remark 7.1.5.3** (`simplicialGeometricWeakEquivalences_of_straightLineClosed`)
   using the exact piecewise-linear reparametrization `piecewiseTime : t ↦ min (2 * t) 1` on the
   full slice mapping space over `TopCat.of Bool`.
3. **Negative control / Source erratum witness (HTT Lemma 7.1.5.2, Hub `#3548`)**:
   instantiates `not_kanComplex_locallyFiniteSliceMappingSpace` and contrasts it with
   `kanComplex_sliceMappingSpace`, showing that for the same 3-vertex cellular presheaf
   `F(*) = Λ[2, 1]` over a point, the ambient slice mapping space is a Kan complex while the
   locally-finite-support subcomplex `Map^0` is not.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet TopologicalSpace
open HigherToposTheory.BaseChangeRealization HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial unitInterval

namespace HigherToposTheory.Examples

section PositiveWitnesses

/-- The discrete two-point topological space `Bool` (paracompact Hausdorff). -/
private abbrev twoPt : TopCat.{0} := TopCat.of Bool

/-- Negation map `Bool ⟶ Bool` in `TopCat.{0}`. -/
private def swapTwoPt : twoPt ⟶ twoPt :=
  TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩

private def openFalse : openFσBasis twoPt :=
  ⟨⟨{false}, isOpen_discrete _⟩,
    ⟨isOpen_discrete _, fun _ ↦ {false}, fun _ ↦ isClosed_discrete _, by simp⟩⟩

private def openTrue : openFσBasis twoPt :=
  ⟨⟨{true}, isOpen_discrete _⟩,
    ⟨isOpen_discrete _, fun _ ↦ {true}, fun _ ↦ isClosed_discrete _, by simp⟩⟩

private def openTopTwoPt : openFσBasis twoPt :=
  ⟨⊤, top_mem_openFσBasis twoPt⟩

private def openBotTwoPt : openFσBasis twoPt :=
  ⟨⊥, bot_mem_openFσBasis twoPt⟩

/-- Non-constant antitone support assignment on `Fin 2` over `Bool`:
`∅ ↦ ⊤`, `{0} ↦ {false}`, `{1} ↦ {true}`, `{0, 1} ↦ ⊥`. -/
private def twoPtSupport (V₀ : Finset (Fin 2)) : openFσBasis twoPt :=
  if (0 : Fin 2) ∈ V₀ ∧ (1 : Fin 2) ∈ V₀ then openBotTwoPt
  else if (0 : Fin 2) ∈ V₀ then openFalse
  else if (1 : Fin 2) ∈ V₀ then openTrue
  else openTopTwoPt

private theorem twoPtSupport_anti {V₀ V₁ : Finset (Fin 2)} (h : V₀ ⊆ V₁) :
    twoPtSupport V₁ ≤ twoPtSupport V₀ := by
  intro x hx
  unfold twoPtSupport at hx ⊢
  by_cases h0 : (0 : Fin 2) ∈ V₀ <;> by_cases h1 : (1 : Fin 2) ∈ V₀
  · have h0' := h h0; have h1' := h h1
    simp [h0, h1, h0', h1'] at hx ⊢
    exact hx
  · have h0' := h h0
    by_cases h1' : (1 : Fin 2) ∈ V₁
    · simp [h0', h1', openBotTwoPt] at hx
    · simp [h0, h1, h0', h1'] at hx ⊢
      exact hx
  · have h1' := h h1
    by_cases h0' : (0 : Fin 2) ∈ V₁
    · simp [h0', h1', openBotTwoPt] at hx
    · simp [h0, h1, h0', h1'] at hx ⊢
      exact hx
  · simp [h0, h1, openTopTwoPt]

private theorem twoPtSupport_empty : (twoPtSupport ∅).1 = ⊤ := by
  ext x; simp [twoPtSupport, openTopTwoPt]

/-- Non-constant cellular presheaf on `openFσBasis twoPt` built from `twoPtSupport`. -/
private noncomputable def twoPtCellular : (openFσBasis twoPt)ᵒᵖ ⥤ SSet.{0} :=
  cellularPresheafOfSupport twoPtSupport twoPtSupport_anti

private theorem isCofibrant_twoPtCellular :
    letI := projectiveKanQuillenModelCategory (openFσBasis twoPt)ᵒᵖ
    IsCofibrant twoPtCellular := by
  let _ := kanQuillenModelCategory.{0}
  let _ := projectiveKanQuillenModelCategory (openFσBasis twoPt)ᵒᵖ
  rw [isCofibrant_iff]
  change Cofibration (initialIsInitial.to twoPtCellular)
  rw [cofibration_iff, projectiveKanQuillenModelCategory_cofibrations]
  have : Mono (cellularPresheafOfSupport_ι twoPtSupport twoPtSupport_anti) :=
    mono_cellularPresheafOfSupport_ι twoPtSupport twoPtSupport_anti
  exact projectiveCofibrant_of_subConstantOrderedSimplex
    (cellularPresheafOfSupport_ι twoPtSupport twoPtSupport_anti)
    (fun V₀ hne ↦ ⟨twoPtSupport V₀,
      cellularPresheafOfSupport_hasSupport twoPtSupport twoPtSupport_anti V₀ hne⟩)
    initialIsInitial

/-- **HTT Proposition 7.1.5.1** instantiated on `swapTwoPt : Bool ⟶ Bool` and the non-constant
projectively cofibrant presheaf `twoPtCellular`: the base-change comparison morphism
`baseChangeComparison swapTwoPt twoPtCellular` is a weak equivalence in
`spacesOverBaseModelCategory twoPt (openFσBasis twoPt)`. -/
example :
    letI := spacesOverBaseModelCategory twoPt (openFσBasis twoPt)
    WeakEquivalence (baseChangeComparison swapTwoPt twoPtCellular) := by
  have : letI := projectiveKanQuillenModelCategory (openFσBasis twoPt)ᵒᵖ;
      IsCofibrant twoPtCellular := isCofibrant_twoPtCellular
  exact isWeakEquivalence_baseChangeComparison swapTwoPt twoPtCellular

/-- Direct instantiation of the cellular base-change theorem, left Kan extension isomorphism,
Quillen adjunction, and naturality on `twoPtCellular`. -/
example :
    (letI := spacesOverBaseModelCategory twoPt (openFσBasis twoPt);
      WeakEquivalence (baseChangeComparison swapTwoPt twoPtCellular)) ∧
    (letI := projectiveKanQuillenModelCategory (openFσBasis twoPt)ᵒᵖ;
      IsQuillenAdjunction (pullbackPresheafAdjunction swapTwoPt)) ∧
    Nonempty ((pullbackPresheaf swapTwoPt).obj twoPtCellular ≅
      cellularPresheafOfSupport (fun V₀ ↦ openFσPreimage swapTwoPt (twoPtSupport V₀))
        (fun hsub ↦ (openFσPreimage swapTwoPt).monotone (twoPtSupport_anti hsub))) ∧
    ((relativeRealizationFunctor twoPt (openFσBasis twoPt)).map
        ((pullbackPresheaf swapTwoPt).map (𝟙 twoPtCellular)) ≫
          baseChangeComparison swapTwoPt twoPtCellular =
      baseChangeComparison swapTwoPt twoPtCellular ≫
        (pullbackOver swapTwoPt).map
          ((relativeRealizationFunctor twoPt (openFσBasis twoPt)).map (𝟙 twoPtCellular))) :=
  ⟨isWeakEquivalence_baseChangeComparison_cellular swapTwoPt twoPtSupport twoPtSupport_anti
      twoPtSupport_empty,
    pullbackPresheaf_isQuillenAdjunction swapTwoPt,
    ⟨lanCellularIso swapTwoPt twoPtSupport twoPtSupport_anti⟩,
    baseChangeComparison_naturality swapTwoPt (𝟙 twoPtCellular)⟩

/-- **HTT Remark 7.1.5.3** (`simplicialGeometricWeakEquivalences_of_straightLineClosed`)
instantiated with `piecewiseTime : t ↦ min (2 * t) 1` on `M1 = ⊤` (exercising the `piecewiseTime`
API directly; the non-trivial proper subcomplex `M1 = Subcomplex.range φ` is exercised inside
`isWeakEquivalence_baseChangeComparison_cellular`). -/
example :
    let M1 : (sliceMappingSpace (Over.mk swapTwoPt)
      (RelativeRealization.obj twoPtCellular)).Subcomplex := ⊤
    simplicialGeometricWeakEquivalences M1.ι := by
  let M1 : (sliceMappingSpace (Over.mk swapTwoPt)
    (RelativeRealization.obj twoPtCellular)).Subcomplex := ⊤
  have hKanAmbient : (sliceMappingSpace (Over.mk swapTwoPt)
      (RelativeRealization.obj twoPtCellular)).KanComplex :=
    kanComplex_sliceMappingSpace (Over.mk swapTwoPt) (RelativeRealization.obj twoPtCellular)
  have hKanM1 : (M1 : SSet.{0}).KanComplex := by
    apply SSet.KanComplex.iff.2
    intro n i f hf
    have hg : SSet.horn.IsCompatible (fun j hj ↦ f j hj ≫ M1.ι) := by
      obtain ⟨h, hh⟩ := hf.exists_desc
      simpa only [← Category.assoc, hh] using SSet.horn.IsCompatible.of_hom (h ≫ M1.ι)
    obtain ⟨g, hg⟩ := SSet.KanComplex.iff.1 hKanAmbient (fun j hj ↦ f j hj ≫ M1.ι) hg
    refine ⟨SSet.Subcomplex.lift g le_top, fun j hj ↦ ?_⟩
    have : Mono M1.ι := inferInstance
    rw [← cancel_mono M1.ι, Category.assoc, SSet.Subcomplex.lift_ι, hg j hj]
  have hInter2 : ∀ W₁ W₂ : openFσBasis twoPt, W₁.1 ⊓ W₂.1 ∈ openFσBasis twoPt := fun W₁ W₂ ↦
    ⟨(W₁.1 ⊓ W₂.1).isOpen, fun _ : ℕ ↦ ((W₁.1 ⊓ W₂.1 : Opens twoPt) : Set twoPt),
      fun _ ↦ isClosed_discrete _, (Set.iUnion_const _).symm⟩
  have hT2 : T2Space (Over.mk swapTwoPt).left := inferInstanceAs (T2Space Bool)
  have hPara : ParacompactSpace (Over.mk swapTwoPt).left := inferInstanceAs (ParacompactSpace Bool)
  exact @simplicialGeometricWeakEquivalences_of_straightLineClosed _ _ hInter2 _ _
    twoPtSupport twoPtSupport_anti twoPtSupport_empty (Over.mk swapTwoPt) hT2 hPara M1 hKanM1
    le_top piecewiseTime piecewiseTime_zero piecewiseTime_one
    (fun m _ _ _ _ _ _ _ _ _ _ H hHbase _ ↦
      ⟨SSet.Subcomplex.lift (cylOfHomotopy H hHbase) le_top,
        SSet.Subcomplex.lift_ι _ _⟩)

end PositiveWitnesses

section ErratumAndNegativeControl

/-- **HTT Lemma 7.1.5.2 source erratum (`Hub #3548`) contrasted with `kanComplex_sliceMappingSpace`**:
There exists a paracompact Hausdorff base `Y`, a paracompact Hausdorff space `p : Over Y`, a
finite linearly ordered vertex set `V`, and an antitone support assignment `U : Finset V → openFσBasis Y`
with `U ∅ = ⊤` such that the ambient slice mapping space `sliceMappingSpace p |F|_Y` IS a Kan
complex, while Lurie's locally-finite-support subcomplex `locallyFiniteSliceMappingSpace U hAnti p`
is NOT a Kan complex. -/
example :
    ∃ (Y : TopCat.{0}) (_ : T2Space Y) (_ : ParacompactSpace Y)
      (p : Over Y) (_ : T2Space p.left) (_ : ParacompactSpace p.left)
      (V : Type 0) (_ : LinearOrder V)
      (U : Finset V → openFσBasis Y)
      (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀),
      U ∅ = ⟨⊤, top_mem_openFσBasis Y⟩ ∧
      (sliceMappingSpace p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti))).KanComplex ∧
      ¬ (locallyFiniteSliceMappingSpace U hAnti p : SSet.{0}).KanComplex := by
  obtain ⟨Y, hT2Y, hPY, p, hT2p, hPp, V, hLO, U, hAnti, hTop, hNotKan⟩ :=
    not_kanComplex_locallyFiniteSliceMappingSpace.{0}
  exact ⟨Y, hT2Y, hPY, p, hT2p, hPp, V, hLO, U, hAnti, hTop,
    kanComplex_sliceMappingSpace p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)),
    hNotKan⟩

end ErratumAndNegativeControl

end HigherToposTheory.Examples
