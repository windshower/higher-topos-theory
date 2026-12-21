module

import HigherToposTheory.Chapter1.EnrichedModelLiftingCriteria
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.KanReplacement

/-! The original pushout and both pullback comparisons in the Kan–Quillen
model, using the two distinct inclusions of a point into the interval. -/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalClosed SSet.modelCategoryQuillen

namespace HigherToposTheoryExamples.EnrichedModelLiftingCriteria

noncomputable section

private abbrev SimplicialSets := SSet.{0}
private abbrev cartesianTensor := curriedTensor SimplicialSets
private abbrev simplicialHom := eHomFunctor SimplicialSets SimplicialSets
private abbrev simplicialCotensor : SimplicialSetsᵒᵖ ⥤ SimplicialSets ⥤ SimplicialSets := internalHom

local instance : ModelCategory SimplicialSets := kanQuillenModelCategory

private def internalHomIso : simplicialCotensor ≅ simplicialHom :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun Y ↦ Iso.refl _) (by
    intro Y Z f
    change (ihom X.unop).map f ≫ 𝟙 _ = 𝟙 _ ≫ eHomWhiskerLeft SimplicialSets X.unop f
    rw [Category.comp_id, Category.id_comp, enrichedOrdinaryCategorySelf_eHomWhiskerLeft])) (by
      intro X Y f
      apply NatTrans.ext
      funext Z
      change (pre f.unop).app Z ≫ 𝟙 _ = 𝟙 _ ≫ eHomWhiskerRight SimplicialSets f.unop Z
      rw [Category.comp_id, Category.id_comp, enrichedOrdinaryCategorySelf_eHomWhiskerRight])

private def mappingAdjunction : cartesianTensor ⊣₂ simplicialHom :=
  ParametrizedAdjunction.mk'
    (fun X ↦ (internalHomAdjunction₂.adj X).ofNatIsoRight (internalHomIso.app (Opposite.op X)))
    (by
      intro X Y f K Z g
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_ofNatIsoRight_apply]
      have h := internalHomAdjunction₂.homEquiv_naturality_one f g
      change (internalHomAdjunction₂.adj X).homEquiv K Z ((cartesianTensor.map f).app K ≫ g) =
        (internalHomAdjunction₂.adj Y).homEquiv K Z g ≫ (simplicialCotensor.map f.op).app Z at h
      rw [h, Category.assoc, Category.assoc]
      have h' := congrArg (fun t ↦ t.app Z) (internalHomIso.hom.naturality f.op)
      change (simplicialCotensor.map f.op).app Z ≫ (internalHomIso.app (Opposite.op X)).hom.app Z =
        (internalHomIso.app (Opposite.op Y)).hom.app Z ≫ (simplicialHom.map f.op).app Z at h'
      rw [h'])

private def cotensorAdjunction : cartesianTensor.flip ⊣₂ simplicialCotensor :=
  ParametrizedAdjunction.mk'
    (fun X ↦ (internalHomAdjunction₂.adj X).ofNatIsoLeft ((BraidedCategory.curriedBraidingNatIso SimplicialSets).app X))
    (by
      intro X Y f K Z g
      simp only [Adjunction.homEquiv_ofNatIsoLeft_apply, ← Category.assoc]
      have h := congrArg (fun t ↦ t.app K) ((BraidedCategory.curriedBraidingNatIso SimplicialSets).hom.naturality f)
      change (cartesianTensor.map f).app K ≫ ((BraidedCategory.curriedBraidingNatIso SimplicialSets).app Y).hom.app K =
        ((BraidedCategory.curriedBraidingNatIso SimplicialSets).app X).hom.app K ≫
          (cartesianTensor.flip.map f).app K at h
      rw [← h, Category.assoc]
      exact internalHomAdjunction₂.homEquiv_naturality_one _ _)

private theorem tensorPushoutProduct : PushoutProductModelAxiom cartesianTensor := by
  intro X Y K L i j P hi hj
  have : Mono i := (modelCategoryQuillen.cofibration_iff i).1 hi
  have : Mono j := (modelCategoryQuillen.cofibration_iff j).1 hj
  have hmono : Mono P.ι := SSet.mono_pushoutProduct P
  have hc : Cofibration P.ι := (modelCategoryQuillen.cofibration_iff _).2 hmono
  refine ⟨hc, fun hw ↦ (mem_trivialCofibrations_iff _).2 ⟨hc, (weakEquivalence_iff _).2 ?_⟩⟩
  apply ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 ?_).2
  rcases hw with hiw | hjw
  · exact anodyneExtensions_pushoutObjObjι' P
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences i).2
        ⟨inferInstance, (weakEquivalence_iff _).1 hiw⟩)
  · exact anodyneExtensions_pushoutObjObjι P
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).2
        ⟨inferInstance, (weakEquivalence_iff _).1 hjw⟩)

private theorem cartesianLeftQuillen : IsLeftQuillenBifunctor cartesianTensor :=
  ⟨fun X ↦ (mappingAdjunction.adj X).leftAdjoint_preservesColimits,
    fun K ↦ (cotensorAdjunction.adj K).leftAdjoint_preservesColimits, tensorPushoutProduct⟩

private abbrev point : SimplicialSets := Δ[0]
private abbrev interval : SimplicialSets := Δ[1]
private abbrev endpoint (i : Fin 2) : point ⟶ interval := stdSimplex.δ i
private abbrev p : kanReplacement.obj interval ⟶ ⊤_ SimplicialSets := terminal.from _

private theorem endpointCofibration (i : Fin 2) : Cofibration (endpoint i) :=
  (modelCategoryQuillen.cofibration_iff _).2 inferInstance

private theorem endpointWeakEquivalence (i : Fin 2) : WeakEquivalence (endpoint i) :=
  (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex _)

private theorem endpoints_ne : endpoint 1 ≠ endpoint 0 := by
  intro h
  have h₀ := congrArg (stdSimplex.obj₀Equiv ∘ SSet.yonedaEquiv) h
  simp only [Function.comp_apply, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
    SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h₀
  exact (by decide : (0 : Fin 2) ≠ 1) h₀

-- The two inclusions are distinct. Both right comparisons use the literal
-- restriction and projection maps, in opposite parameter directions.
example :
    let P := Functor.PushoutObjObj.ofHasPushout cartesianTensor (endpoint 1) (endpoint 0)
    let Q := Functor.PullbackObjObj.ofHasPullback simplicialHom (endpoint 1) p
    let W := Functor.PullbackObjObj.ofHasPullback simplicialCotensor (endpoint 0) p
    endpoint 1 ≠ endpoint 0 ∧ trivialCofibrations SimplicialSets P.ι ∧
      trivialFibrations SimplicialSets Q.π ∧ trivialFibrations SimplicialSets W.π ∧
      P.inl ≫ P.ι = (cartesianTensor.obj interval).map (endpoint 0) ∧
      P.inr ≫ P.ι = (cartesianTensor.map (endpoint 1)).app interval ∧
      Q.π ≫ Q.fst = (simplicialHom.map (endpoint 1).op).app (kanReplacement.obj interval) ∧
      Q.π ≫ Q.snd = (simplicialHom.obj (Opposite.op interval)).map p ∧
      W.π ≫ W.fst = (simplicialCotensor.map (endpoint 0).op).app (kanReplacement.obj interval) ∧
      W.π ≫ W.snd = (simplicialCotensor.obj (Opposite.op interval)).map p := by
  intro P Q W
  have hp : Fibration p := kanComplex_kanReplacement interval
  have h := enrichedModelLiftingCriteria mappingAdjunction cotensorAdjunction
  exact ⟨endpoints_ne, (tensorPushoutProduct _ _ P (endpointCofibration 1) (endpointCofibration 0)).2
      (Or.inl (endpointWeakEquivalence 1)),
    ((h.1.mp cartesianLeftQuillen) _ _ Q (endpointCofibration 1) hp).2
      (Or.inl (endpointWeakEquivalence 1)),
    ((h.2.mp cartesianLeftQuillen) _ _ W (endpointCofibration 0) hp).2
      (Or.inl (endpointWeakEquivalence 0)),
    P.inl_ι, P.inr_ι, Q.π_fst, Q.π_snd, W.π_fst, W.π_snd⟩

end

end HigherToposTheoryExamples.EnrichedModelLiftingCriteria
