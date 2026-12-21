module

public import HigherToposTheory.Chapter1.SimplicialTensorMate
import HigherToposTheory.Chapter1.SimplicialOrdinaryAction
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter1.GeometricRealizationUniverse

/-!
# Bifibrant nerves of simplicial Quillen equivalences

[HTT Corollary A.3.1.12, p. 856](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=874)
compares the coherent nerves via postcomposition with the original simplicial
right adjoint on the full subcategories of bifibrant objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory HomotopicalAlgebra Limits MorphismProperty
open SSet Simplicial Opposite LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

universe s u v u' v' w

set_option backward.isDefEq.respectTransparency false

local instance simplicialQuillenEquivalenceNerveKanModel : ModelCategory SSet.{s} :=
  kanQuillenModelCategory

private theorem sset_cofibration_iff {K L : SSet.{s}} (f : K ⟶ L) :
    Cofibration f ↔ Mono f :=
  SSet.modelCategoryQuillen.cofibration_iff f

private theorem sset_weakEquivalence_iff {K L : SSet.{s}} (f : K ⟶ L) :
    WeakEquivalence f ↔ simplicialGeometricWeakEquivalences f :=
  by rw [weakEquivalence_iff]; rfl

private theorem sset_fibrant_iff (K : SSet.{s}) : IsFibrant K ↔ K.KanComplex := by
  rw [isFibrant_iff]

private theorem sset_cofibrant (K : SSet.{s}) : IsCofibrant K := by
  rw [isCofibrant_iff, sset_cofibration_iff]
  infer_instance

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [ModelCategory C] [ModelCategory D]
  [EnrichedOrdinaryCategory SSet.{s} C] [EnrichedOrdinaryCategory SSet.{s} D]

/-- The full simplicial enrichment on the actual full subcategory of bifibrant objects. -/
instance bifibrantEnrichedCategory (A : Type u) [Category.{v} A] [ModelCategory A]
    [EnrichedCategory SSet.{s} A] : EnrichedCategory SSet.{s} (BifibrantObject A) where
  Hom X Y := X.obj ⟶[SSet.{s}] Y.obj
  id X := eId SSet.{s} X.obj
  comp X Y Z := eComp SSet.{s} X.obj Y.obj Z.obj
  id_comp X Y := EnrichedCategory.id_comp X.obj Y.obj
  comp_id X Y := EnrichedCategory.comp_id X.obj Y.obj
  assoc X Y Z W := EnrichedCategory.assoc X.obj Y.obj Z.obj W.obj

variable {F : C ⥤ D} {G : EnrichedFunctor SSet.{s} D C}
  {adj : F ⊣ enrichedUnderlying G} (q : IsQuillenAdjunction adj)
  (allCofibrant : ∀ X : C, IsCofibrant X)

/-- Restrict the original simplicial right adjoint to the bifibrant objects. -/
def bifibrantRightAdjoint : EnrichedFunctor SSet.{s} (BifibrantObject D) (BifibrantObject C) where
  obj X := ⟨G.obj X.obj, allCofibrant _, q.isFibrant_obj X.obj⟩
  map X Y := G.map X.obj Y.obj
  map_id X := G.map_id X.obj
  map_comp X Y Z := G.map_comp X.obj Y.obj Z.obj

/-- Lift the object type while using the same enriched hom objects. -/
abbrev uliftEnrichment (A : Type u) [EnrichedCategory SSet.{s} A] :
    EnrichedCategory SSet.{s} (ULift.{w} A) where
  Hom X Y := X.down ⟶[SSet.{s}] Y.down
  id X := eId SSet.{s} X.down
  comp X Y Z := eComp SSet.{s} X.down Y.down Z.down
  id_comp X Y := EnrichedCategory.id_comp X.down Y.down
  comp_id X Y := EnrichedCategory.comp_id X.down Y.down
  assoc X Y Z W := EnrichedCategory.assoc X.down Y.down Z.down W.down

/-- The bifibrant enrichment in a common universe for objects and hom simplices. -/
abbrev bifibrantSimplicialCategory (A : Type u) [Category.{v} A] [ModelCategory A]
    [EnrichedCategory SSet.{s} A] : SmallSimplicialCategory.{max s u w} :=
  @simplicialEnrichmentULift.{s, max u w} (ULift.{max s w} (BifibrantObject A))
    (uliftEnrichment (BifibrantObject A))

/-- The original restriction, expressed in the common universe of its coherent nerve. -/
def bifibrantRightSimplicialFunctor :
    bifibrantSimplicialCategory.{s, u', v', u} D ⟶
      bifibrantSimplicialCategory.{s, u, v, u'} C := by
  letI := uliftEnrichment.{s, u, max s u'} (BifibrantObject C)
  letI := uliftEnrichment.{s, u', max s u} (BifibrantObject D)
  let H : EnrichedFunctor SSet.{s} (ULift.{max s u} (BifibrantObject D))
      (ULift.{max s u'} (BifibrantObject C)) :=
    { obj := fun X ↦ ULift.up ((bifibrantRightAdjoint q allCofibrant).obj X.down)
      map := fun X Y ↦ (bifibrantRightAdjoint q allCofibrant).map X.down Y.down
      map_id := fun X ↦ (bifibrantRightAdjoint q allCofibrant).map_id X.down
      map_comp := fun X Y Z ↦ (bifibrantRightAdjoint q allCofibrant).map_comp X.down Y.down Z.down }
  let H' := enrichedFunctorTransport (SSet.uliftFunctor.{max u u', s}) H
  exact H'

/-- The literal coherent nerve map, given by postcomposition with the original
restricted enriched functor in the common nerve universe. -/
def bifibrantRightNerveMap :
    simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{s, u', v', u} D) ⟶
      simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{s, u, v, u'} C) :=
  simplicialNerveFunctor.map (bifibrantRightSimplicialFunctor q allCofibrant)

/-- The comparison on vertices is the original right adjoint on the underlying
model-category objects. -/
theorem bifibrantRightNerveMap_vertex
    (x : (simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{s,u',v',u} D)) _⦋0⦌) :
    (coherentNerveVertexEquiv (bifibrantSimplicialCategory.{s,u,v,u'} C)
      ((bifibrantRightNerveMap q allCofibrant).app (op ⦋0⦌) x)).down.obj =
      G.obj (coherentNerveVertexEquiv (bifibrantSimplicialCategory.{s,u',v',u} D) x).down.obj := by
  exact congrArg (fun X : bifibrantSimplicialCategory.{s,u,v,u'} C ↦ X.down.obj)
    (coherentNerveVertexEquiv_naturality (bifibrantRightSimplicialFunctor q allCofibrant) x)


section ComponentComparison

open SimplicialComponents CartesianMonoidalCategory
open scoped SSet

variable (A : Type u) [Category.{v} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{s} A]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private abbrev pointVertex {X Y : A} (f : X ⟶ Y) : (X ⟶[SSet.{s}] Y) _⦋0⦌ :=
  (eHomEquiv SSet.{s} f).app _ PUnit.unit

private theorem pointVertex_eq_of_map_eq (M : EnrichedModelTensors SSet.{s} A)
    (X Y : BifibrantObject A) (f g : X.obj ⟶ Y.obj) (h : (Q[A]).map f = (Q[A]).map g) :
    π₀.mk (pointVertex A f) = π₀.mk (pointVertex A g) := by
  let := sset_cofibrant (𝟙_ SSet.{s})
  have hf := M.unitLocalizedHomEquiv_map f
  have hg := M.unitLocalizedHomEquiv_map g
  rw [h, hg] at hf
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (isTerminalTensorUnit (C := SSet.{s}))
  have he (a : X.obj ⟶ Y.obj) :
      SSet.yonedaEquiv.symm (pointVertex A a) = e.hom ≫ eHomEquiv SSet.{s} a := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  apply (localizedSimplexEquiv simplicialGeometricWeakEquivalences.Q ⦋0⦌ _).injective
  rw [localizedSimplexEquiv_vertex, localizedSimplexEquiv_vertex, he, he,
    Functor.map_comp, Functor.map_comp]
  exact congrArg (simplicialGeometricWeakEquivalences.Q.map e.hom ≫ ·) hf.symm

private def liftComponentMap (K : SSet.{s}) :
    π₀ K → π₀ ((SSet.uliftFunctor.{w, s}).obj K) :=
  π₀.lift (fun x ↦ π₀.mk (ULift.up x)) (fun _ _ e ↦
    π₀.sound (Edge.mk (ULift.up e.edge)
      (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)))

private def toBifibrantComponents :
    BifibrantObject A ⥤ ComponentCategory.{max s u w} (bifibrantSimplicialCategory.{s,u,v,w} A) where
  obj X := of (ULift.up X)
  map f := homMk (ULift.up (pointVertex A f.hom))
  map_id X := by
    let x : bifibrantSimplicialCategory.{s,u,v,w} A := ULift.up X
    change homMk (x := x) (y := x) (ULift.up (pointVertex A (𝟙 X.obj))) = 𝟙 (of x)
    rw [← homMk_id x]
    congr 1
    unfold pointVertex
    rw [eHomEquiv_id]
    let L := SSet.uliftFunctor.{max u w, s}
    change ULift.up ((eId SSet.{s} X.obj).app _ PUnit.unit) =
      (L.map (eId SSet.{s} X.obj)).app _ ((Functor.LaxMonoidal.ε L).app _ PUnit.unit)
    congr 1
  map_comp {X Y Z} f g := by
    rw [homMk_comp]
    congr 1
    let L := SSet.uliftFunctor.{max u w, s}
    let a := eHomEquiv SSet.{s} f.hom
    let b := eHomEquiv SSet.{s} g.hom
    have hμ := CategoryTheory.congr_fun
      (NatTrans.congr_app (Functor.Monoidal.lift_μ L a b) (op ⦋0⦌))
        (show (L.obj (𝟙_ SSet.{s})) _⦋0⦌ from ULift.up PUnit.unit)
    change (Functor.LaxMonoidal.μ L _ _).app (op ⦋0⦌)
        (ULift.up (pointVertex A f.hom), ULift.up (pointVertex A g.hom)) =
      ULift.up (pointVertex A f.hom, pointVertex A g.hom) at hμ
    change ULift.up (pointVertex A (f.hom ≫ g.hom)) =
      (L.map (eComp SSet.{s} X.obj Y.obj Z.obj)).app _
        ((Functor.LaxMonoidal.μ L _ _).app _
          (ULift.up (pointVertex A f.hom), ULift.up (pointVertex A g.hom)))
    rw [hμ]
    unfold pointVertex
    rw [eHomEquiv_comp]
    rfl

private theorem toBifibrantComponents_map_eq (M : EnrichedModelTensors SSet.{s} A)
    {X Y : BifibrantObject A} (f g : X ⟶ Y) (h : (Q[A]).map f.hom = (Q[A]).map g.hom) :
    (toBifibrantComponents.{s,u,v,w} A).map f = (toBifibrantComponents.{s,u,v,w} A).map g :=
  congrArg (liftComponentMap.{s,max u w} (X.obj ⟶[SSet.{s}] Y.obj)) (pointVertex_eq_of_map_eq A M X Y _ _ h)

private theorem componentIsoOfLocalizedIso (M : EnrichedModelTensors SSet.{s} A)
    {X Y : BifibrantObject A} (e : (Q[A]).obj X.obj ≅ (Q[A]).obj Y.obj) :
    Nonempty ((toBifibrantComponents.{s,u,v,w} A).obj X ≅ (toBifibrantComponents.{s,u,v,w} A).obj Y) := by
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (Q[A]) X.obj Y.obj e.hom
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (Q[A]) Y.obj X.obj e.inv
  let H := toBifibrantComponents.{s,u,v,w} A
  refine ⟨⟨H.map (ObjectProperty.homMk f), H.map (ObjectProperty.homMk g), ?_, ?_⟩⟩
  · rw [← H.map_comp, ← H.map_id]
    apply toBifibrantComponents_map_eq A M
    change (Q[A]).map (f ≫ g) = (Q[A]).map (𝟙 _)
    rw [Functor.map_comp, hf, hg, e.hom_inv_id, (Q[A]).map_id]
  · rw [← H.map_comp, ← H.map_id]
    apply toBifibrantComponents_map_eq A M
    change (Q[A]).map (g ≫ f) = (Q[A]).map (𝟙 _)
    rw [Functor.map_comp, hf, hg, e.inv_hom_id, (Q[A]).map_id]

end ComponentComparison

section Equivalence

variable (M : EnrichedModelTensors SSet.{s} C) (N : EnrichedModelTensors SSet.{s} D)

private theorem bifibrant_hom_kan (A : Type u) [Category.{v} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{s} A] (T : EnrichedModelTensors SSet.{s} A)
    (X Y : bifibrantSimplicialCategory.{s,u,v,w} A) :
    (X ⟶[SSet.{max s u w}] Y).KanComplex := by
  have h := (sset_fibrant_iff _).1
    (T.hom_isFibrant (X := X.down.obj) (Y := Y.down.obj))
  change ((SSet.uliftFunctor.{max u w, s}).obj (X.down.obj ⟶[SSet.{s}] Y.down.obj)).KanComplex
  infer_instance

/-- The actual bifibrant coherent nerve of a simplicial model category is a quasicategory. -/
theorem bifibrantNerve_quasicategory (A : Type u) [Category.{v} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{s} A] (hA : IsSimplicialModelCategory.{s} A) :
    (simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{s,u,v,w} A)).Quasicategory := by
  obtain ⟨T, hT⟩ := hA
  exact @CategoryTheory.SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{max s u w} (bifibrantSimplicialCategory.{s,u,v,w} A)) _ _
    (bifibrant_hom_kan.{s,u,v,w} A (T.enrichedModelTensors hT))


include allCofibrant M N in
/-- The actual bifibrant restriction is a local weak equivalence and is essentially
surjective, with coverage computed in the original model category localization. -/
theorem bifibrantRightAdjoint_enrichedWeakEquivalence (hc : q.WeakEquivalenceCriterion) :
    IsBifibrantEnrichedWeakEquivalence (V := SSet.{s}) (G := G) :=
  (quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence M adj N q
    (sset_cofibrant _) allCofibrant
    (fun X K _ _ ↦ enrichedTensorMate_weakEquivalence M N q X K)).1 hc

/-- The comparison on the original coherent realization is the nerve counit square
for the specified bifibrant restriction. -/
theorem bifibrantRightNerveMap_counit :
    coherentRealization.map (bifibrantRightNerveMap q allCofibrant) ≫
        coherentRealizationAdjunction.counit.app (bifibrantSimplicialCategory.{s,u,v,u'} C) =
      coherentRealizationAdjunction.counit.app (bifibrantSimplicialCategory.{s,u',v',u} D) ≫
        bifibrantRightSimplicialFunctor q allCofibrant :=
  coherentRealizationAdjunction.counit.naturality _

include M N in
private theorem bifibrantRightSimplicialFunctor_tests (hc : q.WeakEquivalenceCriterion) :
    SimplicialFunctor.IsFullyFaithful (bifibrantRightSimplicialFunctor q allCofibrant) ∧
    SimplicialFunctor.IsEssentiallySurjective (bifibrantRightSimplicialFunctor q allCofibrant) := by
  have h := bifibrantRightAdjoint_enrichedWeakEquivalence q allCofibrant M N hc
  constructor
  · intro X Y
    apply Localization.inverts _ simplicialGeometricWeakEquivalences
    change simplicialGeometricWeakEquivalences
      ((SSet.uliftFunctor.{max u u', s}).map (G.map X.down.obj Y.down.obj))
    exact (simplicialGeometricWeakEquivalences_ulift_iff _).2
      ((sset_weakEquivalence_iff _).1 (h.1 X.down Y.down))
  · constructor
    intro X
    let x : bifibrantSimplicialCategory.{s,u,v,u'} C := X
    obtain ⟨Y, ⟨e⟩⟩ := h.2 x.down
    exact ⟨SimplicialComponents.of (ULift.up Y),
      componentIsoOfLocalizedIso.{s,u,v,u'} C M (X := (bifibrantRightAdjoint q allCofibrant).obj Y)
        (Y := x.down) e⟩

/-- **HTT Corollary A.3.1.12.** A simplicial right adjoint of a Quillen
equivalence, whose left model category has every object cofibrant, induces a
categorical equivalence on the coherent nerves of the actual bifibrant objects. -/
theorem bifibrantRightNerveMap_isCategoricalEquivalence
    (hC : IsSimplicialModelCategory.{s} C) (hD : IsSimplicialModelCategory.{s} D)
    (hc : q.WeakEquivalenceCriterion) :
    SimplicialMap.IsCategoricalEquivalence (bifibrantRightNerveMap q allCofibrant) := by
  obtain ⟨TC, hTC⟩ := hC
  obtain ⟨TD, hTD⟩ := hD
  let MC := TC.enrichedModelTensors hTC
  let MD := TD.enrichedModelTensors hTD
  let := bifibrant_hom_kan.{s,u,v,u'} C MC
  let := bifibrant_hom_kan.{s,u',v',u} D MD
  apply (SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve
    (bifibrantRightSimplicialFunctor q allCofibrant)).1
  exact (SimplicialFunctor.isGeometricEquivalence_iff _).2
    (bifibrantRightSimplicialFunctor_tests q allCofibrant MC MD hc)

end Equivalence

end

end HigherToposTheory
