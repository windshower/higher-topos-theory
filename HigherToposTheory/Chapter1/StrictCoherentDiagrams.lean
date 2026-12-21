module

public import HigherToposTheory.Chapter1.DiscreteNerves
public import HigherToposTheory.Chapter1.TopologicalEquivalences
public import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
public import HigherToposTheory.Chapter4.NerveFunctorInvariance
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.TopologicalCategories
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Strict and coherent topological diagrams

[HTT Remark 1.2.6.1, printed p. 38](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=56)
(April 9, 2017). Discrete enrichment turns an ordinary functor into an enriched functor
with the same values on arrows. The discrete nerve comparison makes its coherent diagram
constant on the parameters of each enriched hom. A topological equivalence induces an
equivalence on coherent diagrams, by nerve invariance and Proposition 1.2.7.3.
-/

public section

open CategoryTheory EnrichedCategory MonoidalClosed

universe u

namespace HigherToposTheory
namespace TopologicalCategory

noncomputable section

local notation "V" => CompactlyGeneratedWeakHausdorff

variable {I : Type u} [SmallCategory I] {C D : TopologicalCategory.{u, u}}

/-- Regard a strict ordinary diagram as an enriched functor out of the discrete enrichment. -/
@[expose] def strictDiagramEnrichment (F : I ⥤ ForgetEnrichment V C) :
    discreteTopologicalCategory I ⟶ C where
  obj i := ForgetEnrichment.to V (F.obj i)
  map i j := by
    change I at i j
    exact cgHom (X := discreteSpace (i ⟶ j))
      ⟨fun f ↦ underlyingPoint (F.map f), continuous_of_discreteTopology⟩
  map_id i := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro p
    cases p
    change I at i
    change underlyingPoint (F.map (𝟙 i)) = identityPoint _
    rw [F.map_id i]
    exact congrArg (fun f ↦ cgContinuousMap f PUnit.unit)
      (ForgetEnrichment.homTo_id V (F.obj i))
  map_comp i j k := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro p
    change I at i j k
    change (i ⟶ j) × (j ⟶ k) at p
    change underlyingPoint (F.map (p.1 ≫ p.2)) =
      composePoints (underlyingPoint (F.map p.1)) (underlyingPoint (F.map p.2))
    rw [F.map_comp p.1 p.2]
    rfl

/-- The action on each original arrow is the point selected by the ordinary functor. -/
theorem strictDiagramEnrichment_map_apply (F : I ⥤ ForgetEnrichment V C)
    {i j : I} (f : i ⟶ j) :
    cgContinuousMap ((strictDiagramEnrichment F).map i j) f = underlyingPoint (F.map f) := rfl

/-- A strict diagram, read as a coherent diagram on the ordinary nerve of its index. -/
def coherentDiagramOfEnriched (F : discreteTopologicalCategory I ⟶ C) :
    nerve I ⟶ topologicalNerve C :=
  (discreteTopologicalNerveIso I).hom ≫ topologicalNerveFunctor.map F

/-- The canonical constant-coherence diagram associated to an ordinary functor. -/
def coherentDiagramOfStrict (F : I ⥤ ForgetEnrichment V C) :
    nerve I ⟶ topologicalNerve C :=
  coherentDiagramOfEnriched (strictDiagramEnrichment F)

theorem coherentDiagramOfEnriched_id :
    coherentDiagramOfEnriched (𝟙 (discreteTopologicalCategory I)) =
      (discreteTopologicalNerveIso I).hom := by
  unfold coherentDiagramOfEnriched
  have h := topologicalNerveFunctor.map_id (discreteTopologicalCategory I)
  change topologicalNerveMap (𝟙 (discreteTopologicalCategory I)) = 𝟙 _ at h
  change (discreteTopologicalNerveIso I).hom ≫
    topologicalNerveMap (𝟙 (discreteTopologicalCategory I)) = _
  rw [h, Category.comp_id]

theorem coherentDiagramOfEnriched_comp
    (F : discreteTopologicalCategory I ⟶ C) (G : C ⟶ D) :
    coherentDiagramOfEnriched (F ≫ G) =
      coherentDiagramOfEnriched F ≫ topologicalNerveFunctor.map G := by
  have h := topologicalNerveFunctor.map_comp F G
  change topologicalNerveMap (F ≫ G) = topologicalNerveMap F ≫ topologicalNerveMap G at h
  change (discreteTopologicalNerveIso I).hom ≫ topologicalNerveMap (F ≫ G) =
    ((discreteTopologicalNerveIso I).hom ≫ topologicalNerveMap F) ≫ topologicalNerveMap G
  rw [h, Category.assoc]

/-- The actual postcomposition map on coherent diagram quasicategories is a categorical
equivalence. The source shape can be any simplicial set. -/
theorem coherentDiagramPostcomposition_isCategoricalEquivalence
    (F : C ⟶ D) (hF : IsGeometricEquivalence F) (K : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence ((ihom K).map (topologicalNerveFunctor.map F)) := by
  let : (topologicalNerveFunctor.obj C).Quasicategory := topologicalNerve_quasicategory C
  let : (topologicalNerveFunctor.obj D).Quasicategory := topologicalNerve_quasicategory D
  exact ((isGeometricEquivalence_iff_topologicalNerve F).1 hF).functorSimplicialSet_postcomp K

/-- Any coherent diagram in the target lifts along a topological equivalence up to equivalence
in the actual functor quasicategory. This applies to the diagram associated to any strict
ordinary functor by `coherentDiagramOfStrict`. -/
theorem exists_coherentDiagramLift (F : C ⟶ D) (hF : IsGeometricEquivalence F)
    {K : SSet.{u}} (p : K ⟶ topologicalNerve D) :
    ∃ q : K ⟶ topologicalNerve C, AreHomotopic (q ≫ topologicalNerveFunctor.map F) p := by
  let : (topologicalNerve C).Quasicategory := topologicalNerve_quasicategory C
  let : (topologicalNerve D).Quasicategory := topologicalNerve_quasicategory D
  have hf : SSet.categoricalEquivalences (topologicalNerveMap F) :=
    ((isGeometricEquivalence_iff_topologicalNerve F).1 hF).categoricalEquivalences
  obtain ⟨g, -, hg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hf
  have h := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg
  refine ⟨p ≫ g, ?_⟩
  change AreHomotopic ((p ≫ g) ≫ topologicalNerveMap F) p
  simpa only [Category.assoc, Category.comp_id] using h.comp_left p

end

end TopologicalCategory
end HigherToposTheory
