module

public import HigherToposTheory.Chapter6.KanSliceBaseChange
public import HigherToposTheory.Chapter6.SimplicialSliceAdjoints
public import HigherToposTheory.Chapter5.SimplicialQuillenUniverseTransport
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter6.SimplicialSliceAdjoints
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
# Coherent adjunctions of Kan-fibred slices

The two original slice adjunctions restrict to Kan-fibred objects when the
base map is a Kan fibration. The coherent nerve of the actual pullback has
both adjoints in the universe of slice objects.
-/

public section

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen SimplicialUnstraightening

universe u

namespace HigherToposTheory.KanSliceBaseChange

noncomputable section

open SimplicialSliceAdjoints SplitUniverseQuillen

/-- Objects of the strict model slice with Kan-fibred structure map. -/
abbrev KanSlice (S : SSet.{u}) := {A : Over S // Fibration A.hom}

instance (S : SSet.{u}) : EnrichedCategory SSet.{u} (KanSlice S) where
  Hom A B := A.val ⟶[SSet.{u}] B.val
  id A := eId SSet.{u} A.val
  comp A B C := eComp SSet.{u} A.val B.val C.val
  id_comp A B := e_id_comp SSet.{u} A.val B.val
  comp_id A B := e_comp_id SSet.{u} A.val B.val
  assoc A B C D := e_assoc SSet.{u} A.val B.val C.val D.val

private def restrict {S T : SSet.{u}} (F : EnrichedFunctor SSet.{u} (Over S) (Over T))
    (h : ∀ A : KanSlice S, Fibration (F.obj A.val).hom) :
    EnrichedFunctor SSet.{u} (KanSlice S) (KanSlice T) where
  obj A := ⟨F.obj A.val, h A⟩
  map A B := F.map A.val B.val
  map_id A := F.map_id A.val
  map_comp A B C := F.map_comp A.val B.val C.val

private def restrictAdjunction {S T : SSet.{u}}
    {F : EnrichedFunctor SSet.{u} (Over S) (Over T)}
    {G : EnrichedFunctor SSet.{u} (Over T) (Over S)}
    (A : EnrichedAdjunction F G)
    (hf : ∀ B : KanSlice S, Fibration (F.obj B.val).hom)
    (hg : ∀ B : KanSlice T, Fibration (G.obj B.val).hom) :
    EnrichedAdjunction (restrict F hf) (restrict G hg) where
  counit :=
    { app B := A.counit.app B.val
      naturality B C := A.counit.naturality B.val C.val }
  isIso_mate B C := A.isIso_mate B.val C.val

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- Pullback of the original fibrations, with their original simplicial
families of slice maps. -/
def kanPullback : EnrichedFunctor SSet.{u} (KanSlice Y) (KanSlice X) :=
  restrict (enrichedPullback f) fun A ↦
    let : Fibration A.val.hom := A.property
    pullback_fibration f A.val

/-- Postcomposition with the given Kan fibration on the original slice. -/
def kanPostcompose [Fibration f] : EnrichedFunctor SSet.{u} (KanSlice X) (KanSlice Y) :=
  restrict (enrichedPostcompose f) fun A ↦
    let : Fibration A.val.hom := A.property
    postcompose_fibration f A.val

/-- Dependent product along the given Kan fibration on the original slice. -/
def kanDependentProduct [Fibration f] : EnrichedFunctor SSet.{u} (KanSlice X) (KanSlice Y) :=
  restrict (enrichedDependentProduct f) fun A ↦
    let : Fibration A.val.hom := A.property
    dependentProduct_fibration f A.val

@[simp]
theorem kanPullback_obj (A : KanSlice Y) :
    ((kanPullback f).obj A).val = (Over.pullback f).obj A.val := by
  unfold kanPullback restrict enrichedPullback
  rfl

@[simp]
theorem kanPostcompose_obj [Fibration f] (A : KanSlice X) :
    ((kanPostcompose f).obj A).val = (Over.map f).obj A.val := by
  unfold kanPostcompose restrict enrichedPostcompose
  rfl

@[simp]
theorem kanDependentProduct_obj [Fibration f] (A : KanSlice X) :
    ((kanDependentProduct f).obj A).val = (dependentProduct f).obj A.val := by
  unfold kanDependentProduct restrict enrichedDependentProduct
  rfl

/-- The coherent nerve of Kan-fibred slice objects in their object universe. -/
abbrev nerve (S : SSet.{u}) : SSet.{u + 1} :=
  simplicialNerveFunctor.obj (lifted.{u, u + 1} (KanSlice S))

private theorem kanSliceMappingKan (S : SSet.{u}) (A B : KanSlice S) :
    (A ⟶[SSet.{u}] B).KanComplex := by
  have h := (fibration_iff B.val.hom).1 B.property
  rw [kanFibrations_eq_left_inf_right] at h
  let : (sectionSpace B.val.hom A.val.hom).KanComplex :=
    kanComplex_sectionSpace_left h.1 A.val.hom
  let e := sliceSimplicialSectionIso A.val B.val
  let : IsFibrant (sectionSpace B.val.hom A.val.hom) := inferInstance
  have hterminal := (fibration_iff (Limits.terminal.from (sectionSpace B.val.hom A.val.hom))).1
    (show Fibration (Limits.terminal.from (sectionSpace B.val.hom A.val.hom)) from inferInstance)
  change IsFibrant (sliceEnrichedMapping A.val B.val)
  rw [isFibrant_iff, ← Limits.terminal.comp_from e.inv, fibration_iff]
  exact (fibrations SSet.{u}).comp_mem _ _ (MorphismProperty.of_isIso _ _) hterminal

private theorem liftedKan (S : SSet.{u})
    (A B : lifted.{u, u + 1} (KanSlice S)) : (A ⟶[SSet.{u + 1}] B).KanComplex :=
  (kanComplex_ulift_iff _).2 (kanSliceMappingKan S A B)

instance (S : SSet.{u}) : (nerve S).Quasicategory :=
  @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (lifted (KanSlice S))) _ _
    (liftedKan S)

/-- The actual coherent map induced by pullback of Kan-fibred slice objects. -/
def nervePullback : nerve Y ⟶ nerve X :=
  simplicialNerveFunctor.map (liftFunctor.{u, u + 1} (KanSlice Y) (kanPullback f))

/-- The actual coherent map induced by postcomposition of Kan-fibred slice objects. -/
def nervePostcompose [Fibration f] : nerve X ⟶ nerve Y :=
  simplicialNerveFunctor.map (liftFunctor.{u, u + 1} (KanSlice X) (kanPostcompose f))

/-- The actual coherent map induced by dependent product of Kan-fibred slice objects. -/
def nerveDependentProduct [Fibration f] : nerve X ⟶ nerve Y :=
  simplicialNerveFunctor.map (liftFunctor.{u, u + 1} (KanSlice X) (kanDependentProduct f))

/-- The coherent nerve of original postcomposition is left adjoint to that
of original pullback. -/
theorem nervePostcompose_isLeftAdjoint [Fibration f] :
    IsQuasicategoryLeftAdjoint (nervePostcompose f) (nervePullback f) := by
  let A : EnrichedAdjunction (kanPostcompose f) (kanPullback f) :=
    restrictAdjunction (postcomposeEnrichedAdjunction f) _ _
  exact isQuasicategoryLeftAdjoint_coherentNerve
    (EnrichedAdjunction.lift.{u, u + 1} _ _ A) (liftedKan X) (liftedKan Y)

/-- The coherent nerve of original pullback is left adjoint to that of
original dependent product. -/
theorem nervePullback_isLeftAdjoint [Fibration f] :
    IsQuasicategoryLeftAdjoint (nervePullback f) (nerveDependentProduct f) := by
  let A : EnrichedAdjunction (kanPullback f) (kanDependentProduct f) :=
    restrictAdjunction (dependentProductEnrichedAdjunction f) _ _
  exact isQuasicategoryLeftAdjoint_coherentNerve
    (EnrichedAdjunction.lift.{u, u + 1} _ _ A) (liftedKan Y) (liftedKan X)

/-- The coherent nerve of the original pullback preserves every colimit
diagram of the Kan-fibred slice. -/
theorem isColimitDiagram_comp_nervePullback [Fibration f] {K : SSet.{u + 1}}
    {q : simplicialRightCone K ⟶ nerve Y} (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ nervePullback f) :=
  (nervePullback_isLeftAdjoint f).isColimitDiagram_comp q hq

end

end HigherToposTheory.KanSliceBaseChange
