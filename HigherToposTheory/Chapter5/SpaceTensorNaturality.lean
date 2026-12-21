module

public import HigherToposTheory.Chapter5.SpaceTensorInput
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-!
# The shape action on the original space tensors

The shape restriction maps act naturally on the input functors and
factor through the geometric localization at the small shape universe.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.SpaceTensor

noncomputable section

variable {A K C : SSet.{u}} [C.Quasicategory]

private theorem inputShapeComparison_id (t : ∀ x : C _⦋0⦌, SpaceTensor C x K) :
    inputShapeComparison t t (𝟙 K) = 𝟙 _ := by
  apply NatTrans.ext
  funext q
  induction q using SSet.HomotopyCategory.rec with
  | mk x =>
    rw [inputShapeComparison_app_mk, NatTrans.id_app]
    exact (t x).map_id

private theorem inputShapeComparison_comp {J : SSet.{u}}
    (r : ∀ x : C _⦋0⦌, SpaceTensor C x A) (s : ∀ x : C _⦋0⦌, SpaceTensor C x K)
    (t : ∀ x : C _⦋0⦌, SpaceTensor C x J) (k : A ⟶ K) (l : K ⟶ J) :
    inputShapeComparison r t (k ≫ l) = inputShapeComparison r s k ≫ inputShapeComparison s t l := by
  apply NatTrans.ext
  funext q
  induction q using SSet.HomotopyCategory.rec with
  | mk x =>
    simp only [NatTrans.comp_app, inputShapeComparison_app_mk]
    exact SpaceTensor.map_comp (r x) (s x) (t x) k l

private theorem inputShapeComparison_isIso (s : ∀ x : C _⦋0⦌, SpaceTensor C x A)
    (t : ∀ x : C _⦋0⦌, SpaceTensor C x K) (k : A ⟶ K) (hk : simplicialGeometricWeakEquivalences k) :
    IsIso (inputShapeComparison s t k) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro q
  induction q using SSet.HomotopyCategory.rec with
  | mk x =>
    rw [inputShapeComparison_app_mk]
    exact isIso_map_of_weakEquivalence (s x) (t x) k hk

section SmallShapeAction

universe v

variable {D : SSet.{max u v}} [D.Quasicategory]

set_option maxHeartbeats 300000 in
/-- Lift each small indexing shape and take its actual constant colimit.
The original structure maps in both inputs define this functor into
endofunctors of the input's homotopy category. -/
@[expose] def smallShapeAction (hD : PresheafAmbient.AdmitsSmallColimits.{u, max u v} D) :
    SSet.{u} ⥤ (D.HomotopyCategory ⥤ D.HomotopyCategory) where
  obj K := inputFunctor (fun x ↦ ofLiftedShape hD x K)
  map k := inputShapeComparison _ _ (SSet.uliftFunctor.{v, u}.map k)
  map_id K := by
    rw [(SSet.uliftFunctor.{v, u}).map_id]
    exact inputShapeComparison_id _
  map_comp k l := by
    rw [(SSet.uliftFunctor.{v, u}).map_comp]
    exact inputShapeComparison_comp _ _ _ _ _

private theorem smallShapeAction_inverts (hD : PresheafAmbient.AdmitsSmallColimits.{u, max u v} D) :
    simplicialGeometricWeakEquivalences.IsInvertedBy (smallShapeAction hD) := by
  intro A B k hk
  change IsIso (inputShapeComparison (fun x ↦ ofLiftedShape hD x A)
    (fun x ↦ ofLiftedShape hD x B) (SSet.uliftFunctor.{v, u}.map k))
  exact inputShapeComparison_isIso (fun x ↦ ofLiftedShape hD x A)
    (fun x ↦ ofLiftedShape hD x B) (SSet.uliftFunctor.{v, u}.map k)
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, v} k).2 hk)

/-- The two-variable tensor operation is functorial in small spaces
after geometrically localizing the indexing simplicial sets. -/
def smallShapeHomotopyAction (hD : PresheafAmbient.AdmitsSmallColimits.{u, max u v} D) :
    KanHomotopyCategory.{u} ⥤ (D.HomotopyCategory ⥤ D.HomotopyCategory) :=
  Localization.lift (smallShapeAction hD) (smallShapeAction_inverts hD) toKanHomotopyCategory

/-- On the original simplicial indexing maps the localized action agrees
with the actual shape restrictions. -/
def smallShapeHomotopyActionFactors
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, max u v} D) :
    toKanHomotopyCategory ⋙ smallShapeHomotopyAction hD ≅ smallShapeAction hD :=
  Localization.fac _ _ _

end SmallShapeAction

end

end HigherToposTheory.SpaceTensor
