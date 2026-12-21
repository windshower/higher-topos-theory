module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
public import HigherToposTheory.Chapter4.RelativeColimitOverCone
public import Mathlib.CategoryTheory.ShrinkYoneda
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter4.PushoutPasting
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Relative left Kan extensions along full inclusions for coCartesian fibrations

[HTT Corollary 4.3.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=301)
(April 2017, printed pp. 283–284, PDF pp. 301–302) follows by lifting the
canonical base cone on each comma simplicial set and assembling those lifts
over the prescribed base map. Degreewise smallness of the source bounds the
size of the actual comma simplicial sets, even in a larger ambient universe.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.PointwiseKanExtension

private theorem small_of_mono {A B : SSet.{v}} (i : A ⟶ B) [Mono i]
    [hB : FunctorToTypes.Small.{u} B] : FunctorToTypes.Small.{u} A := by
  intro d
  let := hB d
  exact small_of_injective ((mono_iff_injective (i.app d)).1 inferInstance)

/-- The actual full subcategory of a degreewise small simplicial set is
degreewise small, by its inclusion. -/
theorem small_fullSubcategory {B : SSet.{v}} [FunctorToTypes.Small.{u} B]
    (P : ObjectProperty B.HomotopyCategory) :
    FunctorToTypes.Small.{u} (fullSubcategory B P : SSet.{v}) :=
  small_of_mono (fullSubcategory B P).ι

/-- An `n`-simplex of the actual slice over a vertex is an `(n+1)`-simplex
of the source with fixed last vertex. -/
theorem small_simplicialOvercategory_vertex {B : SSet.{v}} [hB : FunctorToTypes.Small.{u} B]
    (s : (Δ[0] : SSet.{v}) ⟶ B) : FunctorToTypes.Small.{u} (simplicialOvercategory s) := by
  intro d
  let e := simplicialOvercategorySimplexEquiv s d.unop
  let j := simplicialJoinStdIso.{v} d.unop.len 0
  let := hB (op ⦋d.unop.len + 0 + 1⦌)
  change Small.{u} ((simplicialOvercategory s).obj (op d.unop))
  apply small_of_injective (f := fun x ↦ SSet.yonedaEquiv (j.inv ≫ (e x).val))
  intro x y h
  exact e.injective (Subtype.ext ((cancel_epi j.inv).1 (SSet.yonedaEquiv.injective h)))

/-- The actual comma shape is degreewise small. Its projection to the slice
is a monomorphism because it is the pullback of the full inclusion. -/
theorem small_commaLink {B : SSet.{v}} [FunctorToTypes.Small.{u} B]
    (P : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) :
    FunctorToTypes.Small.{u} (commaLink P x) := by
  let s := SSet.yonedaEquiv.symm x
  let := small_simplicialOvercategory_vertex s
  exact small_of_mono (pullback.fst (simplicialOvercategoryProjection s) (fullSubcategory B P).ι)

/-- **HTT Corollary 4.3.2.14.** A coCartesian fibration whose fibers admit
`u`-small colimits and whose transports preserve them admits pointwise
relative left Kan extensions from full subcategories of a `u`-small source.
The source is represented by the original degreewise small simplicial set
`B` in the ambient universe `max u v`. The fiber and preservation hypotheses
are tested on lifts of shapes in `SSet.{u}`. The conclusion uses the actual
full inclusion and comma cones, and both triangles commute strictly. -/
theorem exists_pointwiseRelativeLeftKanExtension_of_isCocartesianFibration_of_small
    {B D E : SSet.{max u v}} [B.Quasicategory] [E.Quasicategory] [FunctorToTypes.Small.{u} B]
    (P : ObjectProperty B.HomotopyCategory) (F₀ : (fullSubcategory B P : SSet.{max u v}) ⟶ D)
    {p : D ⟶ E} (G : B ⟶ E) (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G)
    (hp : IsCocartesianFibration p)
    (hfibers : ∀ (s : (Δ[0] : SSet.{max u v}) ⟶ E) (K : SSet.{u})
        (a : (SSet.uliftFunctor.{v, u}).obj K ⟶ pullback p s),
      ∃ c : simplicialJoin ((SSet.uliftFunctor.{v, u}).obj K) Δ[0] ⟶ pullback p s,
        simplicialJoinInl ((SSet.uliftFunctor.{v, u}).obj K) Δ[0] ≫ c = a ∧ IsColimitDiagram c)
    (hpreserves : ∀ e : (Δ[1] : SSet.{max u v}) ⟶ E,
      ∃ t : RelativeColimitEdgeTransport.Transport p e (𝟙 (RelativeColimitEdgeTransport.endpointFiber p e 1)),
        ∀ (K : SSet.{u})
          (c : simplicialJoin ((SSet.uliftFunctor.{v, u}).obj K) Δ[0] ⟶
            RelativeColimitEdgeTransport.endpointFiber p e 1),
          IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram)) :
    ∃ F, IsPointwiseRelativeLeftKanExtension P F₀ p G F := by
  have hcat := SSet.categoricalFibrations_of_quasicategoryIsofibrations hp.quasicategoryIsofibrations
  apply (exists_pointwiseRelativeLeftKanExtension_iff P F₀ p G hcat h).2
  intro x
  let L := commaLink P x
  let : FunctorToTypes.Small.{u} L := small_commaLink P x
  let K := FunctorToTypes.shrink.{u} L
  let j := simplicialShrinkLiftIsoMax.{u, v} L
  have fiberColimits (s : (Δ[0] : SSet.{max u v}) ⟶ E) (a : L ⟶ pullback p s) :
      ∃ c : simplicialJoin L Δ[0] ⟶ pullback p s,
        simplicialJoinInl L Δ[0] ≫ c = a ∧ IsColimitDiagram c := by
    obtain ⟨c, hc, hcolim⟩ := hfibers s K (j.hom ≫ a)
    refine ⟨simplicialJoinBifunctor.map (j.inv ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫ c,
      ?_, (isColimitDiagram_iff_of_iso j.symm c).1 hcolim⟩
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hc, Iso.inv_hom_id_assoc]
  let a := linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ F₀
  have w : a ≫ p = simplicialJoinInl L Δ[0] ≫ inducedCommaCone P G x := by
    dsimp only [a, inducedCommaCone]
    rw [Category.assoc, h, linkEvaluation_inl_assoc]
  obtain ⟨c, hprefix, hbase, hcolimit⟩ := exists_relativeColimitDiagram_over_cone hp
    fiberColimits (fun e ↦ by
      obtain ⟨t, ht⟩ := hpreserves e
      refine ⟨t, fun c hc ↦ (isColimitDiagram_iff_of_iso j (c ≫ t.diagram)).2 ?_⟩
      rw [← Category.assoc]
      exact ht K _ ((isColimitDiagram_iff_of_iso j c).1 hc)) a (inducedCommaCone P G x) w
  exact ⟨c, hprefix, hbase, (isRelativeColimitDiagram_iff_rlp p c).2
    ((HigherToposTheory.isRelativeColimitDiagram_iff_shared p c).1 hcolimit)⟩

/-- The same-universe form, with colimits and their preservation for all
diagram shapes in the ambient universe. -/
theorem exists_pointwiseRelativeLeftKanExtension_of_isCocartesianFibration
    {B D E : SSet.{u}} [B.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D)
    {p : D ⟶ E} (G : B ⟶ E) (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G)
    (hp : IsCocartesianFibration p)
    (hfibers : ∀ (s : (Δ[0] : SSet.{u}) ⟶ E) (K : SSet.{u}) (a : K ⟶ pullback p s),
      ∃ c : simplicialJoin K Δ[0] ⟶ pullback p s,
        simplicialJoinInl K Δ[0] ≫ c = a ∧ IsColimitDiagram c)
    (hpreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ E,
      ∃ t : RelativeColimitEdgeTransport.Transport p e (𝟙 (RelativeColimitEdgeTransport.endpointFiber p e 1)),
        ∀ (K : SSet.{u}) (c : simplicialJoin K Δ[0] ⟶ RelativeColimitEdgeTransport.endpointFiber p e 1),
          IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram)) :
    ∃ F, IsPointwiseRelativeLeftKanExtension P F₀ p G F := by
  let : FunctorToTypes.Small.{u} B := fun _ ↦ small_self _
  exact exists_pointwiseRelativeLeftKanExtension_of_isCocartesianFibration_of_small.{u, u}
    P F₀ G h hp (fun s K ↦ hfibers s ((SSet.uliftFunctor.{u, u}).obj K)) (fun e ↦ by
      obtain ⟨t, ht⟩ := hpreserves e
      exact ⟨t, fun K ↦ ht ((SSet.uliftFunctor.{u, u}).obj K)⟩)

end HigherToposTheory.PointwiseKanExtension
