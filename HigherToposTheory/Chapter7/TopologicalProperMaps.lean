module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.UniversallyClosed

/-!
# Proper maps of topological spaces

[HTT Definition 7.3.1.14 and Remark 7.3.1.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=773).
The definition tests the literal projection in every pullback square. The
comparison with Mathlib's proper-map predicate retains the original continuous
map and its point fibers.
-/

public section

open CategoryTheory Limits Filter Topology

universe u

namespace HigherToposTheory.TopologicalProperMaps

variable {X Y Z W : TopCat.{u}}

noncomputable section

/-- **HTT Definition 7.3.1.14.** A continuous map is universally closed if each
of its base changes is closed. -/
@[expose]
def IsUniversallyClosed (f : X ⟶ Y) : Prop :=
  MorphismProperty.universally (fun _ _ (g : _ ⟶ _) ↦ IsClosedMap g : MorphismProperty TopCat.{u}) f

private theorem isProperMap_pullbackSubtype (p : X ⟶ Y) (g : Z ⟶ Y) (hp : IsProperMap p) :
    IsProperMap (TopCat.pullbackFst g p) := by
  let P := { t : Z × X // g t.1 = p t.2 }
  let first : P → Z := fun t ↦ t.1.1
  let second : P → X := fun t ↦ t.1.2
  refine isProperMap_iff_ultrafilter.2 ⟨(TopCat.pullbackFst g p).hom.continuous, ?_⟩
  intro F z hz
  have hComm : (p : X → Y) ∘ second = (g : Z → Y) ∘ first :=
    funext fun t ↦ t.2.symm
  have hMap : Tendsto p (Ultrafilter.map second F) (𝓝 (g z)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff, hComm]
    exact (g.hom.continuous.tendsto z).comp hz
  obtain ⟨x, hx, hF⟩ := (isProperMap_iff_ultrafilter.1 hp).2 hMap
  let t : P := ⟨(z, x), hx.symm⟩
  have hSecond : Tendsto second (F : Filter P) (𝓝 x) := by
    rw [Ultrafilter.coe_map] at hF
    exact hF
  have hPair : Tendsto (Subtype.val : P → Z × X) (F : Filter P) (𝓝 (z, x)) :=
    hz.prodMk_nhds hSecond
  have hInd : IsInducing (Subtype.val : P → Z × X) :=
    IsInducing.subtypeVal (t := { t : Z × X | g t.1 = p t.2 })
  have hAt : Tendsto (id : P → P) (F : Filter P) (𝓝 t) :=
    (hInd.tendsto_nhds_iff (f := id) (l := (F : Filter P)) (y := t)).2 hPair
  exact ⟨t, rfl, tendsto_id'.1 hAt⟩

/-- A proper map remains proper on the actual base-changed leg of any supplied
pullback square. -/
theorem isProperMap_of_isPullback {p : X ⟶ Y} {g : Z ⟶ Y}
    {p' : W ⟶ Z} {i : W ⟶ X} (h : IsPullback p' i g p) (hp : IsProperMap p) :
    IsProperMap p' := by
  have hModel : IsPullback (TopCat.pullbackFst g p) (TopCat.pullbackSnd g p) g p :=
    IsPullback.of_isLimit (TopCat.pullbackConeIsLimit g p)
  let e := h.isoIsPullback _ _ hModel
  have hLeg : e.hom ≫ TopCat.pullbackFst g p = p' := h.isoIsPullback_hom_fst _ _ hModel
  rw [← hLeg]
  exact (isProperMap_pullbackSubtype p g hp).comp (TopCat.homeoOfIso e).isProperMap

private def firstProjection (X T : TopCat.{u}) : TopCat.of (X × T) ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private def mapProduct (p : X ⟶ Y) (T : TopCat.{u}) :
    TopCat.of (X × T) ⟶ TopCat.of (Y × T) :=
  TopCat.ofHom ⟨Prod.map p id, p.hom.continuous.prodMap continuous_id⟩

private theorem mapProduct_isPullback (p : X ⟶ Y) (T : TopCat.{u}) :
    IsPullback (mapProduct p T) (firstProjection X T) (firstProjection Y T) p := by
  let w : CommSq (mapProduct p T) (firstProjection X T) (firstProjection Y T) p := ⟨rfl⟩
  apply IsPullback.of_isLimit' w
  apply PullbackCone.IsLimit.mk w.w
    (fun s ↦ TopCat.ofHom ⟨fun x ↦ (s.snd x, (s.fst x).2),
      s.snd.hom.continuous.prodMk (continuous_snd.comp s.fst.hom.continuous)⟩)
  · intro s
    apply TopCat.ext
    intro x
    exact Prod.ext (CategoryTheory.congr_fun s.condition x).symm rfl
  · intro s
    rfl
  · intro s m hFirst hSecond
    apply TopCat.ext
    intro x
    have hRight := congrArg (Prod.snd : Y × T → T) (CategoryTheory.congr_fun hFirst x)
    exact Prod.ext (CategoryTheory.congr_fun hSecond x) hRight

/-- HTT's base-change test is equivalent to Mathlib properness for the original
continuous map. -/
theorem isUniversallyClosed_iff_isProperMap (p : X ⟶ Y) :
    IsUniversallyClosed p ↔ IsProperMap p := by
  constructor
  · intro h
    let T : TopCat.{u} := TopCat.of (Filter X)
    have hc : IsClosedMap (mapProduct p T) :=
      h (firstProjection X T) (firstProjection Y T) (mapProduct p T) (mapProduct_isPullback p T)
    exact isProperMap_iff_isClosedMap_filter.2 ⟨p.hom.continuous, hc⟩
  · intro h _ _ i g p' hPullback
    exact (isProperMap_of_isPullback hPullback h).isClosedMap

/-- **HTT Remark 7.3.1.15.** A continuous map is universally closed exactly
when it is closed and all its point fibers are compact. -/
theorem isUniversallyClosed_iff_isClosedMap_and_compact_fibers (p : X ⟶ Y) :
    IsUniversallyClosed p ↔ IsClosedMap p ∧ ∀ y : Y, IsCompact (p ⁻¹' {y}) := by
  rw [isUniversallyClosed_iff_isProperMap, isProperMap_iff_isClosedMap_and_compact_fibers]
  exact and_iff_right p.hom.continuous

end

end HigherToposTheory.TopologicalProperMaps
