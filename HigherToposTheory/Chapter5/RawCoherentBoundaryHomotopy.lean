module

public import HigherToposTheory.Chapter5.CoherentBoundaryHomotopy

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinRawLabels
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinShape
import all HigherToposTheory.Chapter5.RawCoherentBoundary.RawEdgeCone

/-!
# Relative homotopies of the specified raw coherent nerve fillers

[HTT Lemma 5.4.1.1, April 9, 2017, printed p. 419](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=437).
The reverse direction replaces the terminal cone on the actual endpoint
cube by the cone on the supplied geometric cylinder. Two inner-anodyne
attachments recover the exact given simplex fillers.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory SSet
open HigherToposTheory.CoherentNerveBoundaryFillers
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.CoherentBoundaryHomotopy

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The supplied geometric endpoint homotopy produces a Joyal left
homotopy of the original fillers relative to their common boundary. -/
theorem nerve_relativeLeftHomotopy_of_endpoint_raw {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (f g : NerveFillers f₀)
    (h : RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
      (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val) :
    RelativeLeftHomotopy categoricalEquivalences (boundary (m+1)).ι f₀ f.val g.val := by
  by_cases hm : 0 < m
  · let S := BoundedJoinShape.shape.{u} m hm
    let T₀ := BoundedJoinRawLabels.rawLabel f
    let T₁ := BoundedJoinRawLabels.rawLabel g
    apply RawCylinderTransfer.transfer f₀ f g S T₀ T₁ (S.commonInclusion ≫ T₀)
    · exact BoundedJoinRawLabels.rawLabel_section f
    · exact BoundedJoinRawLabels.rawLabel_section g
    · rfl
    · exact (BoundedJoinRawLabels.rawLabel_common hm f g).symm
    · exact BoundedJoinRawLabels.rawLabel_cone f
    · exact BoundedJoinRawLabels.rawLabel_cone g
    · exact h
  · have hz : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    exact (RawEdgeCone.raw_nerve_edge_relativeLeftHomotopy_iff_endpoint f₀ f g).2 h

/-- The raw coherent nerve and the actual endpoint cube have the same
relative model-cylinder relation on the specified fillers. -/
theorem nerve_relativeLeftHomotopy_iff_endpoint_raw {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (f g : NerveFillers f₀) :
    RelativeLeftHomotopy categoricalEquivalences (boundary (m+1)).ι f₀ f.val g.val ↔
      RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
        (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val :=
  ⟨endpoint_relativeLeftHomotopy_of_nerve f₀ f g, nerve_relativeLeftHomotopy_of_endpoint_raw f₀ f g⟩

end

end HigherToposTheory.CoherentBoundaryHomotopy
