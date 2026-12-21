module

import all HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all HigherToposTheory.Chapter5.CoherentBoundaryHomotopy
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedChartBoundary

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open HigherToposTheory.CoherentBoundary HigherToposTheory.CoherentNerveBoundaryFillers
open HigherToposTheory.CoherentBoundaryHomotopy HigherToposTheory.RealizedCoherentBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RawFillerComparisons

universe u

noncomputable section

private abbrev NerveOf (D : SmallSimplicialCategory.{u}) := simplicialNerveFunctor.obj D
private abbrev th (m : ℕ) := cosimplicialThickening.{u}.obj ⦋m + 1⦌

theorem filler_chart {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (t : (Δ[m + 1] : SSet.{u}) ⟶ NerveOf D) :
    SSet.yonedaEquiv t =
      (coherentRealizationStdSimplexIso.app ⦋m + 1⦌).inv ≫ realizationFiller t := by
  have h := coherentRealizationAdjunction_generator (realizationFiller t) (𝟙 (Δ[m + 1] : SSet.{u}))
  rw [Equiv.apply_symm_apply, CategoryTheory.Functor.map_id] at h
  exact h.trans (congrArg ((coherentRealizationStdSimplexIso.app ⦋m + 1⦌).inv ≫ ·)
    (Category.id_comp _))

/-- The vertices of the original chart are the vertices of the given
boundary adjunct, including the marks of the long endpoint Hom. -/
theorem filler_vertex {m : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ NerveOf D} (t : NerveFillers f₀) (i : Fin (m+2)) :
    (SSet.yonedaEquiv t.val).obj (⟨ULift.up i⟩ : th m) =
      (boundaryAdjunct f₀).obj (boundaryVertex m i) := by
  have he := congrArg (fun (G : coherentRealization.obj (∂Δ[m+1] : SSet.{u}) ⟶ D) ↦
    G.obj (boundaryVertex m i)) (adjunct_restrict f₀ t)
  have hh := boundaryVertex_label.{u} m i
  rw [filler_chart]
  change (realizationFiller t.val).obj ((simplexChart m).inv.obj ⟨ULift.up i⟩) = _
  have h' : (simplexChart m).inv.obj (⟨ULift.up i⟩ : th m) =
      (inclusion m).obj (boundaryVertex m i) := by
    rw [← hh]
    exact congrArg (fun (e : coherentRealization.obj (Δ[m+1] : SSet.{u}) ⟶ _) ↦
      e.obj ((inclusion m).obj (boundaryVertex m i))) (simplexChart m).hom_inv_id
  rw [h']
  exact he

/-- The two original fillers have the same restriction to the path category
of the literal boundary. -/
theorem filler_boundary {m : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ NerveOf D} (t : NerveFillers f₀) :
    pathInclusion m ≫ SSet.yonedaEquiv t.val = modelBase (boundaryAdjunct f₀) := by
  rw [filler_chart]
  exact restrict_to_model (adjunct_restrict f₀ t)

/-- The long Hom of the standard chart is exactly the endpoint cube label
supplied by the Book's filler equivalence, with the boundary object transport. -/
theorem filler_endpoint {m : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ NerveOf D} (t : NerveFillers f₀) :
    let G := SSet.yonedaEquiv t.val
    (endpointFiller f₀ t).val = (endpointCubeIso m).inv ≫ G.map ⟨⊥⟩ ⟨⊤⟩ ≫
      eqToHom (homCongr (firstModelVertex m) (lastModelVertex m) (filler_boundary t)) := by
  let G := SSet.yonedaEquiv t.val
  have h : (simplexChart m).hom ≫ G = realizationFiller t.val := by
    rw [show G = SSet.yonedaEquiv t.val from rfl, filler_chart, Iso.hom_inv_id_assoc]
  have he : (⟨(simplexChart m).hom ≫ G, restrict_of_model (filler_boundary t)⟩ :
      RealizationFillers (boundaryAdjunct f₀)) = (adjunctEquiv f₀) t :=
    Subtype.ext h
  change (realizationEndpointMap f₀ ((adjunctEquiv f₀) t)).val = _
  rw [← he]
  exact realizationEndpointMap_model f₀ (filler_boundary t)

/-- The label of a chart whose long intervals stay on a cubical face
is identical for the two given raw fillers. -/
theorem boundary_chart_agreement {m d : ℕ} {D : SmallSimplicialCategory.{u}}
    {f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ NerveOf D} (f g : NerveFillers f₀)
    (A : BoundedCoordinateChart.Chart.{u} d (m + 1))
    (hA : BoundedChartBoundary.TakesBoundary A) :
    EnrichedFunctor.comp SSet (BoundedCoordinateChart.functor A)
      (SSet.yonedaEquiv f.val : th m ⟶ D) =
    EnrichedFunctor.comp SSet (BoundedCoordinateChart.functor A)
      (SSet.yonedaEquiv g.val : th m ⟶ D) := by
  let k : cosimplicialThickening.{u}.obj ⦋d⦌ ⟶ pathModel.{u} m :=
    BoundedChartBoundary.lift A hA
  have h : EnrichedFunctor.comp SSet k (pathInclusion m) =
      BoundedCoordinateChart.functor A := BoundedChartBoundary.lift_comp A hA
  have hfg : pathInclusion m ≫ (SSet.yonedaEquiv f.val : th m ⟶ D) =
      pathInclusion m ≫ (SSet.yonedaEquiv g.val : th m ⟶ D) :=
    (filler_boundary f).trans (filler_boundary g).symm
  have hf : EnrichedFunctor.comp SSet (BoundedCoordinateChart.functor A)
      (SSet.yonedaEquiv f.val : th m ⟶ D) =
      k ≫ pathInclusion m ≫ (SSet.yonedaEquiv f.val : th m ⟶ D) :=
    congrArg (fun v ↦ EnrichedFunctor.comp SSet v (SSet.yonedaEquiv f.val : th m ⟶ D)) h.symm
  have hg : k ≫ pathInclusion m ≫ (SSet.yonedaEquiv g.val : th m ⟶ D) =
      EnrichedFunctor.comp SSet (BoundedCoordinateChart.functor A)
        (SSet.yonedaEquiv g.val : th m ⟶ D) :=
    congrArg (fun v ↦ EnrichedFunctor.comp SSet v (SSet.yonedaEquiv g.val : th m ⟶ D)) h
  exact hf.trans ((congrArg (k ≫ ·) hfg).trans hg)

end

end RawFillerComparisons
