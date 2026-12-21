module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.RawEdgeCone
import all HigherToposTheory.Chapter5.RawCoherentBoundary.PairedCylinderGluing
import all HigherToposTheory.Chapter5.CoherentBoundaryHomotopy

open CategoryTheory EnrichedCategory HomotopicalAlgebra HigherToposTheory Limits MorphismProperty SSet
open HigherToposTheory.CoherentBoundaryAttachment HigherToposTheory.CoherentBoundaryHomotopy
open HigherToposTheory.CoherentNerveBoundaryFillers
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RawCylinderTransfer

universe u

noncomputable section

private abbrev N (D : SmallSimplicialCategory.{u}) := simplicialNerveFunctor.obj D
private abbrev B (m : ℕ) := simplicialCube.{u} m
private abbrev C (m : ℕ) := (simplicialCubeBoundary.{u} m : SSet.{u})
private abbrev dB (m : ℕ) : C.{u} m ⟶ B.{u} m := (simplicialCubeBoundary m).ι
private abbrev delta (m : ℕ) := (Δ[m+1] : SSet.{u})
private abbrev dD (m : ℕ) : (∂Δ[m+1] : SSet.{u}) ⟶ delta.{u} m := (boundary (m+1)).ι

/-- The common boundary and terminal cone of a simplicial shape from which
to form a raw relative cylinder. The label maps in the transfer theorem
are checked on these two pieces. -/
structure Shape (m : ℕ) where
  total : SSet.{u}
  common : SSet.{u}
  fromBoundaryCone : rightMappingCone (C.{u} m) ⟶ common
  mono_fromBoundaryCone : Mono fromBoundaryCone
  commonInclusion : common ⟶ total
  coneInclusion : rightMappingCone (B.{u} m) ⟶ total
  overlap : fromBoundaryCone ≫ commonInclusion = rightMappingConeMap (dB m) ≫ coneInclusion
  gluedAnodyne : innerAnodyneExtensions (pushout.desc commonInclusion coneInclusion overlap)
  boundary : (∂Δ[m+1] : SSet.{u}) ⟶ common
  sectionMap : delta.{u} m ⟶ total
  projection : total ⟶ delta.{u} m
  projectionEquivalence : categoricalEquivalences projection
  section_projection : sectionMap ≫ projection = 𝟙 _
  section_boundary : boundary ≫ commonInclusion = dD m ≫ sectionMap
  colorEdge : rightMappingCone (Δ[0] : SSet.{u}) ⟶ delta.{u} m
  cone_projection : coneInclusion ≫ projection =
    rightMappingConeMap (stdSimplex.isTerminalObj₀.from (B.{u} m)) ≫ colorEdge

private abbrev firstObj {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D) := (boundaryAdjunct f₀).obj (boundaryFirst m)

private abbrev lastObj {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D) := (boundaryAdjunct f₀).obj (boundaryLast m)

private theorem coneMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    rightMappingConeMap f ≫ rightMappingConeMap g = rightMappingConeMap (f ≫ g) :=
  (RawEdgeCone.coneFunctor.map_comp f g).symm

/-- Transfer any geometric cylinder on the actual endpoint label, using
a shape with common boundary and terminal cone charts. The target is the
raw nerve and the two sections are the original specified fillers. -/
theorem transfer {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (f₀ : (∂Δ[m+1] : SSet.{u}) ⟶ N D) (f g : NerveFillers f₀)
    (S : Shape.{u} m) (T₀ T₁ : S.total ⟶ N D) (V : S.common ⟶ N D)
    (hT₀ : S.sectionMap ≫ T₀ = f.val) (hT₁ : S.sectionMap ≫ T₁ = g.val)
    (hV₀ : S.commonInclusion ≫ T₀ = V) (hV₁ : S.commonInclusion ≫ T₁ = V)
    (hE₀ : S.coneInclusion ≫ T₀ = RawEdgeCone.coneLabel (firstObj f₀) (lastObj f₀)
      (endpointFiller f₀ f).val)
    (hE₁ : S.coneInclusion ≫ T₁ = RawEdgeCone.coneLabel (firstObj f₀) (lastObj f₀)
      (endpointFiller f₀ g).val)
    (H : RelativeLeftHomotopy simplicialGeometricWeakEquivalences (dB m)
      (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val) :
    RelativeLeftHomotopy categoricalEquivalences (dD m) f₀ f.val g.val := by
  obtain ⟨P, b, K, hp, hb₀, hb₁, hbK⟩ := H
  let r₀ := rightMappingConeMap P.i₀
  let r₁ := rightMappingConeMap P.i₁
  let q := rightMappingConeMap b
  let E := rightMappingConeMap (dB m)
  have hq₀ : E ≫ r₀ = q := by
    rw [coneMap_comp]
    exact congrArg rightMappingConeMap hb₀
  have hq₁ : E ≫ r₁ = q := by
    rw [coneMap_comp]
    exact congrArg rightMappingConeMap hb₁
  have : simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have wi₀ := simplicialGeometricWeakEquivalences.of_postcomp _ _ hp
    (P.i₀_π.symm ▸ simplicialGeometricWeakEquivalences.id_mem _)
  have wr₀ : categoricalEquivalences r₀ := RawEdgeCone.categorical_rightMappingConeMap _ wi₀
  let z : rightMappingCone P.I ⟶ delta m :=
    rightMappingConeMap (stdSimplex.isTerminalObj₀.from P.I) ≫ S.colorEdge
  let L := RawEdgeCone.coneLabel (firstObj f₀) (lastObj f₀) K.h
  have hz (r : B m ⟶ P.I) :
      rightMappingConeMap r ≫ z = S.coneInclusion ≫ S.projection := by
    change rightMappingConeMap r ≫ rightMappingConeMap (stdSimplex.isTerminalObj₀.from P.I) ≫
      S.colorEdge = _
    rw [← Category.assoc, coneMap_comp, S.cone_projection,
      stdSimplex.isTerminalObj₀.hom_ext (r ≫ _) (stdSimplex.isTerminalObj₀.from (B m))]
  have hL₀ : r₀ ≫ L = S.coneInclusion ≫ T₀ := by
    change rightMappingConeMap P.i₀ ≫ RawEdgeCone.coneLabel (firstObj f₀) (lastObj f₀) K.h = _
    rw [RawEdgeCone.coneLabel_naturality, K.h₀, hE₀]
  have hL₁ : r₁ ≫ L = S.coneInclusion ≫ T₁ := by
    change rightMappingConeMap P.i₁ ≫ RawEdgeCone.coneLabel (firstObj f₀) (lastObj f₀) K.h = _
    rw [RawEdgeCone.coneLabel_naturality, K.h₁, hE₁]
  have hV : S.fromBoundaryCone ≫ V = q ≫ L := by
    rw [← hV₀, ← Category.assoc, S.overlap, Category.assoc, ← hL₀,
      ← Category.assoc E, hq₀]
  let := S.mono_fromBoundaryCone
  have result := PairedCylinderGluing.of_replaced_subobject S.fromBoundaryCone E q r₀ r₁ hq₀ hq₁
    wr₀ (x := S.commonInclusion) (y := S.coneInclusion) S.overlap S.gluedAnodyne (dD m) S.sectionMap
    S.projection S.projectionEquivalence S.section_projection S.boundary S.section_boundary z
    (hz P.i₀) (hz P.i₁) L V hV T₀ T₁ hV₀ hV₁ hL₀.symm hL₁.symm
  rw [hT₀, hT₁, f.prop] at result
  exact result

end

end RawCylinderTransfer
