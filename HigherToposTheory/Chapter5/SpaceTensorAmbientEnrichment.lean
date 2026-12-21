module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter5.SpaceTensorEnrichedComparison
import all HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import HigherToposTheory.Chapter2.PathSpaceTruncation

/-!
# Fixed-source postcomposition in the ambient homotopy enrichment

For HTT Remark 5.5.1.7, the geometric localization of the strict cylinder
mapping fiber is isomorphic to the original enriched Hom of the quasicategory.
The comparison preserves postcomposition on the product of both Hom objects.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory
local notation "v" => SimplicialMap.homotopyEnrichmentVertex

/-- The original fixed-source postcomposition map, localized with its monoidal comparison. -/
@[expose] def geometricCylinderPostcomposition {C : SSet.{u}} [C.Quasicategory]
    (x y z : C _⦋0⦌) :
    (L).obj (cylinderMappingFiber x y) ⊗ (L).obj (cylinderMappingFiber y z) ⟶
      (L).obj (cylinderMappingFiber x z) :=
  Functor.LaxMonoidal.μ L _ _ ≫ (L).map (cylinderPostcomposition x y z)

private theorem geometric_map_eq {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : toKanHomotopyCategory.map f = toKanHomotopyCategory.map g) :
    (L).map f = (L).map g := by
  simpa only [localizedKanHomEquiv_map] using congrArg (localizedKanHomEquiv L X Y) h

private theorem geometricCylinderPostcomposition_map {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (x y z : C _⦋0⦌) :
    geometricCylinderPostcomposition x y z ≫ (L).map (cylinderMappingFiberMap f x z) =
      ((L).map (cylinderMappingFiberMap f x y) ⊗ₘ (L).map (cylinderMappingFiberMap f y z)) ≫
        geometricCylinderPostcomposition
          (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) (f.app (op ⦋0⦌) z) := by
  simp only [geometricCylinderPostcomposition, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_assoc, ← (L).map_comp, ← (L).map_comp,
    geometric_map_eq (cylinderPostcomposition_map f x y z)]

section Coherent

variable {E : SmallSimplicialCategory.{u}}
local notation "vtx" => coherentNerveVertexEquiv

private def coherentCylinderHomIso [(simplicialNerveFunctor.obj E).Quasicategory]
    (hE : ∀ a b : E, (a ⟶[SSet.{u}] b).KanComplex)
    (a b : simplicialGeometricHomotopyEnrichment E) :
    (a ⟶[H] b) ≅ (L).obj (cylinderMappingFiber ((vtx E).symm a) ((vtx E).symm b)) := by
  have h : simplicialGeometricWeakEquivalences (coherentHomToCylinder a b) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (coherentHomToRightMapping_geometric a b (hE a b))
      (rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence _ _)
  letI := Localization.inverts L simplicialGeometricWeakEquivalences _ h
  exact asIso ((L).map (coherentHomToCylinder a b))

private theorem coherentCylinderHomIso_comp [(simplicialNerveFunctor.obj E).Quasicategory]
    (hE : ∀ a b : E, (a ⟶[SSet.{u}] b).KanComplex)
    (a b c : simplicialGeometricHomotopyEnrichment E) :
    eComp H a b c ≫ (coherentCylinderHomIso hE a c).hom =
      ((coherentCylinderHomIso hE a b).hom ⊗ₘ (coherentCylinderHomIso hE b c).hom) ≫
        geometricCylinderPostcomposition ((vtx E).symm a) ((vtx E).symm b) ((vtx E).symm c) := by
  change (Functor.LaxMonoidal.μ L _ _ ≫
    (L).map (eComp SSet.{u} (show E from a) (show E from b) (show E from c))) ≫
    (L).map (coherentHomToCylinder a c) =
      ((L).map (coherentHomToCylinder a b) ⊗ₘ (L).map (coherentHomToCylinder b c)) ≫
        geometricCylinderPostcomposition ((vtx E).symm a) ((vtx E).symm b) ((vtx E).symm c)
  simp only [geometricCylinderPostcomposition, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_assoc, ← (L).map_comp, ← (L).map_comp,
    geometric_map_eq (cylinderPostcomposition_coherent a b c)]

private def coherentCylinderHomIsoAt [(simplicialNerveFunctor.obj E).Quasicategory]
    (hE : ∀ a b : E, (a ⟶[SSet.{u}] b).KanComplex)
    {a b : simplicialGeometricHomotopyEnrichment E}
    {x y : (simplicialNerveFunctor.obj E) _⦋0⦌}
    (hx : (vtx E).symm a = x) (hy : (vtx E).symm b = y) :
    (a ⟶[H] b) ≅ (L).obj (cylinderMappingFiber x y) :=
  (coherentCylinderHomIso hE a b).trans
    (eqToIso (congrArg₂ (fun x y ↦ (L).obj (cylinderMappingFiber x y)) hx hy))

private theorem coherentCylinderHomIsoAt_comp [(simplicialNerveFunctor.obj E).Quasicategory]
    (hE : ∀ a b : E, (a ⟶[SSet.{u}] b).KanComplex)
    {a b c : simplicialGeometricHomotopyEnrichment E}
    {x y z : (simplicialNerveFunctor.obj E) _⦋0⦌}
    (hx : (vtx E).symm a = x) (hy : (vtx E).symm b = y) (hz : (vtx E).symm c = z) :
    eComp H a b c ≫ (coherentCylinderHomIsoAt hE hx hz).hom =
      ((coherentCylinderHomIsoAt hE hx hy).hom ⊗ₘ (coherentCylinderHomIsoAt hE hy hz).hom) ≫
        geometricCylinderPostcomposition x y z := by
  subst x y z
  simpa only [coherentCylinderHomIsoAt, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
    Category.comp_id] using coherentCylinderHomIso_comp hE a b c

end Coherent

section Ambient

variable {C : SSet.{u}}

local notation "E" => realizationSingularCategory

private abbrev ambientUnit (C : SSet.{u}) : C ⟶ simplicialNerveFunctor.obj (E C) :=
  topologicalCoherentRealizationAdjunction.unit.app C

local notation "j" => ambientUnit

private abbrev ambientUnitVertex {C : SSet.{u}} (x : C _⦋0⦌) :
    (simplicialNerveFunctor.obj (E C)) _⦋0⦌ :=
  (j C).app (op ⦋0⦌) x

private instance ambientNerve_quasicategory (C : SSet.{u}) :
    (simplicialNerveFunctor.obj (realizationSingularCategory C)).Quasicategory :=
  (topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence C).1

private abbrev ambientEnrichedFunctor (C : SSet.{u}) :
    EnrichedFunctor H (SimplicialMap.homotopyEnrichment C)
      (simplicialGeometricHomotopyEnrichment (E C)) :=
  simplicialGeometricHomotopyFunctor
    ((coherentRealization.map (j C)).comp SSet.{u} (coherentRealizationAdjunction.counit.app (E C)))

private theorem ambientEnrichedFunctor_vertex (x : C _⦋0⦌) :
    (ambientEnrichedFunctor C).obj (v C x) =
      coherentNerveVertexEquiv (E C) (ambientUnitVertex x) := by
  rw [coherentNerveVertexEquiv_apply]
  change (coherentRealizationAdjunction.counit.app (E C)).obj
    ((coherentRealization.map (j C)).obj (v C x)) = _
  rw [RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso]

private theorem ambientEnrichedFunctor_fullyFaithful :
    EnrichedEquivalence.FullyFaithful (ambientEnrichedFunctor C) := by
  let G := coherentRealization.map (j C)
  let F := coherentRealizationAdjunction.counit.app (E C)
  let : ∀ a b : E C, (a ⟶[SSet.{u}] b).KanComplex := realizationSingularCategory_kan C
  have hj := (topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence C).2
  have hG := (EnrichedEquivalence.isEquivalence_iff _).1 hj |>.1
  have hF := (EnrichedEquivalence.isEquivalence_iff _).1
    (coherentNerveCounit_isGeometricEquivalence (E C)) |>.1
  intro a b
  change IsIso ((L).map (G.map a b ≫ F.map (G.obj a) (G.obj b)))
  rw [(L).map_comp]
  let : IsIso ((L).map (G.map a b)) := hG a b
  let : IsIso ((L).map (F.map (G.obj a) (G.obj b))) := hF (G.obj a) (G.obj b)
  infer_instance

private def unitCylinderHomIso [C.Quasicategory] (x y : C _⦋0⦌) :
    (L).obj (cylinderMappingFiber x y) ≅
      (L).obj (cylinderMappingFiber (ambientUnitVertex x) (ambientUnitVertex y)) := by
  have hj := (topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence C).2
  have hFF := (SimplicialMap.isGeometricEquivalence_iff (j C)).1 hj |>.1
  have hRight :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      (j C)).1 hFF x y
  have h := (geometric_cylinderMappingFiberMap_iff (j C) x y).2
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hRight)
  letI := Localization.inverts L simplicialGeometricWeakEquivalences _ h
  exact asIso ((L).map (cylinderMappingFiberMap (j C) x y))

private theorem ambientEnrichedFunctor_nerveVertex (x : C _⦋0⦌) :
    (coherentNerveVertexEquiv (E C)).symm ((ambientEnrichedFunctor C).obj (v C x)) =
      ambientUnitVertex x := by
  rw [ambientEnrichedFunctor_vertex, Equiv.symm_apply_apply]

private def ambientHomToUnitCylinder (x y : C _⦋0⦌) :
    (v C x ⟶[H] v C y) ≅
      (L).obj (cylinderMappingFiber (ambientUnitVertex x) (ambientUnitVertex y)) :=
  (EnrichedEquivalence.homIso (ambientEnrichedFunctor C) ambientEnrichedFunctor_fullyFaithful
    (v C x) (v C y)).trans
    (coherentCylinderHomIsoAt (realizationSingularCategory_kan C)
      (ambientEnrichedFunctor_nerveVertex x) (ambientEnrichedFunctor_nerveVertex y))

private theorem ambientHomToUnitCylinder_comp (x y z : C _⦋0⦌) :
    eComp H (v C x) (v C y) (v C z) ≫ (ambientHomToUnitCylinder x z).hom =
      ((ambientHomToUnitCylinder x y).hom ⊗ₘ (ambientHomToUnitCylinder y z).hom) ≫
        geometricCylinderPostcomposition (ambientUnitVertex x) (ambientUnitVertex y)
          (ambientUnitVertex z) := by
  let F := ambientEnrichedFunctor C
  change eComp H (v C x) (v C y) (v C z) ≫ (F.map (v C x) (v C z) ≫ _) =
    ((F.map (v C x) (v C y) ≫ _) ⊗ₘ (F.map (v C y) (v C z) ≫ _)) ≫ _
  rw [← Category.assoc, F.map_comp, Category.assoc,
    coherentCylinderHomIsoAt_comp, tensorHom_comp_tensorHom_assoc]

/-- The actual enriched Hom in `hC` compared with the geometric class of the
strict fixed-endpoint cylinder. The zigzag passes through the original Homs of
the realization–singular category and the cylinder map of the topological unit. -/
def ambientEnrichedHomIso [C.Quasicategory] (x y : C _⦋0⦌) :
    (v C x ⟶[H] v C y) ≅ (L).obj (cylinderMappingFiber x y) :=
  (ambientHomToUnitCylinder x y).trans (unitCylinderHomIso x y).symm

private theorem ambientEnrichedHomIso_hom_comp_unit [C.Quasicategory] (x y : C _⦋0⦌) :
    (ambientEnrichedHomIso x y).hom ≫ (unitCylinderHomIso x y).hom =
      (ambientHomToUnitCylinder x y).hom := by
  simp [ambientEnrichedHomIso]

/-- The comparison intertwines the original enriched composition of `hC`
with fixed-source cylinder postcomposition on the full tensor of the two
enriched Hom objects in the geometric homotopy category. -/
theorem ambientEnrichedHomIso_comp [C.Quasicategory] (x y z : C _⦋0⦌) :
    eComp H (v C x) (v C y) (v C z) ≫ (ambientEnrichedHomIso x z).hom =
      ((ambientEnrichedHomIso x y).hom ⊗ₘ (ambientEnrichedHomIso y z).hom) ≫
        geometricCylinderPostcomposition x y z := by
  apply (cancel_mono (unitCylinderHomIso x z).hom).1
  simp only [Category.assoc, ambientEnrichedHomIso_hom_comp_unit]
  change _ = _ ≫ geometricCylinderPostcomposition x y z ≫
    (L).map (cylinderMappingFiberMap (j C) x z)
  rw [geometricCylinderPostcomposition_map, tensorHom_comp_tensorHom_assoc]
  change _ = ((_ ≫ (unitCylinderHomIso x y).hom) ⊗ₘ (_ ≫ (unitCylinderHomIso y z).hom)) ≫ _
  rw [ambientEnrichedHomIso_hom_comp_unit, ambientEnrichedHomIso_hom_comp_unit]
  exact ambientHomToUnitCylinder_comp x y z

end Ambient

end

end HigherToposTheory
