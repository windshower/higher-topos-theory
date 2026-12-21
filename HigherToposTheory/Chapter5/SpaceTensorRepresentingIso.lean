module

public import HigherToposTheory.Chapter5.SpaceTensorAmbientEnrichment
public import HigherToposTheory.Chapter5.SpaceTensorTargetNaturality
import all HigherToposTheory.Chapter5.SpaceTensorAmbientEnrichment

/-!
# The enriched representing isomorphism of a space tensor

[HTT Remark 5.5.1.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=478)
uses the entire enriched Hom in the variable tested by the tensor.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory
local notation "v" => SimplicialMap.homotopyEnrichmentVertex

variable {K C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}

private def apexLeftToCylinderIso (a z : C _⦋0⦌) :
    (L).obj (leftMappingSpace a z) ≅ (L).obj (cylinderMappingFiber a z) := by
  let := Localization.inverts L simplicialGeometricWeakEquivalences
    (leftMappingSpaceToCylinderFiber a z)
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions a z).2)
  exact asIso ((L).map (leftMappingSpaceToCylinderFiber a z))

private def apexHomIso (a z : C _⦋0⦌) :
    (v C a ⟶[H] v C z) ≅ (L).obj (leftMappingSpace a z) :=
  ambientEnrichedHomIso a z ≪≫ (apexLeftToCylinderIso a z).symm

private theorem apexHomIso_hom_comp (a z : C _⦋0⦌) :
    (apexHomIso a z).hom ≫ (L).map (leftMappingSpaceToCylinderFiber a z) =
      (ambientEnrichedHomIso a z).hom := by
  change _ ≫ (apexLeftToCylinderIso a z).hom = _
  simp [apexHomIso]

/-- The representing isomorphism in the original H-enriched homotopy
category, with its codomain computed by the actual simplicial exponential. -/
def SpaceTensor.enrichedMappingSpaceIso (t : SpaceTensor C x K) (z : C _⦋0⦌) :
    (v C t.apex ⟶[H] v C z) ≅ (L).obj ((ihom K).obj (cylinderMappingFiber x z)) := by
  let f := constantConeMappingSpaceComposition t.cone t.diagram z
  have h : IsIso (toKanHomotopyCategory.map f) := by
    rw [← t.mappingSpaceIso_hom]
    infer_instance
  let := Localization.inverts L simplicialGeometricWeakEquivalences f
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 h)
  exact apexHomIso t.apex z ≪≫ asIso ((L).map f)

/-- Transport on the full original left mapping object becomes enriched
postcomposition under its comparison with the original enriched Hom. -/
private theorem apexHomIso_comp (t : SpaceTensor C x K) (z w : C _⦋0⦌) :
    eComp H (v C t.apex) (v C z) (v C w) ≫ (apexHomIso t.apex w).hom =
      ((apexHomIso t.apex z).hom ⊗ₘ (ambientEnrichedHomIso z w).hom) ≫
        Functor.LaxMonoidal.μ L _ _ ≫ (L).map (t.apexPostcomposition z w) := by
  let i := apexLeftToCylinderIso t.apex w
  apply (cancel_mono i.hom).1
  change _ ≫ (L).map (leftMappingSpaceToCylinderFiber _ _) =
    _ ≫ (L).map (leftMappingSpaceToCylinderFiber _ _)
  simp only [Category.assoc, apexHomIso_hom_comp]
  rw [← Functor.map_comp, geometric_map_eq (t.apexPostcomposition_cylinder z w), Functor.map_comp]
  rw [ambientEnrichedHomIso_comp, geometricCylinderPostcomposition]
  rw [← Functor.LaxMonoidal.μ_natural_assoc]
  rw [tensorHom_comp_tensorHom_assoc, apexHomIso_hom_comp, (L).map_id, Category.comp_id]

/-- The representing isomorphism is natural for enriched postcomposition
on the full source and testing Hom objects. Its right side is the actual
cotensor action, computed by uncurrying the original family of lifts. -/
theorem SpaceTensor.enrichedMappingSpaceIso_comp (t : SpaceTensor C x K) (z w : C _⦋0⦌) :
    eComp H (v C t.apex) (v C z) (v C w) ≫ (t.enrichedMappingSpaceIso w).hom =
      ((t.enrichedMappingSpaceIso z).hom ⊗ₘ (ambientEnrichedHomIso z w).hom) ≫
        Functor.LaxMonoidal.μ L _ _ ≫ (L).map (cotensorPostcomposition K x z w) := by
  have h := t.apexPostcomposition_mappingSpaceIso z w
  rw [t.mappingSpaceIso_hom, ← Functor.map_comp] at h
  have he := geometric_map_eq h
  change _ ≫ ((apexHomIso t.apex w).hom ≫ (L).map
      (constantConeMappingSpaceComposition t.cone t.diagram w)) =
    ((_ ≫ (L).map (constantConeMappingSpaceComposition t.cone t.diagram z)) ⊗ₘ _) ≫ _
  rw [← Category.assoc, apexHomIso_comp]
  simp only [Category.assoc]
  rw [← Functor.map_comp, he, Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc]
  rw [tensorHom_comp_tensorHom_assoc, (L).map_id, Category.comp_id]

end

end HigherToposTheory
