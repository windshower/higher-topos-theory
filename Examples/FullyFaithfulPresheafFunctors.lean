module

import HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import HigherToposTheory.Chapter5.AdjointColimitPreservation

open CategoryTheory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace FullyFaithfulPresheafFunctorsExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev zero : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev one : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def lower (X : SSet.{v}) : (SSet.uliftFunctor.{0,v}.obj X) ≅ X :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (fun _ ↦ rfl)

private abbrev F : PresheafAmbient.presheaves.{0,0} I ⟶ printedPresheaves I :=
  (lower (printedPresheaves I)).hom

private theorem compact (a : I _⦋0⦌) :
    IsCompletelyCompact.{0} ((PresheafAmbient.yoneda.{0,0} I ≫ F).app (op ⦋0⦌)
      (ULift.up (ULift.up a))) :=
  isCompletelyCompact_printedYonedaVertex a

private theorem fullyFaithfulRestriction :
    SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{0,0} I ≫ F) := by
  let J := SSet.uliftFunctor.{1,0}.obj I
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : J.Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  let : (SSet.uliftFunctor.{0,1}.obj J).Quasicategory := (quasicategory_ulift_iff J).2 inferInstance
  have h : PresheafAmbient.yoneda.{0,0} I ≫ F = (lower J).hom ≫ printedYonedaEmbedding I := rfl
  have hl : SimplicialMap.IsFullyFaithful (lower J).hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (categoricalEquivalences.of_isIso _))).1
  rw [h]
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
  have h₁ := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hl x y
  have h₂ := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
    (printedYonedaEmbedding_isFullyFaithful I) ((lower J).hom.app (op ⦋0⦌) x)
      ((lower J).hom.app (op ⦋0⦌) y)
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (((lower J).hom ≫ printedYonedaEmbedding I).app (op ⦋0⦌) x)
    (((lower J).hom ≫ printedYonedaEmbedding I).app (op ⦋0⦌) y)
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  apply isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse h₁)
    (simplicialGeometricWeakEquivalences_of_homotopyInverse h₂)

private theorem outputs_ne : printedYonedaVertex zero ≠ printedYonedaVertex one := by
  intro h
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let j := printedYonedaEmbedding I
  let : (SSet.uliftFunctor.{1,0}.obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  obtain ⟨hj⟩ := (printedYonedaEmbedding_isFullyFaithful I).ordinary
  have he : (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up one)) =
      (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up zero)) :=
    congrArg HomotopyCategory.mk h.symm
  obtain ⟨g, _⟩ := exists_edge_of_homotopyCategory_hom (hj.preimage (eqToHom he))
  have hsrc : g.edge.down 0 = 1 := congrArg (fun v : (SSet.uliftFunctor.{1,0}.obj I) _⦋0⦌ ↦ v.down 0) g.src_eq
  have htgt : g.edge.down 1 = 0 := congrArg (fun v : (SSet.uliftFunctor.{1,0}.obj I) _⦋0⦌ ↦ v.down 0) g.tgt_eq
  have hle := stdSimplex.monotone_apply g.edge.down (show (0 : Fin 2) ≤ 1 by decide)
  change (g.edge.down 0 : Fin 2) ≤ g.edge.down 1 at hle
  rw [hsrc, htgt] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

/-- The supplied functor removes the ambient lift and distinguishes the two
walking-arrow representables. The comparison uses that functor's actual map. -/
example :
    let X : (PresheafAmbient.presheaves.{0,0} I) _⦋0⦌ := ULift.up (printedYonedaVertex zero)
    let Y : (PresheafAmbient.presheaves.{0,0} I) _⦋0⦌ := ULift.up (printedYonedaVertex one)
    F.app (op ⦋0⦌) X ≠ F.app (op ⦋0⦌) Y ∧
      simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap F X Y) := by
  exact ⟨outputs_ne, geometric_rightMappingSpaceMap_presheafFunctor I F
    (fun q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso F) q).2 hq)
    fullyFaithfulRestriction compact _ _⟩

end
end FullyFaithfulPresheafFunctorsExamples
