module

import HigherToposTheory.Chapter2.InitialFinalObjects
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import LeanFormalizations.Quasicategories.InitialObjects

/-!
# Relations in a free cocompletion

If `C` already admits the colimits indexed by `𝒦`, then the identity of `C` freely adjoins
them subject to the relation that all existing `𝒦`-indexed colimit diagrams stay colimit
diagrams. The relations are needed: for the empty shape and the point, the identity has the
property with this collection of diagrams and fails it with no relations, since a functor from
the point to `Δ[1]` need not hit the initial vertex.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (isInitial_iff_boundary)
open scoped Simplicial

universe v

namespace HigherToposTheory.Examples.FreeCocompletionProperty

noncomputable section

/-- All colimit diagrams in `C` indexed by the given shapes. -/
def existingColimits (𝒦 : ObjectProperty SSet.{v}) (C : SSet.{v}) : DiagramCollection C :=
  {x | 𝒦 x.1 ∧ IsColimitDiagram x.2}

theorem isFreeCocompletion_id (𝒦 : ObjectProperty SSet.{v}) {C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsColimitsIndexedBy 𝒦 C) :
    IsFreeCocompletion 𝒦 (existingColimits 𝒦 C) (𝟙 C) := by
  refine ⟨inferInstance, hC, fun D _ _ ↦ ?_⟩
  have h : functorsCarryingToColimits (existingColimits 𝒦 C) D =
      functorsPreservingColimits 𝒦 C D := by
    unfold functorsCarryingToColimits functorsPreservingColimits
    congr 1
    funext x
    exact propext ⟨fun h K hK q hq ↦ h q ⟨hK, hq⟩, fun h K q hq ↦ h hq.1 q hq.2⟩
  rw [h]
  refine ⟨𝟙 _, ?_, categoricalEquivalences.id_mem _⟩
  rw [pre_id, NatTrans.id_app, Category.id_comp]
  exact (Category.comp_id _).symm

private def emptyShapes : ObjectProperty SSet.{0} := fun K ↦ Nonempty (IsInitial K)

private abbrev point : SSet.{0} := Δ[0]
private abbrev arrow : SSet.{0} := Δ[1]

private instance : point.Quasicategory := quasicategory_stdSimplex 0
private instance : arrow.Quasicategory := quasicategory_stdSimplex 1

private theorem admits_of_isInitial {C : SSet.{0}} {x : C _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial C x) :
    AdmitsColimitsIndexedBy emptyShapes C := by
  rintro K ⟨hK⟩ d
  refine ⟨SSet.const x, hK.hom_ext _ _, (isColimitDiagram_iff_isInitial_of_isInitial hK _).2 ?_⟩
  have h : simplicialJoinInr K Δ[0] ≫ SSet.const x = SSet.const x := SSet.comp_const _ _
  exact (h.symm ▸ (SSet.yonedaEquiv_const x).symm ▸ hx)

private theorem isInitial_point (x : point _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial point x :=
  isInitial_iff_boundary.2 fun _ _ _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem isInitial_arrow_zero :
    LeanFormalizations.Quasicategories.IsInitial arrow (stdSimplex.obj₀Equiv.symm 0) :=
  (SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero

private theorem not_isInitial_arrow_one :
    ¬ LeanFormalizations.Quasicategories.IsInitial arrow (stdSimplex.obj₀Equiv.symm 1) := by
  intro h
  have h' := (SimplicialMap.isHInitial_iff_isInitial _).1
    ((SimplicialMap.isHInitial_iff_of_iso (stdSimplex.isoNerve.{0} 1) _).2
      ((SimplicialMap.isHInitial_iff_isInitial _).2 h))
  rw [show (stdSimplex.isoNerve.{0} 1).hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
    nerveEquiv.symm (ULift.up 1) from ComposableArrows.ext₀ rfl] at h'
  obtain ⟨hi⟩ := (isInitial_nerve_iff_nonempty_isInitial _).1 h'
  exact absurd (leOfHom (hi.to (ULift.up (0 : Fin 2)))) (by decide)

private theorem point_admits : AdmitsColimitsIndexedBy emptyShapes point :=
  admits_of_isInitial (isInitial_point (stdSimplex.obj₀Equiv.symm 0))

theorem identity_with_relation :
    IsFreeCocompletion emptyShapes (existingColimits emptyShapes point) (𝟙 point) :=
  isFreeCocompletion_id emptyShapes point_admits

theorem identity_without_relation_fails :
    ¬ IsFreeCocompletion emptyShapes (∅ : DiagramCollection point) (𝟙 point) := by
  intro h
  have hw := (IsFreeCocompletion.empty_iff.1 h).2.2 arrow (admits_of_isInitial isInitial_arrow_zero)
  rw [pre_id, NatTrans.id_app, Category.comp_id] at hw
  let g : point ⟶ arrow := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have : (mapHomotopyCategory _).EssSurj := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hw)).2
  obtain ⟨x, ⟨e⟩⟩ := this.mem_essImage (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ g))
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv point arrow).surjective x.val
  have hx := x.property
  rw [← hf, functionSpaceVertexEquiv_mem_functorsPreservingColimits] at hx
  change HomotopyCategory.mk x.val ≅ _ at e
  rw [← hf] at e
  have hfg : f = g := stdSimplex_hom_eq_of_homotopyIso e
  subst hfg
  let K : SSet.{0} := ⊥_ _
  let v : point _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hq := (isColimitDiagram_iff_isInitial_of_isInitial (K := K) initialIsInitial
    (SSet.const v)).2 (isInitial_point _)
  have h₁ := (isColimitDiagram_iff_isInitial_of_isInitial (K := K) initialIsInitial _).1
    (hx ⟨initialIsInitial⟩ _ hq)
  exact not_isInitial_arrow_one h₁

end

end HigherToposTheory.Examples.FreeCocompletionProperty
