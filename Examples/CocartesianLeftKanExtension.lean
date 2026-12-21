module

import HigherToposTheory.Chapter4.CocartesianLeftKanExtension
import HigherToposTheory.Chapter2.NerveSimplices
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Extending the source of the walking arrow over the category of types

The projection from the coherent cylinder has colimits in every strict fiber.
The chosen full subcategory contains only the source, and the prescribed base
edge goes from the empty type to the unit type. The nerve of types has a
non-small vertex type in the universe of the indexing shapes.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace CocartesianLeftKanExtensionExample

noncomputable section

private abbrev Interval := (Δ[1] : SSet.{u + 1})
private abbrev Base := nerve (Type u)
private abbrev Total := Base.{u} ⊗ SSet.coherentIso
private abbrev projection : Total.{u} ⟶ Base.{u} := CartesianMonoidalCategory.fst _ _
private abbrev start : Interval.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev finish : Interval.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def emptyToUnit : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := ↾PEmpty.elim
private abbrev baseMap : Interval.{u} ⟶ Base.{u} := NerveSimplices.edge emptyToUnit

private def sourceOnly : ObjectProperty Interval.{u}.HomotopyCategory :=
  fun x ↦ x = vertexAt start 0

private abbrev inclusion := (fullSubcategory Interval.{u} sourceOnly).ι

private def original : (fullSubcategory Interval.{u} sourceOnly : SSet.{u + 1}) ⟶ Total.{u} :=
  CartesianMonoidalCategory.lift (inclusion ≫ baseMap) (SSet.const SSet.coherentIso.x₀)

private theorem projection_lifts : (monomorphisms SSet.{u + 1}).rlp projection.{u} :=
  SSet.coherentIso.rlp_cylinder_fst Base

private theorem projection_cocartesian : IsCocartesianFibration projection.{u} := by
  apply (isCocartesianFibration_iff_shared _).2
  apply LeanFormalizations.Quasicategories.cocartesianFibrations_of_leftFibrations
  rintro _ _ _ ⟨i, _⟩
  exact projection_lifts _ inferInstance

private theorem fiber_lifts (s : (Δ[0] : SSet.{u + 1}) ⟶ Base.{u}) :
    (monomorphisms SSet.{u + 1}).rlp (pullback.snd projection s) :=
  (monomorphisms SSet.{u + 1}).rlp.of_isPullback (IsPullback.of_hasPullback _ _) projection_lifts

private theorem fiber_cone_isColimit (s : (Δ[0] : SSet.{u + 1}) ⟶ Base.{u})
    {K : SSet.{u + 1}} (c : simplicialJoin K Δ[0] ⟶ pullback projection s) : IsColimitDiagram c := by
  apply (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀
    (pullback.snd projection s) c).1
  apply isRelativeColimitDiagram_of_trivialKanFibrations
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact fiber_lifts s

private theorem fiber_has_colimits (s : (Δ[0] : SSet.{u + 1}) ⟶ Base.{u}) (K : SSet.{u})
    (a : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ pullback projection s) :
    ∃ c : simplicialJoin ((SSet.uliftFunctor.{u + 1, u}).obj K) Δ[0] ⟶ pullback projection s,
      simplicialJoinInl ((SSet.uliftFunctor.{u + 1, u}).obj K) Δ[0] ≫ c = a ∧ IsColimitDiagram c := by
  let L := (SSet.uliftFunctor.{u + 1, u}).obj K
  let i := simplicialJoinInl L (Δ[0] : SSet.{u + 1})
  let hi : Mono i := LeanFormalizations.Quasicategories.mono_rightConeInclusion L
  let sq : CommSq a i (pullback.snd projection s) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨l⟩ := ((fiber_lifts s i hi).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, fiber_cone_isColimit s l.l⟩

/-- The missing vertex has a relative colimit cone with apex over the target
of the prescribed base arrow. The prescribed map distinguishes the two vertices. -/
example : ¬ Small.{u} (Base.{u} _⦋0⦌) ∧
    sourceOnly.{u} (vertexAt start 0) ∧ ¬ sourceOnly.{u} (vertexAt finish 0) ∧
    SSet.yonedaEquiv.symm start ≫ baseMap ≠ SSet.yonedaEquiv.symm finish ≫ baseMap ∧
    ∃ F : Interval.{u} ⟶ Total.{u},
      inclusion ≫ F = original ∧ F ≫ projection = baseMap ∧
      simplicialJoinInl (commaLink sourceOnly finish) Δ[0] ≫ inducedCommaCone sourceOnly F finish =
        linkProjection inclusion (SSet.yonedaEquiv.symm finish) ≫ original ∧
      inducedCommaCone sourceOnly F finish ≫ projection = inducedCommaCone sourceOnly baseMap finish ∧
      HigherToposTheory.IsRelativeColimitDiagram projection (inducedCommaCone sourceOnly F finish) ∧
      simplicialJoinInr (commaLink sourceOnly finish) Δ[0] ≫ inducedCommaCone sourceOnly F finish ≫
        projection = SSet.yonedaEquiv.symm finish ≫ baseMap := by
  have hvertices : start.{u} ≠ finish.{u} := fun h ↦
    Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective h)
  have hmissing : ¬ sourceOnly.{u} (vertexAt finish 0) := by
    intro h
    have he : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
    apply hvertices.symm
    apply (SSet.HomotopyCategory.objEquiv (X := Interval)).symm.injective
    simpa [sourceOnly, vertexAt, he] using h
  let : Interval.{u}.Quasicategory := quasicategory_stdSimplex 1
  let : FunctorToTypes.Small.{u} Interval.{u} :=
    fun d ↦ small_of_injective (stdSimplex.objEquiv (n := ⦋1⦌) (m := d)).injective
  have hlocal : IsLocallyCocartesianFibration projection.{u} := by
    have hp := (isCocartesianFibration_iff_shared _).1 projection_cocartesian.{u}
    exact ⟨(innerFibration_iff _).2 hp.1, fun e ↦ (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback projection e) hp)⟩
  obtain ⟨F, hF⟩ := exists_pointwiseRelativeLeftKanExtension_of_isCocartesianFibration_of_small.{u, u + 1}
    sourceOnly original baseMap (CartesianMonoidalCategory.lift_fst _ _) projection_cocartesian
    fiber_has_colimits (fun e ↦ by
      obtain ⟨t⟩ := RelativeColimitEdgeTransport.nonempty_transport hlocal e (𝟙 _)
      exact ⟨t, fun _ c _ ↦ fiber_cone_isColimit (stdSimplex.δ (0 : Fin 2) ≫ e) (c ≫ t.diagram)⟩)
  have hlarge : ¬ Small.{u} (Base.{u} _⦋0⦌) := by
    intro hf
    let : Small.{u} (ComposableArrows (Type u) 0) := hf
    exact not_small_type.{u, u} (small_of_surjective (nerveEquiv (C := Type u)).surjective)
  have hconeBase : inducedCommaCone sourceOnly F finish ≫ projection =
      inducedCommaCone sourceOnly baseMap finish := by
    rw [inducedCommaCone, Category.assoc, hF.base_eq]
  refine ⟨hlarge, rfl, hmissing, ?_, F, hF.prefix_eq, hF.base_eq, ?_, hconeBase,
    (HigherToposTheory.isRelativeColimitDiagram_iff_shared _ _).2
      ((isRelativeColimitDiagram_iff_rlp _ _).1 (hF.pointwise finish)), ?_⟩
  · rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      ← stdSimplex.δ_one_eq_const, ← stdSimplex.δ_zero_eq_const,
      NerveSimplices.edge_source, NerveSimplices.edge_target]
    intro heq
    exact PEmpty.elim (cast (NerveSimplices.point_injective heq).symm PUnit.unit)
  · rw [inducedCommaCone, linkEvaluation_inl_assoc, hF.prefix_eq]
  · rw [hconeBase, inducedCommaCone, linkEvaluation_inr_assoc]

end

end CocartesianLeftKanExtensionExample
