module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeCoend
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedSmallUniverse
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedSmallUniverse
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeCoend

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory.MarkedSSet LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

private abbrev L := markedUniverseLift.{u}
private abbrev Lff := fullyFaithfulMarkedUniverseLift.{u}

private def liftMarkedIntervalIso :
    L.obj (sharp.obj (Δ[1] : SSet.{u})) ≅ sharp.obj (Δ[1] : SSet.{u+1}) :=
  markedUniverseLiftSharp _ ≪≫ sharp.mapIso (uliftStdIso.{u,u+1} ⦋1⦌)

private def liftMarkedCylinderIso (M : MarkedSSet.{u+1}) [FunctorToTypes.Small.{u} M.obj] :
    L.obj (sharp.obj (Δ[1] : SSet.{u}) ⊗ shrinkMarked M) ≅
      sharp.obj (Δ[1] : SSet.{u+1}) ⊗ M :=
  (markedUniverseLiftProd _ _).symm ≪≫ (tensorIso liftMarkedIntervalIso (shrinkMarkedIso M))

set_option backward.isDefEq.respectTransparency false in
private theorem liftMarkedCylinderIso_end (M : MarkedSSet.{u+1})
    [FunctorToTypes.Small.{u} M.obj] (t : Fin 2) :
    L.map (markedCylinderEnd (shrinkMarked M) t) ≫ (liftMarkedCylinderIso M).hom =
      (shrinkMarkedIso M).hom ≫ markedCylinderEnd M t := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [liftMarkedCylinderIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc,
      markedCylinderEnd]
    change L.map (markedCylinderEnd (shrinkMarked M) t) ≫ L.map (fst _ _) ≫
      liftMarkedIntervalIso.hom = _
    rw [← Functor.map_comp_assoc, markedCylinderEnd, lift_fst, Functor.map_comp, Category.assoc]
    have h : L.map (sharp.map (stdSimplex.δ t.rev)) ≫ liftMarkedIntervalIso.hom =
        (markedUniverseLiftSharp (Δ[0] : SSet.{u}) ≪≫
          sharp.mapIso (uliftStdIso.{u,u+1} ⦋0⦌)).hom ≫
          sharp.map (stdSimplex.δ t.rev) := by
      apply MarkedSSet.hom_ext
      rfl
    rw [h]
    change L.map (isTerminalSharpPoint.from (shrinkMarked M)) ≫ _ ≫ sharp.map (stdSimplex.δ t.rev) =
      (shrinkMarkedIso M).hom ≫ markedCylinderEnd M t ≫ fst _ _
    rw [markedCylinderEnd_fst, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ sharp.map (stdSimplex.δ t.rev)) (isTerminalSharpPoint.hom_ext _ _)
  · simp only [liftMarkedCylinderIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc]
    change L.map (markedCylinderEnd (shrinkMarked M) t) ≫ L.map (snd _ _) ≫
      (shrinkMarkedIso M).hom = _
    rw [← Functor.map_comp_assoc, markedCylinderEnd_snd, CategoryTheory.Functor.map_id L,
      Category.id_comp, markedCylinderEnd_snd, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem shrinkMarkedIso_naturality {X Y : MarkedSSet.{u+1}}
    [FunctorToTypes.Small.{u} X.obj] [FunctorToTypes.Small.{u} Y.obj] (f : X ⟶ Y) :
    markedUniverseLift.{u}.map (shrinkMarkedMap f) ≫ (shrinkMarkedIso Y).hom = (shrinkMarkedIso X).hom ≫ f := by
  apply MarkedSSet.hom_ext
  exact shrinkUniverseComparison_natural f.hom

set_option backward.isDefEq.respectTransparency false in
/-- Shrinking retains the exact retraction and the endpoints of a marked
cylinder, so the original section is still a marked equivalence after
shrinking. -/
theorem absoluteCartesianEquivalence_shrink_of_marked_retraction
    {T M : MarkedSSet.{u+1}} [FunctorToTypes.Small.{u} T.obj] [FunctorToTypes.Small.{u} M.obj]
    (s : T ⟶ M) (r : M ⟶ T) (h : sharp.obj (Δ[1] : SSet.{u+1}) ⊗ M ⟶ M)
    (h₀ : markedCylinderEnd M 0 ≫ h = 𝟙 M)
    (h₁ : markedCylinderEnd M 1 ≫ h = r ≫ s)
    (hsr : s ≫ r = 𝟙 T) :
    absoluteCartesianEquivalences (shrinkMarkedMap s) := by
  let H := Lff.preimage ((liftMarkedCylinderIso M).hom ≫ h ≫ (shrinkMarkedIso M).inv)
  have hH (t : Fin 2) :
      L.map (markedCylinderEnd (shrinkMarked M) t ≫ H) ≫ (shrinkMarkedIso M).hom =
        (shrinkMarkedIso M).hom ≫ markedCylinderEnd M t ≫ h := by
    rw [CategoryTheory.Functor.map_comp, Lff.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (L.map _) (liftMarkedCylinderIso M).hom, liftMarkedCylinderIso_end,
      Category.assoc]
  apply absoluteCartesianEquivalence_of_marked_retraction _ (shrinkMarkedMap r) H
  · apply Lff.map_injective
    apply (cancel_mono (shrinkMarkedIso M).hom).1
    rw [hH, h₀, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · apply Lff.map_injective
    apply (cancel_mono (shrinkMarkedIso M).hom).1
    rw [hH, h₁, CategoryTheory.Functor.map_comp, Category.assoc, shrinkMarkedIso_naturality s]
    rw [← Category.assoc (L.map (shrinkMarkedMap r)), shrinkMarkedIso_naturality r, Category.assoc]
  · apply Lff.map_injective
    apply (cancel_mono (shrinkMarkedIso T).hom).1
    rw [CategoryTheory.Functor.map_comp, Category.assoc, shrinkMarkedIso_naturality r,
      ← Category.assoc, shrinkMarkedIso_naturality s, Category.assoc, hsr,
      Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]

end

end HigherToposTheory.EndpointChain
