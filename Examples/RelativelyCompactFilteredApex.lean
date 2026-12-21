module

import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import HigherToposTheory.Chapter2.StrongInitiality
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all Examples.AdjointCompactObjects

/-! Relative compactness over the moving interval in the walking isomorphism.
The two endpoints of the diagram are distinct. Each original vertex pullback
is supplied explicitly with the same original leg as its bottom edge. -/

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.RelativelyCompactFilteredApex

noncomputable section

private abbrev X := coherentIso.{0}
private abbrev κ := Cardinal.aleph0.{0}
private abbrev I : SSet.{0} := Δ[1]
private abbrev point := (⊤_ SSet.{0})
private abbrev project : X ⟶ point := terminal.from X

private instance : X.Quasicategory := inferInstanceAs coherentIso.{0}.Quasicategory
private instance : point.Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 point) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩

private theorem project_equivalence : SimplicialMap.IsCategoricalEquivalence project :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)

private theorem allConesColimit {K : SSet.{0}} (c : simplicialRightCone K ⟶ X) : IsColimitDiagram c :=
  (isColimitDiagram_comp_iff_of_isCategoricalEquivalence project_equivalence c).1
    (AdjointCompactObjects.isColimitDiagram_of_isTerminal terminalIsTerminal _)

private theorem hasFilteredColimits : HasSmallKappaFilteredColimits.{0,0,0} X κ where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit {K} _ _ p := by
    let a := simplicialRightConeDiagram.app K
    let : Mono a := LeanFormalizations.Quasicategories.mono_inl _ _
    let : HasLiftingProperty a project := coherentIso.rlp_terminal_from a (monomorphisms.infer_property _)
    let sq : CommSq p a project (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left, allConesColimit sq.lift⟩

private theorem allVerticesCompact (x : X _⦋0⦌) : IsKappaCompactObject.{0,0,0} κ x := by
  refine ⟨hasFilteredColimits, ?_⟩
  intro K _ hK c _
  have hx : IsInitial X x := isInitial_iff_boundary.2 fun n a _ ↦ by
    let : HasLiftingProperty (boundary (n + 1)).ι project :=
      coherentIso.rlp_terminal_from _ (monomorphisms.infer_property _)
    let sq : CommSq a (boundary (n + 1)).ι project (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)
  have hp := (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection x).1 hx
  let r := pullback.snd p c
  have hr : trivialKanFibrations r := trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback p c) hp
  let a := simplicialRightConeDiagram.app K
  let W := simplicialGeometricWeakEquivalences.{0}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{0}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hw : W r := simplicialGeometricWeakEquivalences_of_trivialKanFibrations hr
  have hd : W (pullback.snd r a) := simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback r a) hr)
  apply (compactTestCone_iff_geometric x c).2
  change W (pullback.fst r a)
  apply (W.postcomp_iff _ _ hw).1
  rw [pullback.condition]
  exact W.comp_mem _ _ hd (simplicialGeometricWeakEquivalences_of_isWeaklyContractible
    a hK.isWeaklyContractible (isWeaklyContractible_simplicialRightCone K))

private theorem allSquaresPullback (P : I ⊗ I ⟶ X) : IsPullbackSquare P := by
  apply (isLimitDiagram_comp_iff_of_isCategoricalEquivalence project_equivalence _).1
  apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
  exact AdjointCompactObjects.isColimitDiagram_of_isTerminal
    (terminalIsTerminal.isTerminalObj SSet.opFunctor point) _

private def movingCone : simplicialRightCone I ⟶ X :=
  (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem movingCone_apex : simplicialRightConePoint.app I ≫ movingCone =
    SSet.const coherentIso.x₁ := by
  have h : simplicialJoinInr I (Δ[0] : SSet.{0}) ≫ (simplicialJoinStdIso 1 0).hom ≫
      stdSimplex.σ (1 : Fin 2) = stdSimplex.δ (0 : Fin 2) := by
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    change stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    rw [← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide)
  change simplicialJoinInr I (Δ[0] : SSet.{0}) ≫
    ((simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm coherentIso.hom.edge) = _
  simp only [← Category.assoc, h]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact coherentIso.hom.tgt_eq

/-- The supplied long edge is the nonidentity arrow of the walking
isomorphism. The short edge to the apex is the literal chosen cone leg. -/
theorem nonidentityArrowFactorsOnMovingCone :
    ∃ (k : I _⦋0⦌) (T : (Δ[2] : SSet.{0}) ⟶ X),
      stdSimplex.δ (0 : Fin 3) ≫ T =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫ movingCone ∧
      stdSimplex.δ (1 : Fin 3) ≫ T = SSet.yonedaEquiv.symm coherentIso.hom.edge := by
  let : FunctorToTypes.Small.{0} I := fun _ ↦ inferInstance
  have hK : HigherToposTheory.IsKappaFiltered I κ :=
    HigherToposTheory.isKappaFiltered_of_isFinal Cardinal.isRegular_aleph0 _ isFinal_stdSimplexOne_one
  exact (allVerticesCompact coherentIso.x₀).exists_triangle_along_filteredConeLeg hK movingCone
    (allConesColimit _) movingCone_apex coherentIso.hom

/-- The actual moving diagram is the nonidentity edge of the walking
isomorphism. Relative compactness at the apex is obtained via both original
vertex pullbacks of the identity of the apex. -/
theorem relativelyCompactIdentityOnMovingCone :
    simplicialRightConeDiagram.app I ≫ movingCone = SSet.yonedaEquiv.symm coherentIso.hom.edge ∧
    IsRelativelyKappaCompact.{0,0,0} κ
      (SSet.const (X := I) (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ movingCone))) := by
  let f : I ⟶ X := SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ movingCone))
  let R (k : I _⦋0⦌) : I ⊗ I ⟶ X := fst I I ≫ coneLegMap k ≫ movingCone
  have c₀ : simplicialRightConeDiagram.app I ≫ movingCone = SSet.yonedaEquiv.symm coherentIso.hom.edge := by
    have h : simplicialJoinInl I (Δ[0] : SSet.{0}) ≫ (simplicialJoinStdIso 1 0).hom ≫
        stdSimplex.σ (1 : Fin 2) = 𝟙 I := by
      rw [← Category.assoc, simplicialJoinStdIso_inl]
      change stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 I
      rw [← Functor.map_comp]
      calc
        _ = stdSimplex.map (𝟙 ⦋1⦌) := congrArg stdSimplex.map (by decide)
        _ = _ := stdSimplex.map_id _
    change simplicialJoinInl I (Δ[0] : SSet.{0}) ≫
      ((simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2) ≫
        SSet.yonedaEquiv.symm coherentIso.hom.edge) = _
    simp only [← Category.assoc, h, Category.id_comp]
  have hf : stdSimplex.δ (0 : Fin 2) ≫ f = simplicialRightConePoint.app I ≫ movingCone := by
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let : FunctorToTypes.Small.{0} I := fun _ ↦ inferInstance
  have hK : HigherToposTheory.IsKappaFiltered I κ :=
    HigherToposTheory.isKappaFiltered_of_isFinal Cardinal.isRegular_aleph0 _ isFinal_stdSimplexOne_one
  refine ⟨c₀, isRelativelyKappaCompact_of_filteredConePullbacks hK movingCone (allConesColimit _)
    f hf R (fun _ ↦ allSquaresPullback _) ?_ ?_ (fun _ _ _ _ _ ↦ allVerticesCompact _)⟩
  · intro k
    dsimp [R, f]
    rw [← Category.assoc, show leftCylinderEndpoint 1 I ≫ fst I I =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) from rfl]
    have h : stdSimplex.δ (0 : Fin 2) ≫ (coneLegMap k ≫ movingCone) =
        simplicialRightConePoint.app I ≫ movingCone := by
      rw [← Category.assoc, coneLegMap_tgt]
    have hv := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) h
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at hv
    rw [SSet.const_comp, hv]
  · intro k
    change SSet.ι₁ ≫ (fst I I ≫ coneLegMap k ≫ movingCone) = _
    simp only [← Category.assoc, SSet.ι₁_fst, Category.id_comp]
    rfl

end

end HigherToposTheory.Examples.RelativelyCompactFilteredApex
