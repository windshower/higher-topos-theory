module

import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.Examples.GroupoidResolutionAugmentation

open HigherToposTheory.GroupoidResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev C := coherentIso.{0}
private abbrev B := augmentedSimplicialObjectIndex.{0}

private def edge : (Δ[1] : SSet.{0}) ⟶ C := SSet.yonedaEquiv.symm coherentIso.hom.edge

private def moving : (Δ[1] : SSet.{0}) ⟶ augmentedSimplicialObjectCategory C :=
  curry (snd B (Δ[1] : SSet.{0}) ≫ edge)

private theorem limitOfCone {K : SSet.{0}} (q : simplicialLeftCone K ⟶ C) :
    IsLimitDiagram q := by
  let p := SSet.opFunctor.map (terminal.from C)
  have hp : trivialKanFibrations p := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (rlp_monomorphisms_op_iff (terminal.from C)).2 coherentIso.rlp_terminal_from
  have hTerm : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{0})) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ SSet.opEquivalence.counitIso.inv.app X ≫ SSet.opFunctor.map
        (terminal.from (SSet.opEquivalence.inverse.obj X)))
      (fun X m ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        exact (terminalIsTerminal.ofIso (SSet.opEquivalence.unitIso.app (⊤_ SSet.{0}))).hom_ext _ _)
  apply (isLimitDiagram_iff_isColimitDiagram_opposite q).2
  exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm p _).1
    (isRelativeColimitDiagram_of_trivialKanFibrations hp _)

private theorem colimitOfCone {K : SSet.{0}} (q : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ C) :
    IsColimitDiagram q :=
  (isRelativeColimitDiagram_terminal_iff q).1
    (isRelativeColimitDiagram_of_trivialKanFibrations
      (show trivialKanFibrations (terminal.from C) by
        rw [trivialKanFibrations_eq_rlp_monomorphisms]
        exact coherentIso.rlp_terminal_from) q)

private theorem extend {X Y : SSet.{0}} (i : X ⟶ Y) [Mono i] (a : X ⟶ C) :
    ∃ c : Y ⟶ C, i ≫ c = a := by
  let h : CommSq a i (terminal.from C) (terminal.from Y) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((coherentIso.rlp_terminal_from i inferInstance).sq_hasLift h).exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem realizations : HasSimplicialRealizations C := by
  intro U
  let i := simplicialObjectAugmentationInclusion.{0}
  let : Mono i := by
    change Mono simplicialObjectAugmentationInclusion.{0}
    rw [← simplicialObjectAugmentationIso_inl]
    have : Mono (simplicialJoinInl (simplexCategoryNerve.{0}).op (Δ[0] : SSet.{0})) :=
      mono_inl _ _
    exact mono_comp _ _
  obtain ⟨V, hV⟩ := extend i U
  exact ⟨V, (AugmentedSimplicialObjectIn.forget_eq V).trans hV,
    colimitOfCone (augmentedSimplicialObjectConeEquiv C V)⟩

private theorem zeroLimits : HasZeroTruncationLimits C := by
  intro x D
  let i := simplicialJoinInr (Δ[0] : SSet.{0})
    (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty 0) x)
  let : Mono i := mono_inr _ _
  obtain ⟨c, hc⟩ := extend i D
  exact ⟨c, hc, limitOfCone c⟩

private theorem functionSpaceTerminal_rlp :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (terminal.from (augmentedSimplicialObjectCategory C)) := by
  let p := terminal.from C
  have hp := rlp_monomorphisms_ihom_map B coherentIso.rlp_terminal_from
  have hT : IsTerminal ((ihom B).obj (⊤_ SSet.{0})) :=
    IsTerminal.isTerminalObj (ihom B) _ terminalIsTerminal
  have he : (ihom B).map p ≫ (hT.uniqueUpToIso terminalIsTerminal).hom =
      terminal.from (augmentedSimplicialObjectCategory C) := terminalIsTerminal.hom_ext _ _
  rw [← he]
  exact (MorphismProperty.monomorphisms SSet.{0}).rlp.comp_mem _ _ hp
    (MorphismProperty.rlp_of_isIso _ _)

private theorem mappingProjection_trivial (w : (augmentedSimplicialObjectCategory C) _⦋0⦌) :
    trivialKanFibrations (mappingProjection w) := by
  apply (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1
  intro n a _
  let i := (SSet.boundary (n + 1)).ι
  let h : CommSq a i (terminal.from (augmentedSimplicialObjectCategory C)) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((functionSpaceTerminal_rlp i inferInstance).sq_hasLift h).exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem isIso_trivialKanFibrations_map {X Y : SSet.{0}} {g : X ⟶ Y}
    (hg : trivialKanFibrations g) : IsIso (toKanHomotopyCategory.map g) := by
  apply isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hg
  exact hg

private theorem precomposition_moving_iso (w : (augmentedSimplicialObjectCategory C) _⦋0⦌) :
    IsIso (precomposition moving w) := by
  let p := mappingProjection w
  let P := pullback.snd p moving
  let P₀ := pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ moving)
  let j := edgeVertexFiberInclusion p moving 0
  let : IsIso (toKanHomotopyCategory.map P) :=
    isIso_trivialKanFibrations_map (trivialKanFibrations.of_isPullback
      (IsPullback.of_hasPullback _ _) (mappingProjection_trivial w))
  let : IsIso (toKanHomotopyCategory.map P₀) :=
    isIso_trivialKanFibrations_map (trivialKanFibrations.of_isPullback
      (IsPullback.of_hasPullback _ _) (mappingProjection_trivial w))
  let : IsIso (toKanHomotopyCategory.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ rightAnodyneExtensions_terminalEndpoint)
  have hj : IsIso (toKanHomotopyCategory.map j) := by
    apply (isIso_comp_right_iff _ (toKanHomotopyCategory.map P)).1
    rw [← Functor.map_comp]
    change IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion p moving 0 ≫ pullback.snd _ _))
    rw [edgeVertexFiberInclusion_snd, Functor.map_comp]
    exact inferInstanceAs (IsIso (toKanHomotopyCategory.map P₀ ≫ _))
  let : IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion p moving 1)) :=
    GroupoidResolution.isIso_initialMappingFiberInclusion moving w
  apply (isIso_comp_right_iff _
    (toKanHomotopyCategory.map (edgeVertexFiberInclusion p moving 1))).1
  rw [GroupoidResolution.precomposition_initial_inclusion]
  exact hj

private theorem moving_exhibits : ExhibitsGroupoidResolution moving := by
  refine ⟨colimitOfCone _, ⟨colimitOfCone _, ?_⟩, fun W _ ↦ precomposition_moving_iso _⟩
  exact ((isCechNerve_iff (endpointDiagram moving 0)).1 (fun x ↦ limitOfCone _)).1

private theorem moving_component (v : B _⦋0⦌) : componentAt moving v = edge := by
  unfold componentAt PointwiseIsomorphisms.evaluation
  rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  have he : lift (SSet.const v) moving ≫ (ihom.ev B).app C =
      lift (SSet.const v) (𝟙 (Δ[1] : SSet.{0})) ≫ uncurry moving := by
    rw [uncurry_eq, ← Category.assoc, lift_whiskerLeft, Category.id_comp]
  rw [he, moving, uncurry_curry, ← Category.assoc, lift_snd, Category.id_comp]

/-- Both literal components of the supplied resolution are the walking
isomorphism. Their endpoint vertices are distinct. -/
example :
    componentAt moving augmentedEmptyVertex = edge ∧
    componentAt moving (augmentedSimplexVertex 0) = edge ∧
    coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} ∧
    IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (componentAt moving augmentedEmptyVertex)))) ∧
    IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (componentAt moving (augmentedSimplexVertex 0))))) := by
  refine ⟨moving_component _, moving_component _, ?_, ?_⟩
  · intro h
    have hd : false = true := congrArg (fun a : C _⦋0⦌ ↦ WalkingIso.equivBool (a.obj 0)) h
    exact Bool.false_ne_true hd
  · exact moving_exhibits.isIso_augmentation_and_degreeZero realizations zeroLimits

end

end HigherToposTheory.Examples.GroupoidResolutionAugmentation
