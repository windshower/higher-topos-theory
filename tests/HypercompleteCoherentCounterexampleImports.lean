module

import HigherToposTheory.Chapter6.HypercompleteCoherentCounterexample

/-!
The module `HypercompleteCoherentCounterexample` alone exposes the coherent space, the filtered
sequence of hypercomplete sheaves, HTT Counterexample 6.5.4.5, and HTT Remark 6.5.4.7 without
additional imports.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory HigherToposTheory.HypercompleteCoherentCounterexample
open scoped Simplicial

universe u v

example : List Lean.Name :=
  [``HigherToposTheory.HypercompleteCoherentCounterexample.ThreePt,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.CoherentSpace,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.CoherentSpaceU,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.compactSpace_coherentSpace,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.quasiSeparatedSpace_coherentSpace,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.prespectralSpace_coherentSpace,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.compactSpace_coherentSpaceU,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.quasiSeparatedSpace_coherentSpaceU,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.prespectralSpace_coherentSpaceU,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.stageStrictPresheaf,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.stageSheaf,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.isEmpty_stageStrictPresheaf_top,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.mem_hypercompletion_stageSheaf,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.counterexampleSeq,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.counterexampleSeq_vertex,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.counterexampleHyperSeq,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.counterexampleHyperSeq_comp_inclusion,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.exists_colimitDiagram_counterexampleHyperSeq_isFinal,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.not_isSmallKappaContinuous_hypercompletion_sheafGlobalSections,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.not_isCompactObject_isFinal_hypercompletion_sheavesOfSpace,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.exists_isNConnective_top_not_isIso_sheavesOfSpace,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.hypercompletion_sheavesOfSpace_coherentSpace_ne_top,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.not_isIso_hypercompletionInclusion_sheavesOfSpace_coherentSpace,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.not_enoughPoints_sheavesOfSpace_coherentSpace,
    ``HigherToposTheory.HypercompleteCoherentCounterexample.not_forall_isStalkEquivalence_isIso_sheavesOfSpace_coherentSpace]

example : CompactSpace CoherentSpaceU.{u} := compactSpace_coherentSpaceU
example : QuasiSeparatedSpace CoherentSpaceU.{u} := quasiSeparatedSpace_coherentSpaceU
example : PrespectralSpace CoherentSpaceU.{u} := prespectralSpace_coherentSpaceU

example :
    ¬ IsSmallKappaContinuous.{u + 1, v, u}
      (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) ≫
        sheafGlobalSections (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})
      Cardinal.aleph0 :=
  not_isSmallKappaContinuous_hypercompletion_sheafGlobalSections

example :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) ≠ ⊤ :=
  hypercompletion_sheavesOfSpace_coherentSpace_ne_top

example :
    ¬ ∀ (F G : (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} :
          SSet.{u + 1}) _⦋0⦌) (f : Edge F G),
      (∀ x : ULift.{u + 1} CoherentSpaceU.{u}, IsStalkEquivalence f x) →
      IsIso (HomotopyCategory.homMk f) :=
  not_forall_isStalkEquivalence_isIso_sheavesOfSpace_coherentSpace
