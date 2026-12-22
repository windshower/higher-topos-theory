module

import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
A `module` import of `HigherToposTheory.Chapter7.SheafKSheafEquivalence` exposes HTT Corollary
7.3.4.10 and the general statements on restrictions of Kan extensions.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open HigherToposTheory.CompactOrOpen HigherToposTheory.KSheafLocality
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u v

example : List Lean.Name :=
  [``trivialKanFibrations_restriction_of_isPointwiseLeftKan,
    ``trivialKanFibrations_restriction_of_isPointwiseRightKan,
    ``mem_compactOrOpenSheaves_iff_isKSheaf, ``trivialKanFibrations_restrictionToKSheaves,
    ``areHomotopic_kSheavesToSheaves_comp, ``areHomotopic_sheavesToKSheaves_comp,
    ``exists_isLimitDiagram_kSheavesToSheaves,
    ``isKSheaf_and_isPointwiseRightKan_iff_of_admitsSmallColimits,
    ``categoricalEquivalences_restrictions_of_admitsSmallColimits]

-- The lift of a locally compact space is found by instance search.
example (X : Type v) [TopologicalSpace X] [LocallyCompactSpace X] :
    LocallyCompactSpace (ULift.{u} X) := inferInstance

variable (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Small.{v} X]
  (C : SSet.{u}) [C.Quasicategory]

-- Every `K`-sheaf is the restriction of a presheaf that satisfies the conditions of HTT Theorem
-- 7.3.4.9.
example (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C)
    (G : (kSheaves X C : SSet.{u}) _⦋0⦌) :
    ∃ F, (restrictionToKSheaves X C hC).app (op ⦋0⦌) F = G :=
  ⟨(kSheafExtension X C hC hLim).app (op ⦋0⦌) G, ConcreteCategory.congr_hom
    (congr_app (kSheafExtension_restrictionToKSheaves X C hC hLim) (op ⦋0⦌)) G⟩
