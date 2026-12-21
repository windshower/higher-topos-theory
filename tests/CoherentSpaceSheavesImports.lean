module

import HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
Import regression test verifying that `HigherToposTheory.Chapter7.CoherentSpaceSheaves`
exports all expected public declarations and exposes its defining predicates/constructions
across modern-`module` boundaries with narrow imports. Run with
`lake env lean -DwarningAsError=true tests/CoherentSpaceSheavesImports.lean` after building the Book.
-/

open CategoryTheory HigherToposTheory MonoidalClosed Opposite SSet TopologicalSpace

example : List Lean.Name :=
  [ ``HigherToposTheory.IsPointwiseRightKanExtension
  , ``HigherToposTheory.isRelativeLimitDiagram_terminal_iff
  , ``HigherToposTheory.isPointwiseRightKanExtension_iff
  , ``HigherToposTheory.isLimitDiagram_restrict_iff_of_op_cofinal
  , ``HigherToposTheory.isPointwiseRightKanExtension_iff_of_middleExtension
  , ``HigherToposTheory.pointwiseRightExtensionObjects
  , ``HigherToposTheory.commaLimitObjects
  , ``HigherToposTheory.pointwiseRightExtensions
  , ``HigherToposTheory.commaLimitDiagrams
  , ``HigherToposTheory.pointwiseRightRestriction
  , ``HigherToposTheory.pointwiseRightRestriction_ι
  , ``HigherToposTheory.trivialKanFibrations_pointwiseRightRestriction
  , ``HigherToposTheory.posetOpVertex
  , ``HigherToposTheory.posetObjProp
  , ``HigherToposTheory.posetObjProp_vertex
  , ``HigherToposTheory.posetSub
  , ``HigherToposTheory.posetSubBelow
  , ``HigherToposTheory.posetSubIncl
  , ``HigherToposTheory.posetFullIso
  , ``HigherToposTheory.posetFullIso_hom_ι
  , ``HigherToposTheory.posetConeFunctor
  , ``HigherToposTheory.posetCone
  , ``HigherToposTheory.posetSubBelowIncl
  , ``HigherToposTheory.posetCone_inl
  , ``HigherToposTheory.posetCone_inr
  , ``HigherToposTheory.posetRightCommaIso
  , ``HigherToposTheory.posetRightCommaIso_evaluation
  , ``HigherToposTheory.isLimitDiagram_inducedRightCommaCone_iff_posetCone
  , ``HigherToposTheory.isFinal_iff_isLimitDiagram_posetCone_empty
  , ``HigherToposTheory.posetSquareFunctor
  , ``HigherToposTheory.posetSquare
  , ``HigherToposTheory.isLimitDiagram_posetCone_union_iff_isPullbackSquare
  , ``HigherToposTheory.IsCoveringSieve
  , ``HigherToposTheory.IsSheaf
  , ``HigherToposTheory.isSheaf_iff_rightCommaCone
  , ``HigherToposTheory.sheafObjects
  , ``HigherToposTheory.sheavesOfSpace
  , ``HigherToposTheory.mem_sheavesOfSpace_vertex
  , ``HigherToposTheory.CompactOpen
  , ``HigherToposTheory.CompactOpen.ext
  , ``HigherToposTheory.CompactOpen.coe_bot
  , ``HigherToposTheory.CompactOpen.coe_sup
  , ``HigherToposTheory.CompactOpen.coe_inf
  , ``HigherToposTheory.CompactOpen.coe_top
  , ``HigherToposTheory.IsCompactOpenSheaf
  , ``HigherToposTheory.isLimitDiagram_of_compactOpenCover_at
  , ``HigherToposTheory.isPointwiseRightKanExtension_of_compactOpenCover
  , ``HigherToposTheory.compactOpensFunctor
  , ``HigherToposTheory.compactOpensInclusion
  , ``HigherToposTheory.compactOpenProperty
  , ``HigherToposTheory.compactOpensFullIso
  , ``HigherToposTheory.compactOpensFullIso_hom_ι
  , ``HigherToposTheory.isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf
  , ``HigherToposTheory.compactOpenSheafObjects
  , ``HigherToposTheory.compactOpenSheaves
  , ``HigherToposTheory.mem_compactOpenSheaves_vertex
  , ``HigherToposTheory.coherentSheafRestriction
  , ``HigherToposTheory.coherentSheafRestriction_ι
  , ``HigherToposTheory.trivialKanFibrations_coherentSheafRestriction
  , ``HigherToposTheory.categoricalEquivalences_coherentSheafRestriction
  , ``HigherToposTheory.surjective_coherentSheafRestriction_vertices
  , ``HigherToposTheory.isFullyFaithful_coherentSheafRestriction_comp_ι
  , ``HigherToposTheory.mem_essImage_coherentSheafRestriction_iff
  ]

-- Verify `@[expose]` definitional unfolding across module boundaries.
example {X : Type} [TopologicalSpace X] (U : Opens X) (S : Set (Opens X)) :
    IsCoveringSieve U S =
      (IsLowerSet S ∧ (∀ V ∈ S, V ≤ U) ∧ (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)) := rfl

example {X : Type} [TopologicalSpace X] {C : SSet.{0}} (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    IsSheaf F =
      (∀ (U : Opens X) (S : Set (Opens X)), IsCoveringSieve U S →
        IsLimitDiagram (posetCone (· ∈ S) U ≫ F)) := rfl

example {P : Type} [PartialOrder P] (Q : P → Prop) (x : (nerve Pᵒᵖ).HomotopyCategory) :
    posetObjProp Q x =
      Q ((HomotopyCategory.objEquiv x : ComposableArrows Pᵒᵖ 0).obj 0).unop := rfl

example {B C : SSet.{0}} (P : ObjectProperty B.HomotopyCategory)
    (F₀ : (fullSubcategory B P : SSet.{0}) ⟶ C) (F : B ⟶ C) :
    IsPointwiseRightKanExtension P F₀ F =
      PointwiseKanExtension.IsPointwiseRelativeRightKanExtension P F₀
        (Limits.terminal.from C) (Limits.terminal.from B) F := rfl

example (X : Type) [TopologicalSpace X] (C : SSet.{0})
    (x : ((ihom (nerve (Opens X)ᵒᵖ)).obj C).HomotopyCategory) :
    sheafObjects X C x =
      IsSheaf ((functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C).symm
        (HomotopyCategory.objEquiv x)) := rfl

example (X : Type) [TopologicalSpace X] [QuasiSeparatedSpace X] (C : SSet.{0})
    (x : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj C).HomotopyCategory) :
    compactOpenSheafObjects X C x =
      IsCompactOpenSheaf ((functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C).symm
        (HomotopyCategory.objEquiv x)) := rfl
