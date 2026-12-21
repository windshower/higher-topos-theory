module

import HigherToposTheory.Chapter7.StrictSheavesOfSpace
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic

/-!
# Sheaves of spaces from strict presheaves

For a continuous map to a metrizable space `X`, the singular sections form an object of `Shv(X)`.
On the discrete space with two points, the presheaf with one point over each proper open subset
and no point over the whole space is not a sheaf: the limit over the proper opens is a point. Its
value on the empty open subset is a point, so the failure is seen only by the cover by two points.
-/

open CategoryTheory Opposite SSet TopologicalSpace MonoidalClosed
open HigherToposTheory
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.Examples.StrictSheavesOfSpace

section SingularSections

variable {X : TopCat.{0}} (p : Over X)

private abbrev AllOpens (X : TopCat.{0}) : Set (Opens X) := Set.univ

private theorem singularSections_kan (V : (Opens X)ᵒᵖ) :
    ((relativeSingularPresheaf p).obj V).KanComplex :=
  relativeSingularSet_kanComplex p V.unop

variable [MetrizableSpace X]

/-- The strict sheaf condition on the basis of all opens. -/
private theorem singularSections_basis_sheaf :
    IsSimplicialPresheafSheaf basisOpensCover (relativeSingularBasisPresheaf (AllOpens X) p) := by
  apply isSimplicialPresheafSheaf_relativeSingular (B := AllOpens X) ?_ (fun _ ↦ Set.mem_univ _) ?_
  · convert isTopologicalBasis_opens (α := X) using 1
    ext W
    exact ⟨fun ⟨V, hV⟩ ↦ hV ▸ V.1.isOpen, fun hW ↦ ⟨⟨⟨W, hW⟩, trivial⟩, rfl⟩⟩
  · intro V
    have : MetrizableSpace V.1 :=
      (Topology.IsEmbedding.subtypeVal (p := (· ∈ V.1))).metrizableSpace
    let := metrizableSpaceMetric V.1
    infer_instance

/-- The singular sections of a map to a metrizable space are a sheaf of spaces. -/
private theorem singularSections_isSheaf :
    IsSheaf
      (strictPresheafDiagramOfSpace (relativeSingularPresheaf p) (singularSections_kan p)) := by
  let φ : Opens (ULift.{1} X) ≃o AllOpens X :=
    (Homeomorph.ulift.{1, 0} (X := X)).opensCongr.trans OrderIso.Set.univ.symm
  intro U S hS
  refine (isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone φ _ _
    (fun V ↦ singularSections_kan p (op V.unop.1))).1
      (singularSections_basis_sheaf p) U S hS.1 hS.2.1 fun x ↦ ?_
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 (show ULift.up x.1 ∈ U from x.2))
  exact ⟨φ V, show φ.symm (φ V) ∈ S from (φ.symm_apply_apply V).symm ▸ hV, hxV⟩

/-- The connected double cover of the circle. -/
private def squaring : Over (TopCat.of Circle) :=
  Over.mk (TopCat.ofHom (⟨fun z ↦ z ^ 2, by fun_prop⟩ : C(Circle, Circle)))

-- The sections of the double cover form an object of `Shv` of the circle.
example :
    functionSpaceVertexEquiv _ _ (strictPresheafDiagramOfSpace (relativeSingularPresheaf squaring)
      (singularSections_kan squaring)) ∈
        (sheavesOfSpace (ULift.{1} Circle) spaces.{0}).obj (op ⦋0⦌) := by
  rw [mem_sheavesOfSpace_vertex]
  exact singularSections_isSheaf squaring

-- They satisfy strict descent for all open covers, not only on a chosen basis.
example : IsSimplicialPresheafSheaf
    (fun (U : Opens Circle) (S : Set (Opens Circle)) ↦ (U : Set Circle) ⊆ ⋃ V ∈ S, (V : Set Circle))
    (relativeSingularPresheaf squaring) :=
  (isSimplicialPresheafSheaf_iff_isSheaf _ _ (singularSections_kan squaring)).2
    (singularSections_isSheaf squaring)

end SingularSections

section NotSheaf

/-- One point over each proper open subset and no point over the whole space. -/
private def properPoint : (Opens Bool)ᵒᵖ ⥤ SSet.{0} where
  obj U := (SimplicialObject.const Type).obj (PLift (U.unop ≠ ⊤))
  map f := (SimplicialObject.const Type).map
    (↾fun h ↦ ⟨fun hV ↦ h.down (top_le_iff.1 (hV ▸ leOfHom f.unop))⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem properPoint_kan (V : (Opens Bool)ᵒᵖ) : (properPoint.obj V).KanComplex :=
  kanComplex_const _

private def properOpens : Set (Opens Bool) := {V | V ≠ ⊤}

private theorem properOpens_lower : IsLowerSet properOpens :=
  fun _ _ h hV hW ↦ hV (top_le_iff.1 (hW ▸ h))

private theorem properOpens_covers : ((⊤ : Opens Bool) : Set Bool) ⊆
    ⋃ V ∈ properOpens, (V : Set Bool) := fun x _ ↦
  Set.mem_iUnion₂.2 ⟨⟨{x}, isOpen_discrete _⟩, fun h ↦ Bool.not_ne_self x
    (show (!x) ∈ (⟨{x}, isOpen_discrete _⟩ : Opens Bool) from h ▸ trivial), rfl⟩

/-- The sections over the proper opens have a point, which does not extend. -/
private theorem properPoint_not_strict : ¬ IsSimplicialPresheafSheaf
    (fun (U : Opens Bool) (S : Set (Opens Bool)) ↦ (U : Set Bool) ⊆ ⋃ V ∈ S, (V : Set Bool))
    properPoint := by
  classical
  intro h
  let : LinearOrder properOpens := linearOrderOfSTO WellOrderingRel
  have hs : GeneratesCoveringSieve (Subtype.val : properOpens → Opens Bool) properOpens := fun V ↦
    ⟨fun hV ↦ ⟨⟨V, hV⟩, le_rfl⟩, fun ⟨i, hi⟩ ↦ properOpens_lower hi i.property⟩
  have hw := (isLocalAtCoveringSieve_iff_coveringNerveRestriction properPoint properPoint_kan
    properOpens_lower (fun _ _ ↦ le_top) hs).1
      (h ⊤ properOpens properOpens_lower (fun _ _ ↦ le_top) properOpens_covers)
  let x : (coveringNerveEval properPoint (Subtype.val : properOpens → Opens Bool)) _⦋0⦌ :=
    { app V :=
        { app n := ↾fun a ↦ ⟨fun hV ↦
            let i := orderedSimplexEquiv (J := {i : properOpens // V.unop ≤ i.1}) n.unop a.1 0
            i.1.2 (top_le_iff.1 (hV ▸ i.2))⟩
          naturality _ _ _ := by ext; rfl }
      naturality _ _ _ := by ext; rfl }
  have := simplicialGeometricWeakEquivalences_invertedBy_components _ hw
  obtain ⟨y, -⟩ := ((isIso_iff_bijective _).1 this).2 (π₀.mk x)
  obtain ⟨y, -⟩ := π₀.mk_surjective y
  exact y.down rfl

-- The value on the empty open subset is a point.
example : Unique ((properPoint.obj (op ⊥)) _⦋0⦌) where
  default := ⟨bot_ne_top⟩
  uniq _ := rfl

-- Its diagram in `spaces` is not an object of `Shv` of the two-point space.
example :
    functionSpaceVertexEquiv _ _ (strictPresheafDiagramOfSpace properPoint properPoint_kan) ∉
      (sheavesOfSpace (ULift.{1} Bool) spaces.{0}).obj (op ⦋0⦌) := fun h ↦
  properPoint_not_strict ((isSimplicialPresheafSheaf_iff_mem_sheavesOfSpace _ properPoint_kan).2 h)

end NotSheaf

end HigherToposTheory.Examples.StrictSheavesOfSpace

end
