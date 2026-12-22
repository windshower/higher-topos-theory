module

import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter7.StrictSheafExtensions
import all HigherToposTheory.Chapter7.CoveringNervePresheaf
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion

/-!
# Local boundary fillers below an open subset

Let `U` be an open subset of a space `X`. The presheaf represented by `U` has one section over each
open subset `V ≤ U` and no section over the other open subsets. It is a strict simplicial sheaf with
local boundary fillers below `U`. If `U` is not all of `X`, it is not locally `0`-connective,
because it has no section near the points outside `U`. So `HasLocalBoundaryFillers G U` is weaker
than local fillers on the whole space, and `exists_extension_of_hasLocalBoundaryFillers` applies to
this sheaf while `exists_extension_of_isLocallyConnective` does not.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LocalSimplicialExtensions

variable {X : Type u} [TopologicalSpace X] {U : Opens X}

/-- The sections of the represented presheaf over an open subset `V ≤ U`. -/
private def section' (K : SSet.{u}) {V : (Opens X)ᵒᵖ} (h : V.unop ≤ U) :
    K ⟶ (representableSimplicialPresheaf U).obj V where
  app _ := TypeCat.ofHom fun _ ↦ ULift.up (PLift.up h)
  naturality _ _ _ := rfl

private theorem hom_ext' {K : SSet.{u}} {V : (Opens X)ᵒᵖ}
    (f g : K ⟶ (representableSimplicialPresheaf U).obj V) : f = g := by
  ext n x
  exact Subsingleton.elim (α := ULift (PLift (V.unop ≤ U))) _ _

/-- The values are Kan complexes. -/
theorem kanComplex_representable (V : (Opens X)ᵒᵖ) :
    ((representableSimplicialPresheaf U).obj V).KanComplex := by
  refine (kanComplex_iff_hornFilling _).2 fun n i f ↦ ?_
  obtain ⟨j, hj⟩ := exists_ne i
  let v := SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ f)
  exact ⟨section' _ v.down.down, hom_ext' _ _⟩

/-- There are local boundary fillers below `U`. -/
theorem hasLocalBoundaryFillers_representable :
    HasLocalBoundaryFillers (representableSimplicialPresheaf U) U :=
  fun V hV _ _ _ hx ↦ ⟨V, le_rfl, hx, section' _ hV, hom_ext' _ _⟩

/-- The map from the empty simplicial set `∂Δ[0]`. -/
private def zeroBoundary (K : SSet.{u}) : (∂Δ[0] : SSet.{u}) ⟶ K :=
  Subcomplex.homOfLE (SSet.boundary_zero.le) ≫ Subcomplex.isInitialBot.to K

/-- If `U` is not all of `X`, there are no local fillers near the other points of `X`. -/
theorem not_isLocallyConnective_representable (hU : U ≠ ⊤) :
    ¬ IsLocallyConnective id (representableSimplicialPresheaf U) 0 := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x, x ∉ U := by
    by_contra h'
    exact hU (top_le_iff.1 fun x _ ↦ by_contra fun hx ↦ h' ⟨x, hx⟩)
  obtain ⟨ι, V, hV, hcov, hfill⟩ := h ⊤ 0 le_rfl (zeroBoundary _)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov (Opens.mem_top x))
  obtain ⟨s, -⟩ := hfill i
  exact hx ((SSet.yonedaEquiv s).down.down hi)

/-- For a cover of `V` the restriction map to the covering nerve is an isomorphism: both sides have
exactly one simplex in each degree if `V ≤ U`, and no simplices otherwise. -/
private theorem isIso_coveringNerveRestriction {I : Type u} [LinearOrder I] {s : I → Opens X}
    {V : Opens X} (hs : ∀ i, s i ≤ V) (hcov : (V : Set X) ⊆ ⋃ i, (s i : Set X)) :
    IsIso (coveringNerveRestriction (representableSimplicialPresheaf U) hs) := by
  have (n : SimplexCategoryᵒᵖ) :
      IsIso ((coveringNerveRestriction (representableSimplicialPresheaf U) hs).app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun a b _ ↦ ?_, fun α ↦ ⟨ULift.up (PLift.up ?_), ?_⟩⟩
    · exact Subsingleton.elim (α := ULift (PLift (V ≤ U))) a b
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hx)
      let z : ((coveringNervePresheaf s).obj (op (s i))).obj (op ⦋0⦌) :=
        (orderedSimplexEquiv ⦋0⦌).symm ⟨fun _ ↦ ⟨i, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩
      let y : (stdSimplex.{u}.obj n.unop).obj (op ⦋0⦌) :=
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n.unop 0)
      exact ((α.app (op (s i))).app (op ⦋0⦌) (z, y)).down.down hi
    · exact NatTrans.ext (funext fun W ↦ hom_ext' _ _)
  exact NatIso.isIso_of_isIso_app _

/-- The represented presheaf is a strict simplicial sheaf. -/
theorem isSimplicialPresheafSheaf_representable :
    IsSimplicialPresheafSheaf (openCoverCoverage id) (representableSimplicialPresheaf U) := by
  refine (isSimplicialPresheafSheaf_iff_coveringNerveRestriction _ _
    ((isProjectivelyFibrant_iff_kanValues _).2 kanComplex_representable)).2
      fun V S hS hV hcov ↦ ?_
  classical
  have hs : GeneratesCoveringSieve (Subtype.val : S → Opens X) S := fun W ↦
    ⟨fun hW ↦ ⟨⟨W, hW⟩, le_rfl⟩, fun ⟨i, hi⟩ ↦ hS hi i.2⟩
  have hcov' : (V : Set X) ⊆ ⋃ i : S, (i.1 : Set X) := by
    rw [← Set.biUnion_eq_iUnion S fun W _ ↦ (W : Set X)]
    exact hcov
  let : LinearOrder S := linearOrderOfSTO WellOrderingRel
  have := isIso_coveringNerveRestriction (U := U) (s := Subtype.val) (fun i : S ↦ hV i.1 i.2) hcov'
  exact ⟨S, inferInstance, Subtype.val, hs,
    MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _⟩

/-- The extension theorem applies to the represented sheaf. -/
example [NormalSpace U] [ParacompactSpace U] {n : ℕ} (hU : HasCoveringDimLE U n)
    {D : SSet.{u}} [D.Finite] (S : D.Subcomplex)
    (g : (S : SSet.{u}) ⟶ (representableSimplicialPresheaf U).obj (op U)) :
    ∃ h : D ⟶ (representableSimplicialPresheaf U).obj (op U), S.ι ≫ h = g :=
  exists_extension_of_hasLocalBoundaryFillers kanComplex_representable
    isSimplicialPresheafSheaf_representable hasLocalBoundaryFillers_representable hU S g

end HigherToposTheory.Examples.LocalSimplicialExtensions
