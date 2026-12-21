module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter7.CoherentSpaceSheaves

import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection

/-!
# Limits of sheaves on a space are computed on sections

Let `X` be a topological space and `C` a quasicategory, and let `Shv(X; C)` be the quasicategory of
sheaves of [HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781). The
sheaf condition asks that certain cones become limit cones. Limits in functor categories are
pointwise and commute with limits, so a pointwise limit of sheaves is again a sheaf.

* `isSheaf_of_pointwise_limitDiagram`: a pointwise limit of sheaves is a sheaf.
* `exists_limitDiagram_sheavesOfSpace`, `isLimitDiagram_sheavesOfSpace_iff`: for a diagram of any
  shape whose diagrams of sections have limits, the limit of sheaves exists, and a cone is a limit
  cone exactly when its sections over each open subset form a limit cone.
* `admitsFiniteColimits_op_sheavesOfSpace`, `isLeftExact_sheafEvaluation`,
  `isLeftExact_sheavesOfSpace_ι`: finite limits of sheaves, and two left exact functors.
* `isPullbackSquare_sheavesOfSpace_iff`, `isFinal_sheavesOfSpace_iff`: pullback squares and final
  objects are detected on sections.

For `C = spaces.{u}` the diagrams of sections have limits for every small shape. No smallness of
`X` is needed.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}} {K : SSet.{u}}

/-- Evaluation of sheaves at an open subset `U`: the functor `Shv(X; C) ⟶ C`, `F ↦ F(U)`. -/
@[expose] def sheafEvaluation (C : SSet.{u}) (U : Opens X) : (sheavesOfSpace X C : SSet.{u}) ⟶ C :=
  (sheavesOfSpace X C).ι ≫ evalAtVertex (posetOpVertex U) C

/-- The sections over `U` of a sheaf are the value at `U` of its underlying presheaf. -/
theorem sheafEvaluation_app_vertex (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) (U : Opens X) :
    (sheafEvaluation C U).app (op ⦋0⦌) F =
      ((functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C).symm F.val).app (op ⦋0⦌)
        (posetOpVertex U) := by
  have h := evalAtVertex_app_functionSpaceVertexEquiv
    ((functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C).symm F.val) (posetOpVertex U)
  rw [Equiv.apply_symm_apply] at h
  exact h

private theorem isLimitDiagram_evalAtVertex
    {q : simplicialLeftCone K ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj C}
    (h : ∀ U : Opens X, IsLimitDiagram (q ≫ evalAtVertex (posetOpVertex U) C))
    (x : (nerve (Opens X)ᵒᵖ) _⦋0⦌) : IsLimitDiagram (q ≫ evalAtVertex x C) := by
  obtain ⟨U, rfl⟩ := nerveVertex_surjective x
  exact h U.unop

/-- **A pointwise limit of sheaves is a sheaf.** Let `q` be a cone of presheaves whose values over
every open subset form a limit cone. If all presheaves in the base of `q` are sheaves, then so is
the presheaf at the cone point. -/
theorem isSheaf_of_pointwise_limitDiagram [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj C)
    (hq : ∀ U : Opens X, IsLimitDiagram (q ≫ evalAtVertex (posetOpVertex U) C))
    (hs : ∀ k : K _⦋0⦌, IsSheaf ((functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C).symm
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsSheaf ((functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) :=
  fun U S hS ↦ isLimitDiagram_comp_of_pointwise (posetCone (· ∈ S) U) q
    (fun _ ↦ isLimitDiagram_evalAtVertex hq _) (fun k ↦ hs k U S hS)

/-- A cone in `Shv(X; C)` is a limit cone if its sections over every open subset form limit cones.
No existence of limits is assumed. -/
theorem isLimitDiagram_sheavesOfSpace_of_evaluation [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (sheavesOfSpace X C : SSet.{u}))
    (h : ∀ U : Opens X, IsLimitDiagram (q ≫ sheafEvaluation C U)) : IsLimitDiagram q := by
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q
    (isLimitDiagram_functor_of_pointwise _ (isLimitDiagram_evalAtVertex h))

/-- **Limits of sheaves exist and are computed on sections.** If the diagram of sections over each
open subset has a limit, then the diagram of sheaves has a limit cone whose sections over each open
subset form a limit cone. -/
theorem exists_limitDiagram_sheavesOfSpace [C.Quasicategory]
    (p : K ⟶ (sheavesOfSpace X C : SSet.{u}))
    (h : ∀ U : Opens X, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = p ≫ sheafEvaluation C U ∧ IsLimitDiagram c) :
    ∃ q : simplicialLeftCone K ⟶ (sheavesOfSpace X C : SSet.{u}),
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q ∧
        ∀ U : Opens X, IsLimitDiagram (q ≫ sheafEvaluation C U) := by
  obtain ⟨c, hc, -, hval⟩ := exists_pointwiseLimitDiagram (p ≫ (sheavesOfSpace X C).ι) (fun x ↦ by
    obtain ⟨U, rfl⟩ := nerveVertex_surjective x
    exact h U.unop)
  have hbase (k : K _⦋0⦌) : sheafObjects X C (SSet.HomotopyCategory.mk
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    rw [hc]
    exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property
  have hrange : Subcomplex.range c ≤ sheavesOfSpace X C := by
    apply simplicialJoin_range_le_fullSubcategory
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact isSheaf_of_pointwise_limitDiagram c (fun U ↦ hval _) hbase
    · exact range_le_fullSubcategory_of_vertices _ _ hbase
  have hq (U : Opens X) : Subcomplex.lift c hrange ≫ sheafEvaluation C U =
      c ≫ evalAtVertex (posetOpVertex U) C := by
    rw [sheafEvaluation, ← Category.assoc, Subcomplex.lift_ι]
  have hval' (U : Opens X) : IsLimitDiagram (Subcomplex.lift c hrange ≫ sheafEvaluation C U) :=
    (hq U).symm ▸ hval _
  refine ⟨Subcomplex.lift c hrange, ?_, isLimitDiagram_sheavesOfSpace_of_evaluation _ hval', hval'⟩
  apply (cancel_mono (sheavesOfSpace X C).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hc]

/-- **Limits of sheaves are computed on sections.** A cone in `Shv(X; C)` whose diagrams of
sections have limits is a limit cone exactly when its sections over every open subset form a limit
cone. -/
theorem isLimitDiagram_sheavesOfSpace_iff [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (sheavesOfSpace X C : SSet.{u}))
    (h : ∀ U : Opens X, ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c =
      (simplicialLeftConeDiagram.app K ≫ q) ≫ sheafEvaluation C U ∧ IsLimitDiagram c) :
    IsLimitDiagram q ↔ ∀ U : Opens X, IsLimitDiagram (q ≫ sheafEvaluation C U) := by
  refine ⟨fun hq U ↦ ?_, isLimitDiagram_sheavesOfSpace_of_evaluation q⟩
  obtain ⟨r, hr, hlim, hval⟩ := exists_limitDiagram_sheavesOfSpace _ h
  exact isLimitDiagram_comp_of_base_eq _ hr.symm hq hlim (hval U)

/-- If the diagrams of sections have limits, then a cone of sheaves is a limit cone of presheaves
exactly when it is a limit cone of sheaves. -/
theorem isLimitDiagram_sheavesOfSpace_ι_iff [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (sheavesOfSpace X C : SSet.{u}))
    (h : ∀ U : Opens X, ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c =
      (simplicialLeftConeDiagram.app K ≫ q) ≫ sheafEvaluation C U ∧ IsLimitDiagram c) :
    IsLimitDiagram (q ≫ (sheavesOfSpace X C).ι) ↔ IsLimitDiagram q := by
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  refine ⟨isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q, fun hq ↦ ?_⟩
  exact isLimitDiagram_functor_of_pointwise _
    (isLimitDiagram_evalAtVertex ((isLimitDiagram_sheavesOfSpace_iff q h).1 hq))

/-! ### Finite limits -/

section Finite

variable (hC : AdmitsFiniteColimits C.op)
include hC

private theorem exists_limitDiagram_of_finite [K.Finite] (p : K ⟶ C) :
    ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c := by
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p
  exact ⟨_, (simplicialOvercategoryVertexEquiv p c).property,
    (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩

variable [C.Quasicategory]

/-- If `C` has finite limits, a finite cone of sheaves is a limit cone exactly when its sections
over every open subset form a limit cone. -/
theorem isLimitDiagram_sheavesOfSpace_iff_of_finite [K.Finite]
    (q : simplicialLeftCone K ⟶ (sheavesOfSpace X C : SSet.{u})) :
    IsLimitDiagram q ↔ ∀ U : Opens X, IsLimitDiagram (q ≫ sheafEvaluation C U) :=
  isLimitDiagram_sheavesOfSpace_iff q fun _ ↦ exists_limitDiagram_of_finite hC _

variable (X) in
/-- `Shv(X; C)` has finite limits if `C` has them. (The Book states finite limits as finite
colimits in the opposite.) -/
theorem admitsFiniteColimits_op_sheavesOfSpace :
    AdmitsFiniteColimits (sheavesOfSpace X C : SSet.{u}).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim, -⟩ :=
    exists_limitDiagram_sheavesOfSpace p fun _ ↦ exists_limitDiagram_of_finite hC _
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- Evaluation at an open subset is left exact on sheaves. -/
theorem isLeftExact_sheafEvaluation (U : Opens X) : IsLeftExact (sheafEvaluation C U) :=
  (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOfSpace X hC) _).2 fun _ _ q hq ↦
      (isLimitDiagram_sheavesOfSpace_iff_of_finite hC q).1 hq U

variable (X) in
/-- The inclusion of sheaves into presheaves is left exact. -/
theorem isLeftExact_sheavesOfSpace_ι : IsLeftExact (sheavesOfSpace X C).ι := by
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOfSpace X hC) _).2 fun _ _ q hq ↦
      (isLimitDiagram_sheavesOfSpace_ι_iff q fun _ ↦ exists_limitDiagram_of_finite hC _).2 hq

/-- A square of sheaves is a pullback square exactly when its sections over every open subset form
a pullback square. -/
theorem isPullbackSquare_sheavesOfSpace_iff
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (sheavesOfSpace X C : SSet.{u})) :
    IsPullbackSquare s ↔ ∀ U : Opens X, IsPullbackSquare (s ≫ sheafEvaluation C U) :=
  isLimitDiagram_sheavesOfSpace_iff_of_finite hC (K := (horn 2 (2 : Fin 3) : SSet.{u})) _

/-- Every cospan of sheaves extends to a pullback square. By `isPullbackSquare_sheavesOfSpace_iff`
its sections over each open subset form a pullback square. -/
theorem exists_isPullbackSquare_sheavesOfSpace
    (p : (horn 2 (2 : Fin 3) : SSet.{u}) ⟶ (sheavesOfSpace X C : SSet.{u})) :
    ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (sheavesOfSpace X C : SSet.{u}),
      simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ s = p ∧ IsPullbackSquare s := by
  obtain ⟨q, hq, hlim, -⟩ :=
    exists_limitDiagram_sheavesOfSpace p fun _ ↦ exists_limitDiagram_of_finite hC _
  let r : simplicialJoin (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ⟶
    (sheavesOfSpace X C : SSet.{u}) := q
  have hr : horn22LeftConeIsoSquare.hom ≫ horn22LeftConeIsoSquare.inv ≫ r = r :=
    Iso.hom_inv_id_assoc _ _
  refine ⟨horn22LeftConeIsoSquare.inv ≫ r, ?_, ?_⟩
  · rw [hr]
    exact hq
  · rw [IsPullbackSquare, hr]
    exact hlim

end Finite

/-! ### Final sheaves -/

/-- The empty diagram shape, in the form used for the empty covering sieve. -/
private abbrev emptyShape : SSet.{u} :=
  nerve (posetSubBelow (fun _ : PUnit.{u + 1} ↦ False) PUnit.unit)ᵒᵖ

private instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptyShape.{u}.obj n) :=
  ⟨fun x ↦ (x.obj 0).unop.2.2⟩

private theorem const_app_vertex {A D : SSet.{u}} (d : D _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const d : A ⟶ D).app (op ⦋0⦌) a = d :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ D.map f.op d) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
    (by rw [op_id, D.map_id]; rfl)

/-- A vertex is final exactly when the constant cone at it over the empty diagram is a limit
cone. -/
private theorem isFinal_iff_constCone {D : SSet.{u}} [D.Quasicategory] (d : D _⦋0⦌) :
    IsFinal D d ↔ IsLimitDiagram (K := emptyShape) (SSet.const d) := by
  have : IsEmpty (posetSubBelow (fun _ : PUnit.{u + 1} ↦ False) PUnit.unit) := ⟨fun x ↦ x.2.2⟩
  have h := isFinal_iff_isLimitDiagram_posetCone_empty
    (fun _ : PUnit.{u + 1} ↦ False) (SSet.const d) PUnit.unit
  rwa [SSet.comp_const, const_app_vertex] at h

private theorem isFinal_app_iff {A D : SSet.{u}} [D.Quasicategory] (f : A ⟶ D) (a : A _⦋0⦌) :
    IsFinal D (f.app (op ⦋0⦌) a) ↔ IsLimitDiagram (K := emptyShape)
      ((SSet.const a : simplicialLeftCone emptyShape ⟶ A) ≫ f) :=
  (isFinal_iff_constCone _).trans (Iff.of_eq (congrArg
    (fun d : simplicialLeftCone emptyShape ⟶ D ↦ IsLimitDiagram d) (SSet.const_comp a f).symm))

private theorem emptyShape_hom_ext {D : SSet.{u}} (f g : emptyShape ⟶ D) : f = g := by
  ext n x
  exact isEmptyElim x

/-- If `C` has a final object, then a sheaf is final exactly when its sections over every open
subset are final. -/
theorem isFinal_sheavesOfSpace_iff [C.Quasicategory] (hC : ∃ c, IsFinal C c)
    (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) :
    IsFinal (sheavesOfSpace X C : SSet.{u}) F ↔
      ∀ U : Opens X, IsFinal C ((sheafEvaluation C U).app (op ⦋0⦌) F) := by
  obtain ⟨c, hc⟩ := hC
  exact (isFinal_iff_constCone F).trans ((isLimitDiagram_sheavesOfSpace_iff _ fun _ ↦
    ⟨SSet.const c, emptyShape_hom_ext _ _, (isFinal_iff_constCone c).1 hc⟩).trans
      (forall_congr' fun _ ↦ (isFinal_app_iff _ F).symm))

/-- The constant presheaf at a final object is a sheaf. -/
theorem isSheaf_const_of_isFinal [C.Quasicategory] {c : C _⦋0⦌} (hc : IsFinal C c) :
    IsSheaf (SSet.const c : nerve (Opens X)ᵒᵖ ⟶ C) := by
  have h := isSheaf_of_pointwise_limitDiagram (X := X) (K := emptyShape)
    (SSet.const (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C (SSet.const c)))
    (fun U ↦ (isFinal_app_iff _ _).1 (by
      rwa [evalAtVertex_app_functionSpaceVertexEquiv, const_app_vertex])) (fun k ↦ isEmptyElim k)
  rwa [const_app_vertex, Equiv.symm_apply_apply] at h

variable (X) in
/-- `Shv(X; C)` has a final object if `C` has one. -/
theorem exists_isFinal_sheavesOfSpace [C.Quasicategory] (hC : ∃ c, IsFinal C c) :
    ∃ F, IsFinal (sheavesOfSpace X C : SSet.{u}) F := by
  obtain ⟨c, hc⟩ := hC
  refine ⟨⟨functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C (SSet.const c),
    (mem_sheavesOfSpace_vertex _).2 (isSheaf_const_of_isFinal hc)⟩,
      (isFinal_sheavesOfSpace_iff ⟨c, hc⟩ _).2 fun U ↦ ?_⟩
  rwa [sheafEvaluation_app_vertex, Equiv.symm_apply_apply, const_app_vertex]

/-! ### Sheaves of spaces -/

section Spaces

/-- The quasicategory of small spaces has finite limits. -/
theorem admitsFiniteColimits_op_spaces : AdmitsFiniteColimits spaces.{u}.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K hK p ↦ ?_
  let : K.Finite := hK
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  obtain ⟨q, hq, -, hlim⟩ := exists_limitDiagram_spaces p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

variable {X : Type (u + 1)} [TopologicalSpace X] {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

/-- Every small diagram of sheaves of spaces has a limit cone, and its sections over each open
subset form a limit cone. The space `X` need not be small. -/
theorem exists_limitDiagram_sheavesOfSpace_spaces
    (p : K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) :
    ∃ q : simplicialLeftCone K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q ∧
        ∀ U : Opens X, IsLimitDiagram (q ≫ sheafEvaluation spaces.{u} U) :=
  exists_limitDiagram_sheavesOfSpace p fun _ ↦
    let ⟨c, hc, _, hlim⟩ := exists_limitDiagram_spaces _
    ⟨c, hc, hlim⟩

/-- A small cone of sheaves of spaces is a limit cone exactly when its sections over every open
subset form a limit cone of spaces. -/
theorem isLimitDiagram_sheavesOfSpace_spaces_iff
    (q : simplicialLeftCone K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) :
    IsLimitDiagram q ↔ ∀ U : Opens X, IsLimitDiagram (q ≫ sheafEvaluation spaces.{u} U) :=
  isLimitDiagram_sheavesOfSpace_iff q fun _ ↦
    let ⟨c, hc, _, hlim⟩ := exists_limitDiagram_spaces _
    ⟨c, hc, hlim⟩

end Spaces

end

end HigherToposTheory
