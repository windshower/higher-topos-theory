module

public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
public import HigherToposTheory.Chapter7.PosetConeCofinality
public import HigherToposTheory.Chapter7.SheafLimits

import HigherToposTheory.Chapter4.CofinalUndercategories
import all HigherToposTheory.Chapter5.FilteredSpaceColimits

/-!
# Direct images of sheaves

Let `p : X ⟶ Y` be a continuous map and `F` a sheaf on `X` with values in a quasicategory `C`. The
direct image `p_* F` is the sheaf `V ↦ F(p⁻¹ V)` on `Y`. We define it on the ∞-categories
`Shv(X; C)` of [HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781), as
the map of simplicial sets given by precomposition with `p⁻¹`. Nothing else is assumed about `X`,
`Y` and `C`.

If `p` is closed, then for every subset `S` of `Y` the sets `p⁻¹ V`, for the open sets `V` that
contain `S`, are cofinal among the open neighbourhoods of `p⁻¹ S`. So the colimit of `F(U)` over the
open neighbourhoods `U` of `p⁻¹ S` can be computed with the sets `U = p⁻¹ V`. For a point `S = {y}`
this describes the stalk of `p_* F` at `y`.

## Main definitions and results

- `fullSubcategoryPre`: precomposition with a map `i`, on full subcategories of functors.
- `preimageOpens p`: the monotone map `V ↦ p⁻¹ V` on open subsets.
- `isSheaf_comp_preimageOpens`: the sheaf condition for the direct image.
- `sheafDirectImage p C : Shv(X; C) ⟶ Shv(Y; C)`, with its values
  `sheafDirectImage_sheafEvaluation`, and `sheafDirectImage_id` and `sheafDirectImage_comp`.
- `isCofinal_preimageNeighborhoods`: the cofinality statement for a closed map.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Precomposition on full subcategories of functors -/

section Pre

variable {A B C : SSet.{u}} {P : ObjectProperty ((ihom B).obj C).HomotopyCategory}
  {Q : ObjectProperty ((ihom A).obj C).HomotopyCategory}

/-- Let `P` and `Q` be full subcategories of `Fun(B, C)` and `Fun(A, C)`. If precomposition with
`i : A ⟶ B` sends the objects of `P` to objects of `Q`, then it is a functor from `P` to `Q`. -/
def fullSubcategoryPre (i : A ⟶ B) (h : ∀ F : B ⟶ C,
      functionSpaceVertexEquiv B C F ∈ (fullSubcategory _ P).obj (op ⦋0⦌) →
        functionSpaceVertexEquiv A C (i ≫ F) ∈ (fullSubcategory _ Q).obj (op ⦋0⦌)) :
    (fullSubcategory _ P : SSet.{u}) ⟶ (fullSubcategory _ Q : SSet.{u}) :=
  Subcomplex.lift ((fullSubcategory _ P).ι ≫ (pre i).app C) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv B C).surjective x.1
    refine (mem_fullSubcategory_obj_zero Q _).1 ?_
    change ((pre i).app C).app (op ⦋0⦌) x.1 ∈ _
    rw [← hF, functionSpaceVertexEquiv_pre]
    exact h F (hF ▸ x.2))

variable (i : A ⟶ B) (h : ∀ F : B ⟶ C,
  functionSpaceVertexEquiv B C F ∈ (fullSubcategory _ P).obj (op ⦋0⦌) →
    functionSpaceVertexEquiv A C (i ≫ F) ∈ (fullSubcategory _ Q).obj (op ⦋0⦌))

@[reassoc]
theorem fullSubcategoryPre_ι : fullSubcategoryPre i h ≫ (fullSubcategory _ Q).ι =
    (fullSubcategory _ P).ι ≫ (pre i).app C :=
  Subcomplex.lift_ι _ _

/-- On objects, `fullSubcategoryPre i` sends a diagram `F` to `i ≫ F`. -/
theorem fullSubcategoryPre_vertex (x : (fullSubcategory _ P : SSet.{u}) _⦋0⦌) :
    (functionSpaceVertexEquiv A C).symm ((fullSubcategoryPre i h).app (op ⦋0⦌) x).val =
      i ≫ (functionSpaceVertexEquiv B C).symm x.val := by
  rw [Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  rfl

/-- Evaluation at a vertex `a` after precomposition with `i` is evaluation at `i a`. -/
@[reassoc]
theorem fullSubcategoryPre_evalAtVertex (a : A _⦋0⦌) :
    fullSubcategoryPre i h ≫ (fullSubcategory _ Q).ι ≫ evalAtVertex a C =
      (fullSubcategory _ P).ι ≫ evalAtVertex (i.app (op ⦋0⦌) a) C := by
  rw [fullSubcategoryPre_ι_assoc, evalAtVertex_pre]

end Pre

/-! ### The direct image -/

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The preimage of open subsets, as a monotone map. -/
@[expose] def preimageOpens (p : C(X, Y)) : Opens Y →o Opens X where
  toFun := Opens.comap p
  monotone' _ _ h := Opens.comap_mono p h

@[simp] theorem coe_preimageOpens (p : C(X, Y)) (V : Opens Y) :
    (preimageOpens p V : Set X) = p ⁻¹' V := rfl

/-- The preimages of a covering sieve on `V` generate a covering sieve on `p⁻¹ V`. -/
theorem isCoveringSieve_preimageOpens (p : C(X, Y)) {V : Opens Y} {S : Set (Opens Y)}
    (hS : IsCoveringSieve V S) :
    IsCoveringSieve (preimageOpens p V) {W | ∃ V' ∈ S, W ≤ preimageOpens p V'} := by
  refine ⟨fun W W' h ⟨V', hV', hW⟩ ↦ ⟨V', hV', h.trans hW⟩, fun W ⟨V', hV', hW⟩ ↦
    hW.trans ((preimageOpens p).monotone (hS.2.1 V' hV')), fun x hx ↦ ?_⟩
  obtain ⟨V', hV', hxV'⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
  exact Set.mem_iUnion₂.2 ⟨preimageOpens p V', ⟨V', hV', le_rfl⟩, hxV'⟩

/-- **The direct image of a sheaf is a sheaf.** Let `p : X ⟶ Y` be continuous. If `F` is a sheaf on
`X`, then `V ↦ F(p⁻¹ V)` is a sheaf on `Y`. -/
theorem isSheaf_comp_preimageOpens (p : C(X, Y)) {C : SSet.{u}} [C.Quasicategory]
    {F : nerve (Opens X)ᵒᵖ ⟶ C} (hF : IsSheaf F) :
    IsSheaf (nerveMap (preimageOpens p).monotone.functor.op ≫ F) := fun V S hS ↦ by
  -- For `W ⊆ p⁻¹ V'` the members of `S` whose preimage contains `W` are closed under intersection.
  refine (isLimitDiagram_posetCone_comp_iff (preimageOpens p) F (Q := (· ∈ S))
    (Q' := (· ∈ {W | ∃ V' ∈ S, W ≤ preimageOpens p V'})) (fun V' _ hV' ↦ ⟨V', hV', le_rfl⟩)
    fun W _ hW ↦ ⟨?_, .inr ?_⟩).2 (hF _ _ (isCoveringSieve_preimageOpens p hS))
  · obtain ⟨V', hV', hW⟩ := hW
    exact ⟨V', hS.2.1 V' hV', hV', hW⟩
  · exact fun V₁ ⟨h₁, hS₁, hW₁⟩ V₂ ⟨_, _, hW₂⟩ ↦ ⟨V₁ ⊓ V₂,
      ⟨inf_le_left.trans h₁, hS.1 inf_le_left hS₁, fun x hx ↦ ⟨hW₁ hx, hW₂ hx⟩⟩,
      inf_le_left, inf_le_right⟩

section DirectImage

variable (p : C(X, Y)) (C : SSet.{u}) [C.Quasicategory]

/-- **The direct image of sheaves** along a continuous map `p : X ⟶ Y`: the functor
`p_* : Shv(X; C) ⟶ Shv(Y; C)` with `(p_* F)(V) = F(p⁻¹ V)`. -/
def sheafDirectImage : (sheavesOfSpace X C : SSet.{u}) ⟶ (sheavesOfSpace Y C : SSet.{u}) :=
  fullSubcategoryPre (nerveMap (preimageOpens p).monotone.functor.op) fun F hF ↦
    (mem_sheavesOfSpace_vertex _).2
      (isSheaf_comp_preimageOpens p ((mem_sheavesOfSpace_vertex F).1 hF))

/-- The direct image is precomposition with `V ↦ p⁻¹ V` on underlying presheaves. -/
@[reassoc]
theorem sheafDirectImage_ι : sheafDirectImage p C ≫ (sheavesOfSpace Y C).ι =
    (sheavesOfSpace X C).ι ≫
      (pre (nerveMap (preimageOpens p).monotone.functor.op)).app C :=
  fullSubcategoryPre_ι _ _

/-- The value of the direct image at `V` is the value at `p⁻¹ V`, as an equality of functors on
`Shv(X; C)`. -/
@[reassoc]
theorem sheafDirectImage_sheafEvaluation (V : Opens Y) :
    sheafDirectImage p C ≫ sheafEvaluation C V = sheafEvaluation C (preimageOpens p V) := by
  rw [sheafEvaluation, sheafEvaluation]
  refine (fullSubcategoryPre_evalAtVertex _ _ _).trans ?_
  exact congrArg (fun x ↦ (sheavesOfSpace X C).ι ≫ evalAtVertex x C) (ComposableArrows.ext₀ rfl)

variable {C}

/-- The diagram of the direct image of a sheaf. -/
theorem sheafDiagram_sheafDirectImage (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) :
    sheafDiagram ((sheafDirectImage p C).app (op ⦋0⦌) F) =
      nerveMap (preimageOpens p).monotone.functor.op ≫ sheafDiagram F :=
  fullSubcategoryPre_vertex _ _ F

/-- The values of the direct image of a sheaf. -/
theorem sheafValue_sheafDirectImage (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) (V : Opens Y) :
    sheafValue ((sheafDirectImage p C).app (op ⦋0⦌) F) V = sheafValue F (preimageOpens p V) := by
  rw [sheafValue, sheafDiagram_sheafDirectImage]
  exact congrArg ((sheafDiagram F).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

variable (C)

/-- The direct image along the identity is the identity. -/
theorem sheafDirectImage_id : sheafDirectImage (ContinuousMap.id X) C = 𝟙 _ := by
  apply (cancel_mono (sheavesOfSpace X C).ι).1
  have h : nerveMap (preimageOpens (ContinuousMap.id X)).monotone.functor.op = 𝟙 _ :=
    (nerveFunctor.{u, u}).map_id (Cat.of (Opens X)ᵒᵖ)
  rw [sheafDirectImage_ι, h, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id,
    Category.id_comp]

/-- Direct images compose: `(q ∘ p)_* = q_* ∘ p_*`. -/
theorem sheafDirectImage_comp (q : C(Y, Z)) :
    sheafDirectImage (q.comp p) C = sheafDirectImage p C ≫ sheafDirectImage q C := by
  apply (cancel_mono (sheavesOfSpace Z C).ι).1
  have h : nerveMap (preimageOpens (q.comp p)).monotone.functor.op =
      nerveMap (preimageOpens q).monotone.functor.op ≫
        nerveMap (preimageOpens p).monotone.functor.op := rfl
  rw [Category.assoc, sheafDirectImage_ι, sheafDirectImage_ι, sheafDirectImage_ι_assoc, h,
    MonoidalClosed.pre_map, NatTrans.comp_app]

end DirectImage

/-! ### Neighbourhoods of preimages under a closed map -/

/-- **Tube lemma for a closed map.** Let `p : X ⟶ Y` be a closed map and `U` an open set that
contains `p⁻¹ S`. Then there is an open set `V` which contains `S` and satisfies `p⁻¹ V ⊆ U`. -/
theorem exists_isOpen_preimage_subset {p : X → Y} (hp : IsClosedMap p) {S : Set Y} {U : Set X}
    (hU : IsOpen U) (h : p ⁻¹' S ⊆ U) : ∃ V : Set Y, IsOpen V ∧ S ⊆ V ∧ p ⁻¹' V ⊆ U :=
  ⟨Set.kernImage p U, isClosedMap_iff_kernImage.1 hp hU, Set.subset_kernImage_iff.2 h,
    Set.subset_kernImage_iff.1 le_rfl⟩

/-- Preimages of the open sets that contain `S`, as open sets that contain `p⁻¹ S`. -/
@[expose] def preimageNeighborhoods (p : C(X, Y)) (S : Set Y) :
    posetSub (fun V : Opens Y ↦ S ⊆ V) →o posetSub (fun U : Opens X ↦ p ⁻¹' S ⊆ U) where
  toFun V := ⟨preimageOpens p V.1, Set.preimage_mono V.2⟩
  monotone' _ _ h := (preimageOpens p).monotone h

/-- **Open neighbourhoods of `p⁻¹ S`.** Let `p : X ⟶ Y` be a closed continuous map and `S` a subset
of `Y`. Then the preimages of the open sets that contain `S` are cofinal among the open sets that
contain `p⁻¹ S`: a colimit of the values `F(U)` for all `U ⊇ p⁻¹ S` can be computed with the values
`F(p⁻¹ V)` for all `V ⊇ S`. -/
theorem isCofinal_preimageNeighborhoods {p : C(X, Y)} (hp : IsClosedMap p) (S : Set Y) :
    IsCofinal (nerveMap (preimageNeighborhoods p S).monotone.functor.op) := by
  refine isCofinal_nerveMap_op_of_directedOn _ fun U ↦ ⟨?_, .inl fun V₁ h₁ V₂ h₂ ↦ ?_⟩
  · obtain ⟨V, hV, hSV, hVU⟩ := exists_isOpen_preimage_subset hp U.1.2 U.2
    exact ⟨⟨⟨V, hV⟩, hSV⟩, hVU⟩
  · exact ⟨⟨V₁.1 ⊔ V₂.1, V₁.2.trans Set.subset_union_left⟩,
      fun _ hx ↦ hx.elim (fun h ↦ h₁ h) fun h ↦ h₂ h, show V₁.1 ≤ _ from le_sup_left,
      show V₂.1 ≤ _ from le_sup_right⟩

/-- **The colimit over the neighbourhoods of `p⁻¹ S`.** Let `p : X ⟶ Y` be a closed continuous map,
`S` a subset of `Y` and `F` a presheaf on the open subsets of `X`. A colimit cocone `q` for the
values `F(U)` with `U ⊇ p⁻¹ S` restricts to a colimit cocone with the same cone point for the values
`F(p⁻¹ V)` with `V ⊇ S`. -/
theorem exists_isColimitDiagram_preimageNeighborhoods {p : C(X, Y)} (hp : IsClosedMap p)
    (S : Set Y) {C : SSet.{u}} [C.Quasicategory] (F : nerve (Opens X)ᵒᵖ ⟶ C)
    {q : simplicialRightCone (nerve (posetSub fun U : Opens X ↦ p ⁻¹' S ⊆ U)ᵒᵖ) ⟶ C}
    (h : simplicialRightConeDiagram.app _ ≫ q = nerveMap (posetSubIncl _) ≫ F)
    (hq : IsColimitDiagram q) :
    ∃ r : simplicialRightCone (nerve (posetSub fun V : Opens Y ↦ S ⊆ V)ᵒᵖ) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ r =
        nerveMap (posetSubIncl _) ≫ nerveMap (preimageOpens p).monotone.functor.op ≫ F ∧
      IsColimitDiagram r ∧ colimitConeApex r = colimitConeApex q := by
  let v := nerveMap (preimageNeighborhoods p S).monotone.functor.op
  refine ⟨simplicialRightConeFunctor.map v ≫ q, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_preimageNeighborhoods hp S) q).1 hq, ?_⟩
  · rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, h]
    rfl
  · exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q)
      ((simplicialJoinInr_naturality v (𝟙 (Δ[0] : SSet.{u}))).trans (Category.id_comp _))))

end

end HigherToposTheory
