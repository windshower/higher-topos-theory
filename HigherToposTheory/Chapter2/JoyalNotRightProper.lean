module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# The Joyal model structure is not right proper

[HTT Remark 2.2.5.3, printed p. 92](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=110)
(April 2017). The chosen Joyal model structure `joyalModelCategory` (HTT Theorem 2.2.5.1) has
the categorical equivalences as weak equivalences and the categorical fibrations as fibrations
(`joyalModelCategory_classes`). Right properness fails for the following square.

* The inner horn inclusion `Λ[2, 1] ⟶ Δ[2]` is a weak equivalence: it is inner anodyne
  (`SimplicialMap.isCategoricalEquivalence_horn_two_one`).
* The edge `{0, 2}`, that is `stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]`, is a fibration. More generally
  every map from a quasicategory to a standard simplex is a categorical fibration
  (`categoricalFibrations_stdSimplex_of_quasicategory`). Such a map is an inner fibration
  because the target is the nerve of a category. An edge of `Δ[n]` with an inverse is
  degenerate, since arrows of the homotopy category of `Δ[n]` go up in the vertex order, so it
  lifts to the degenerate edge at any prescribed source vertex.
* The pullback of `Λ[2, 1]` along this edge is `∂Δ[1]` (`preimage_horn_two_one`,
  `isPullback_boundary_one_horn_two_one`), and `∂Δ[1] ⟶ Δ[1]` is not a categorical
  equivalence (`SimplicialMap.not_isCategoricalEquivalence_boundary_one`). Arrows of the
  homotopy category of `∂Δ[1]` do not change the vertex, while `Δ[1]` has an arrow from `0`
  to `1`, so the induced functor is not full.

`joyalModelCategory_rightProperness_counterexample` records the square in model-category
terms, and `joyalModelCategory_not_isRightProper` concludes. The conclusion does not depend on
the choice made in `joyalModelCategory`: by
`not_isRightProper_of_weakEquivalences_eq_of_fibrations_eq`, every model structure on
simplicial sets with the categorical equivalences as weak equivalences and the categorical
fibrations as fibrations fails to be right proper.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### The edge `{0, 2}` is a categorical fibration -/

/-- An edge of a standard simplex with an inverse structure factors through its source
vertex. Its endpoints `a ≤ b` also satisfy `b ≤ a` by `le_of_hom_homotopyCategory_stdSimplex`
applied to the inverse edge. -/
private theorem const_of_invStruct {n : ℕ} (e : (Δ[1] : SSet.{u}) ⟶ Δ[n])
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) ≫ e = e := by
  obtain ⟨I⟩ := he
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [Equiv.apply_symm_apply] at I
  have h₁ : s 1 ≤ s 0 := le_of_hom_homotopyCategory_stdSimplex (HomotopyCategory.homMk I.inv)
  have h₀ : s 0 ≤ s 1 := stdSimplex.monotone_apply s (Fin.zero_le 1)
  have hs : Δ[n].σ 0 (Δ[n].δ 1 s) = s := by
    ext j
    fin_cases j
    · rfl
    · exact congrArg Fin.val (le_antisymm h₀ h₁)
  rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  conv_rhs => rw [← hs]
  refine Eq.trans ?_ (yonedaEquiv_symm_naturality_left (SimplexCategory.σ (0 : Fin 1)) _)
  congr 1
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Every map from a quasicategory to a standard simplex is a categorical fibration, the
fibration class of the Joyal model structure. Over the nerve `Δ[n]` inner fibrancy amounts to
the source being a quasicategory, and every edge of `Δ[n]` with an inverse is degenerate, so it
lifts to the degenerate edge at any prescribed source vertex. -/
theorem categoricalFibrations_stdSimplex_of_quasicategory {X : SSet.{u}} [X.Quasicategory]
    {n : ℕ} (p : X ⟶ Δ[n]) : categoricalFibrations p := by
  rw [categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  refine ⟨(innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u} n) p).2
    inferInstance, ?_⟩
  intro a e ha he
  have hσ : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ a, ?_, ?_, ?_⟩
  · rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ _) (𝟙 _),
      Category.id_comp]
  · rw [Category.assoc, ha, const_of_invStruct e he]
  · refine ⟨(Edge.InvStruct.invStructId (SSet.yonedaEquiv a)).ofEq ?_⟩
    rw [Edge.mk'_edge, hσ, ← yonedaEquiv_naturality]
    rfl

/-- The edge `{0, 2}` of `Δ[2]`, the face omitting the vertex `1`, is a categorical fibration. -/
theorem categoricalFibrations_stdSimplex_δ_one :
    categoricalFibrations (stdSimplex.{u}.δ (1 : Fin 3)) :=
  categoricalFibrations_stdSimplex_of_quasicategory _

/-! ### The pullback square -/

/-- The preimage of the inner horn `Λ[2, 1]` along the edge `{0, 2}` of `Δ[2]` is `∂Δ[1]`. -/
theorem preimage_horn_two_one :
    (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).preimage (stdSimplex.δ 1) = ∂Δ[1] := by
  ext ⟨m⟩ s
  induction m using SimplexCategory.rec with
  | _ d =>
  simp only [Subcomplex.preimage_obj, Set.mem_preimage]
  rw [mem_horn_iff_notMem_range, mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨k, hk, hr⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    exact ⟨j, fun ⟨i, hi⟩ ↦ hr ⟨i, by rw [← hi]; rfl⟩⟩
  · rintro ⟨j, hr⟩
    refine ⟨(1 : Fin 3).succAbove j, Fin.succAbove_ne _ _, fun ⟨i, hi⟩ ↦ hr ⟨i, ?_⟩⟩
    exact (Fin.succAbove_right_injective (p := (1 : Fin 3))) hi

/-- A subcomplex equal to the preimage of a subcomplex is a pullback of it. -/
private theorem isPullback_homOfLE_fromPreimage {G S : SSet.{u}} (A : S.Subcomplex) (p : G ⟶ S)
    {B : G.Subcomplex} (h : A.preimage p = B) :
    IsPullback (Subcomplex.homOfLE h.ge ≫ A.fromPreimage p) B.ι A.ι p := by
  subst h
  rw [Subcomplex.homOfLE_refl, Category.id_comp]
  exact Subcomplex.isPullback_fromPreimage A p

/-- The pullback of `Λ[2, 1] ⊆ Δ[2]` along the edge `{0, 2}` is `∂Δ[1] ⊆ Δ[1]`. The top
map sends `∂Δ[1]` into the horn through the preimage of the horn. -/
theorem isPullback_boundary_one_horn_two_one :
    IsPullback
      (Subcomplex.homOfLE preimage_horn_two_one.{u}.ge ≫
        (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).fromPreimage (stdSimplex.δ 1))
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
      (stdSimplex.δ 1) :=
  isPullback_homOfLE_fromPreimage _ _ preimage_horn_two_one

/-! ### `∂Δ[1] ⟶ Δ[1]` is not a categorical equivalence -/

/-- Every arrow of the homotopy category of `∂Δ[1]` joins a vertex to itself. -/
theorem eq_of_hom_homotopyCategory_boundary_one {a b : (∂Δ[1] : SSet.{u}).HomotopyCategory}
    (φ : a ⟶ b) :
    (HomotopyCategory.objEquiv a).1 0 = (HomotopyCategory.objEquiv b).1 0 := by
  induction φ using HomotopyCategory.hom_rec with
  | @homMk x y e =>
    have h₀ : ((∂Δ[1] : SSet.{u}).δ 1 e.edge).1 0 = e.edge.1 0 := rfl
    have h₁ : ((∂Δ[1] : SSet.{u}).δ 0 e.edge).1 0 = e.edge.1 1 := rfl
    rw [e.src_eq] at h₀
    rw [e.tgt_eq] at h₁
    change x.1 0 = y.1 0
    rw [h₀, h₁]
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range e.edge.1).1 e.edge.2
    have hle : e.edge.1 0 ≤ e.edge.1 1 := stdSimplex.monotone_apply e.edge.1 (Fin.zero_le 1)
    by_contra hne
    have h₂ := Fin.lt_def.1 (lt_of_le_of_ne hle hne)
    have h₃ := (e.edge.1 1).isLt
    apply hj
    fin_cases j
    · exact ⟨0, Fin.ext (by simp; omega)⟩
    · exact ⟨1, Fin.ext (by simp; omega)⟩
  | comp _ _ hf hg => exact hf.trans hg

/-- The vertex `i` of `∂Δ[1]`. -/
private abbrev boundaryOneVertex (i : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by simp [boundary_obj_eq_univ]⟩

namespace SimplicialMap

/-- The inclusion `∂Δ[1] ⟶ Δ[1]` is not a categorical equivalence in the sense of HTT
Definition 1.1.5.14. The induced functor of homotopy categories is not full: the edge of `Δ[1]`
from `0` to `1` is not the image of an arrow of the homotopy category of `∂Δ[1]`
(`eq_of_hom_homotopyCategory_boundary_one`). -/
theorem not_isCategoricalEquivalence_boundary_one :
    ¬ IsCategoricalEquivalence (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := by
  intro h
  have := h.isEquivalence_mapHomotopyCategory
  let e : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) :=
    .mk (stdSimplex.edge 1 0 1 (by decide)) (by decide) (by decide)
  obtain ⟨φ, -⟩ :=
    (mapHomotopyCategory (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).map_surjective
      (X := HomotopyCategory.mk (boundaryOneVertex 0))
      (Y := HomotopyCategory.mk (boundaryOneVertex 1)) (HomotopyCategory.homMk e)
  exact absurd (eq_of_hom_homotopyCategory_boundary_one φ) (by decide)

end SimplicialMap

/-! ### Remark 2.2.5.3 -/

/-- **The example of HTT Remark 2.2.5.3.** In the Joyal model structure, the pullback square of
`isPullback_boundary_one_horn_two_one` has a fibration as its bottom map, the edge `{0, 2}` of
`Δ[2]`, and a weak equivalence as its right map, the inner horn inclusion `Λ[2, 1] ⟶ Δ[2]`. Its
left map `∂Δ[1] ⟶ Δ[1]` is not a weak equivalence. -/
theorem joyalModelCategory_rightProperness_counterexample : letI := joyalModelCategory.{u}
    IsPullback
      (Subcomplex.homOfLE preimage_horn_two_one.{u}.ge ≫
        (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).fromPreimage (stdSimplex.δ 1))
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
      (stdSimplex.δ 1) ∧
    Fibration (stdSimplex.{u}.δ (1 : Fin 3)) ∧
    WeakEquivalence (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ∧
    ¬ WeakEquivalence (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := by
  let := joyalModelCategory.{u}
  refine ⟨isPullback_boundary_one_horn_two_one, ?_, ?_, ?_⟩
  · rw [fibration_iff, joyalModelCategory_classes.{u}.2.2]
    exact categoricalFibrations_stdSimplex_δ_one
  · rw [weakEquivalence_iff, joyalModelCategory_weakEquivalences_iff]
    exact SimplicialMap.isCategoricalEquivalence_horn_two_one
  · rw [weakEquivalence_iff, joyalModelCategory_weakEquivalences_iff]
    exact SimplicialMap.not_isCategoricalEquivalence_boundary_one

/-- A model structure on simplicial sets whose weak equivalences are the categorical
equivalences and whose fibrations are the categorical fibrations is not right proper. The square
of `isPullback_boundary_one_horn_two_one` only uses these two classes. -/
theorem not_isRightProper_of_weakEquivalences_eq_of_fibrations_eq [ModelCategory SSet.{u}]
    (hW : weakEquivalences SSet.{u} = categoricalEquivalences.{u})
    (hF : fibrations SSet.{u} = categoricalFibrations.{u}) :
    ¬ IsRightProper SSet.{u} := by
  intro h
  have hp : Fibration (stdSimplex.{u}.δ (1 : Fin 3)) := by
    rw [fibration_iff, hF]
    exact categoricalFibrations_stdSimplex_δ_one
  have hq : WeakEquivalence (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι := by
    rw [weakEquivalence_iff, hW]
    exact SimplicialMap.isCategoricalEquivalence_horn_two_one.categoricalEquivalences
  have hq' := (isRightProper_iff _).1 h isPullback_boundary_one_horn_two_one hp hq
  rw [weakEquivalence_iff, hW] at hq'
  exact SimplicialMap.not_isCategoricalEquivalence_boundary_one
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hq')

/-- **HTT Remark 2.2.5.3.** The Joyal model structure on simplicial sets is not right proper:
weak equivalences are not stable under base change along fibrations
(`joyalModelCategory_rightProperness_counterexample`). -/
theorem joyalModelCategory_not_isRightProper : letI := joyalModelCategory.{u}
    ¬ IsRightProper SSet.{u} :=
  let := joyalModelCategory.{u}
  not_isRightProper_of_weakEquivalences_eq_of_fibrations_eq
    joyalModelCategory_classes.{u}.2.1 joyalModelCategory_classes.{u}.2.2

end HigherToposTheory
