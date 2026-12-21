module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter5.FiniteSimplexSubsetContractibility
import all HigherToposTheory.Chapter4.PointedYonedaTransport
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Finite families of simplices in a right cone

[HTT Lemma 5.5.9.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=540).
A degreewise upper-closed family over a standard simplex is weakly contractible
when its original projection is surjective. Unions of the images of finite
families under the right-cone contraction give simplicial homotopies over
the base. This argument also works when the underlying simplicial set is infinite.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Classical CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.FiniteSimplexSubsets

noncomputable section

private def rightConeContraction (K : SSet.{u}) :
    simplicialRightCone K ⊗ Δ[1] ⟶ simplicialRightCone K :=
  appendPointPrism (simplicialRightCone K) ≫ foldPointJoin K

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeContraction_zero (K : SSet.{u}) :
    SSet.ι₀ ≫ rightConeContraction K = 𝟙 _ := by
  change SSet.ι₀ ≫ (appendPointPrism (simplicialJoin K (Δ[0] : SSet.{u})) ≫
    foldPointJoin K) = 𝟙 (simplicialJoin K (Δ[0] : SSet.{u}))
  rw [← Category.assoc, appendPointPrism_zero, foldPointJoin]
  erw [← Category.assoc, simplicialJoinInl_comp_associator K Δ[0] Δ[0], ← CategoryTheory.Functor.map_comp, prod_comp,
    Category.id_comp, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (simplicialJoinInl Δ[0] Δ[0] ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0])]
  exact CategoryTheory.Functor.map_id _ _

private theorem rightConeContraction_one (K : SSet.{u}) :
    SSet.ι₁ ≫ rightConeContraction K =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K := by
  change SSet.ι₁ ≫ (appendPointPrism (simplicialJoin K (Δ[0] : SSet.{u})) ≫
    foldPointJoin K) = SSet.stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInr K Δ[0]
  rw [← Category.assoc, appendPointPrism_one, Category.assoc, foldPointJoin_apex]

private def sweepFamily {W : SSet.{u}} (h : W ⊗ Δ[1] ⟶ W) {d : SimplexCategoryᵒᵖ}
    (s t : (finiteSimplexSubsets W).obj d) (i : (Δ[1] : SSet.{u}).obj d) :
    (finiteSimplexSubsets W).obj d :=
  ⟨s.val ∪ t.val.image (fun y ↦ h.app d (y, i)), s.property.mono Finset.subset_union_left⟩

private theorem sweepFamily_map {W : SSet.{u}} (h : W ⊗ Δ[1] ⟶ W)
    {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e)
    (s t : (finiteSimplexSubsets W).obj d) (i : (Δ[1] : SSet.{u}).obj d) :
    (finiteSimplexSubsets W).map a (sweepFamily h s t i) =
      sweepFamily h ((finiteSimplexSubsets W).map a s) ((finiteSimplexSubsets W).map a t)
        ((Δ[1] : SSet.{u}).map a i) := by
  apply Subtype.ext
  change (s.val ∪ t.val.image (fun y ↦ h.app d (y, i))).image (W.map a) =
    s.val.image (W.map a) ∪ (t.val.image (W.map a)).image
      (fun y ↦ h.app e (y, (Δ[1] : SSet.{u}).map a i))
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro x _
  exact (congrArg (fun g : (W ⊗ Δ[1]).obj d ⟶ W.obj e ↦ g (x, i)) (h.naturality a)).symm

private def sweep {W : SSet.{u}} {n : ℕ}
    {X : (finiteSimplexSubsets W ⊗ Δ[n]).Subcomplex} (hX : IsUpperClosed X)
    (h : W ⊗ Δ[1] ⟶ W) (f g : X.toSSet ⟶ X.toSSet) : X.toSSet ⊗ Δ[1] ⟶ X.toSSet where
  app d := ↾fun x ↦
    let s := (f.app d x.1).val
    let t := (g.app d x.1).val
    ⟨(sweepFamily h s.1 t.1 x.2, s.2),
      hX d _ _ _ Finset.subset_union_left (f.app d x.1).property⟩
  naturality {d e} a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, i⟩
    have hf := NatTrans.naturality_apply f a x
    have hg := NatTrans.naturality_apply g a x
    apply Subtype.ext
    apply Prod.ext
    · change sweepFamily h (f.app e (X.toSSet.map a x)).val.1
        (g.app e (X.toSSet.map a x)).val.1 ((Δ[1] : SSet.{u}).map a i) =
        (finiteSimplexSubsets W).map a (sweepFamily h (f.app d x).val.1 (g.app d x).val.1 i)
      rw [hf, hg]
      exact (sweepFamily_map h a _ _ i).symm
    · change (f.app e (X.toSSet.map a x)).val.2 = (Δ[n] : SSet.{u}).map a (f.app d x).val.2
      exact congrArg (fun z : X.toSSet.obj e ↦ z.val.2) hf

private theorem sweep_start {W : SSet.{u}} {n : ℕ}
    {X : (finiteSimplexSubsets W ⊗ Δ[n]).Subcomplex} (hX : IsUpperClosed X)
    {h : W ⊗ Δ[1] ⟶ W} (h₀ : ι₀ ≫ h = 𝟙 W)
    (f g : X.toSSet ⟶ X.toSSet) (d : SimplexCategoryᵒᵖ) (x : X.toSSet.obj d) :
    ((ι₀ ≫ sweep hX h f g).app d x).val.1.val =
      (f.app d x).val.1.val ∪ (g.app d x).val.1.val := by
  change (f.app d x).val.1.val ∪ (g.app d x).val.1.val.image
    (fun y ↦ h.app d (y, (ι₀.app d x).2)) = _
  have hy (y : W.obj d) : h.app d (y, (ι₀.app d x).2) = y := by
    change (ι₀ ≫ h).app d y = y
    rw [h₀]
    rfl
  simp only [hy, Finset.image_id']

private theorem sweep_start_self {W : SSet.{u}} {n : ℕ}
    {X : (finiteSimplexSubsets W ⊗ Δ[n]).Subcomplex} (hX : IsUpperClosed X)
    {h : W ⊗ Δ[1] ⟶ W} (h₀ : ι₀ ≫ h = 𝟙 W) (f : X.toSSet ⟶ X.toSSet) :
    ι₀ ≫ sweep hX h f f = f := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact Subtype.ext (Prod.ext (Subtype.ext ((sweep_start hX h₀ f f d x).trans
    (Finset.union_self _))) rfl)

private theorem sweep_start_swap {W : SSet.{u}} {n : ℕ}
    {X : (finiteSimplexSubsets W ⊗ Δ[n]).Subcomplex} (hX : IsUpperClosed X)
    {h : W ⊗ Δ[1] ⟶ W} (h₀ : ι₀ ≫ h = 𝟙 W) (f g : X.toSSet ⟶ X.toSSet)
    (he : f ≫ projection X = g ≫ projection X) :
    ι₀ ≫ sweep hX h f g = ι₀ ≫ sweep hX h g f := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rw [sweep_start hX h₀, sweep_start hX h₀, Finset.union_comm]
  · exact congrArg (fun k : X.toSSet ⟶ Δ[n] ↦ k.app d x) he

private theorem sweep_finish_const {W : SSet.{u}} {n : ℕ}
    {X : (finiteSimplexSubsets W ⊗ Δ[n]).Subcomplex} (hX : IsUpperClosed X)
    {h : W ⊗ Δ[1] ⟶ W} {c : (Δ[0] : SSet.{u}) ⟶ W}
    (h₁ : ι₁ ≫ h = SSet.stdSimplex.isTerminalObj₀.from W ≫ c)
    (f g g' : X.toSSet ⟶ X.toSSet) :
    ι₁ ≫ sweep hX h f g = ι₁ ≫ sweep hX h f g' := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (f.app d x).val.1.val ∪ (g.app d x).val.1.val.image
      (fun y ↦ h.app d (y, (ι₁.app d x).2)) =
      (f.app d x).val.1.val ∪ (g'.app d x).val.1.val.image
        (fun y ↦ h.app d (y, (ι₁.app d x).2))
    have hy (y : W.obj d) :
        h.app d (y, (ι₁.app d x).2) = c.app d (stdSimplex.const 0 0 d) := by
      change (ι₁ ≫ h).app d y = _
      rw [h₁]
      rfl
    simp only [hy, Finset.image_const (g.app d x).val.1.property,
      Finset.image_const (g'.app d x).val.1.property]
  · rfl

private theorem map_sweep_endpoints {A B : SSet.{u}} (h : A ⊗ Δ[1] ⟶ B) :
    toKanHomotopyCategory.map (ι₀ ≫ h) = toKanHomotopyCategory.map (ι₁ ≫ h) :=
  map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ ha ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions ha)
    (simplicialHomotopyOfCylinder h rfl rfl)

/-- The original surjective projection of an upper-closed finite simplex family over a
right cone is an equivalence in the Kan homotopy category. -/
theorem isIso_map_projection_rightCone {K : SSet.{u}} {n : ℕ}
    (X : (finiteSimplexSubsets (simplicialRightCone K) ⊗ Δ[n]).Subcomplex)
    (hX : IsUpperClosed X) (hp : ∀ d, Function.Surjective ((projection X).app d)) :
    IsIso (toKanHomotopyCategory.map (projection X)) := by
  let p := projection X
  obtain ⟨x, hx⟩ := hp (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  let s : (Δ[n] : SSet.{u}) ⟶ X.toSSet := SSet.yonedaEquiv.symm x
  have hs : s ≫ p = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change p.app _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) = _
    rw [Equiv.apply_symm_apply]
    exact hx
  let h := rightConeContraction K
  let f : X.toSSet ⟶ X.toSSet := 𝟙 _
  let g := p ≫ s
  let L := toKanHomotopyCategory
  have he : f ≫ p = g ≫ p := by
    change (𝟙 _) ≫ p = (p ≫ s) ≫ p
    rw [Category.id_comp, Category.assoc, hs, Category.comp_id]
  have hjoin (f g : X.toSSet ⟶ X.toSSet) :
      L.map f = L.map (ι₀ ≫ sweep hX h f g) := by
    calc
      L.map f = L.map (ι₀ ≫ sweep hX h f f) :=
        congrArg L.map (sweep_start_self hX (rightConeContraction_zero K) f).symm
      _ = L.map (ι₁ ≫ sweep hX h f f) := map_sweep_endpoints _
      _ = L.map (ι₁ ≫ sweep hX h f g) := by
        rw [sweep_finish_const hX (rightConeContraction_one K) f f g]
      _ = L.map (ι₀ ≫ sweep hX h f g) := (map_sweep_endpoints _).symm
  have hsplit : L.map f = L.map g := by
    rw [hjoin f g, hjoin g f, sweep_start_swap hX (rightConeContraction_zero K) f g he]
  refine ⟨⟨L.map s, ?_, ?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp]
    exact hsplit.symm.trans (CategoryTheory.Functor.map_id _ _)
  · rw [← CategoryTheory.Functor.map_comp, hs, CategoryTheory.Functor.map_id]

/-- HTT Lemma 5.5.9.12 for the supplied original finite simplex family over a right cone. -/
theorem isWeaklyContractible_rightCone {K : SSet.{u}} {n : ℕ}
    (X : (finiteSimplexSubsets (simplicialRightCone K) ⊗ Δ[n]).Subcomplex)
    (hX : IsUpperClosed X) (hp : ∀ d, Function.Surjective ((projection X).app d)) :
    IsWeaklyContractible X.toSSet :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (isIso_map_projection_rightCone X hX hp))).2 (isWeaklyContractible_stdSimplex _)

end

end HigherToposTheory.FiniteSimplexSubsets
