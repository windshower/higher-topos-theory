module

public import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-!
# Pullback-stable classes of arrows

[HTT Notation 6.1.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=564),
April 9, 2017, printed p. 546. Target evaluation on the full subcategory of
arrows in a pullback-stable class is Cartesian. Restricting its edges to
pullback squares gives a right fibration.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Vertices of the actual arrow simplicial set are arrows in the target. -/
def arrowVertexEquiv (X : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌ ≃ ((Δ[1] : SSet.{u}) ⟶ X) :=
  (SSet.unitHomEquiv _).symm.trans
    { toFun := uncurry'
      invFun := curry'
      left_inv := curry'_uncurry'
      right_inv := uncurry'_curry' }

/-- The class contains the source arrow of every pullback square whose target arrow it contains. -/
def IsPullbackStableArrowClass {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  ∀ F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
    IsLimitDiagram (arrowCoherentSquare F) →
    arrowVertexEquiv X (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) ∈ S →
    arrowVertexEquiv X (yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ∈ S

/-- The full subcategory of the arrow simplicial set spanned by the class. -/
def arrowClassFullSubcategory {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex :=
  fullSubcategory _ (fun x ↦ arrowVertexEquiv X (HomotopyCategory.objEquiv x) ∈ S)

/-- Evaluation at the target of an arrow in the class. -/
def arrowClassTarget {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    (arrowClassFullSubcategory S : SSet.{u}) ⟶ X :=
  (arrowClassFullSubcategory S).ι ≫ arrowEndpoint X 1

/-- The subcategory on the chosen arrows whose edges are pullback squares. -/
def arrowClassPullbackSubcategory {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    (arrowClassFullSubcategory S : SSet.{u}).Subcomplex :=
  cartesianEdgeSubcomplex (arrowClassTarget S)

/-- Evaluation at the target on the subcategory of pullback squares. -/
def arrowClassPullbackTarget {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    (arrowClassPullbackSubcategory S : SSet.{u}) ⟶ X :=
  (arrowClassPullbackSubcategory S).ι ≫ arrowClassTarget S

private theorem isCartesianEdge_fullSubcategory_ι {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (e : (Δ[1] : SSet.{u}) ⟶ fullSubcategory C P) :
    IsCartesianEdge (fullSubcategory C P).ι e := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq _
  let F := fullSubcategory C P
  have h : Subcomplex.range c ≤ F := by
    apply range_le_fullSubcategory_of_vertices P c
    intro v
    let v' : (horn (0 + n + 2) (Fin.last (0 + n + 2)) : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_zero]; trivial⟩
    apply (mem_fullSubcategory_obj_zero P _).1
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v'
    change (d.app (op ⦋0⦌) v').val = c.app (op ⦋0⦌) v at hv
    rw [← hv]
    exact (d.app (op ⦋0⦌) v').property
  let l := Subcomplex.lift c h
  have hl : l ≫ F.ι = c := Subcomplex.lift_ι c h
  exact CommSq.HasLift.mk' ⟨l, (cancel_mono F.ι).1 (by rw [Category.assoc, hl, ← sq.w]), hl⟩

private theorem isCartesianEdge_arrowClassTarget {X : SSet.{u}} [X.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X))
    (e : (Δ[1] : SSet.{u}) ⟶ arrowClassFullSubcategory S)
    (he : IsCartesianEdge (arrowEndpoint X 1) (e ≫ (arrowClassFullSubcategory S).ι)) :
    IsCartesianEdge (arrowClassTarget S) e :=
  isCartesianEdge_comp _ _ _ (isCartesianEdge_fullSubcategory_ι _ _) he

private theorem range_le_arrowClassFullSubcategory {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) (e : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X)
    (h : ∀ j : Fin 2, arrowVertexEquiv X (yonedaEquiv (stdSimplex.δ j ≫ e)) ∈ S) :
    Subcomplex.range e ≤ arrowClassFullSubcategory S := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  intro v
  have hv : v = SimplexCategory.δ (0 : Fin 2) ∨ v = SimplexCategory.δ (1 : Fin 2) := by
    by_cases h0 : v.toOrderHom 0 = 0
    · exact Or.inr (SimplexCategory.Hom.ext_zero_left _ _ h0)
    · exact Or.inl (SimplexCategory.Hom.ext_zero_left _ _ (Fin.eq_one_of_ne_zero _ h0))
  rcases hv with rfl | rfl
  · exact (congrArg (arrowVertexEquiv X) (stdSimplex.yonedaEquiv_δ_comp e 0)) ▸ h 0
  · exact (congrArg (arrowVertexEquiv X) (stdSimplex.yonedaEquiv_δ_comp e 1)) ▸ h 1

/-- Target evaluation on the full subcategory spanned by the class is an inner fibration. -/
theorem arrowClassTarget_innerFibration {X : SSet.{u}} [X.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : InnerFibration (arrowClassTarget S) :=
  (innerFibration_iff _).2 (SSet.innerFibrations.comp_mem _ _
    ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι _))
    ((innerFibration_iff _).1 arrowTarget_innerFibration))

private theorem exists_arrowClassCartesianLift {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (g : (Δ[1] : SSet.{u}) ⟶ X)
    (y : (Δ[0] : SSet.{u}) ⟶ arrowClassFullSubcategory S)
    (hy : y ≫ arrowClassTarget S = stdSimplex.δ 0 ≫ g) :
    ∃ c : (Δ[1] : SSet.{u}) ⟶ arrowClassFullSubcategory S,
      stdSimplex.δ 0 ≫ c = y ∧ c ≫ arrowClassTarget S = g ∧
        IsCartesianEdge (arrowEndpoint X 1) (c ≫ (arrowClassFullSubcategory S).ι) := by
  let F := arrowClassFullSubcategory S
  let p := arrowEndpoint X 1
  obtain ⟨e, heTarget, heBase, heCart⟩ := hp.2 g (y ≫ F.ι) (by
    rw [Category.assoc]
    exact hy)
  have ht : arrowVertexEquiv X (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) ∈ S := by
    rw [heTarget, yonedaEquiv_comp]
    exact (mem_fullSubcategory_obj_zero _ _).1 (yonedaEquiv y).2
  have hs := hS e ((isCartesianEdge_arrowTarget_iff_isLimitDiagram e).1 heCart) ht
  have hedges (j : Fin 2) : arrowVertexEquiv X (yonedaEquiv (stdSimplex.δ j ≫ e)) ∈ S := by
    fin_cases j
    · exact ht
    · exact hs
  let e' := Subcomplex.lift e (range_le_arrowClassFullSubcategory S e hedges)
  have he' : e' ≫ F.ι = e := Subcomplex.lift_ι _ _
  refine ⟨e', ?_, ?_, ?_⟩
  · apply (cancel_mono F.ι).1
    rwa [Category.assoc, he']
  · change e' ≫ F.ι ≫ p = g
    rwa [← Category.assoc, he']
  · rw [show (arrowClassFullSubcategory S).ι = F.ι from rfl, he']
    exact heCart

/-- The target projection on a pullback-stable class of arrows is a Cartesian fibration. -/
theorem isCartesianFibration_arrowClassTarget {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c) :
    IsCartesianFibration (arrowClassTarget S) := by
  refine ⟨arrowClassTarget_innerFibration S, fun g y hy ↦ ?_⟩
  obtain ⟨c, ht, hb, hc⟩ := exists_arrowClassCartesianLift hS
    (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hX) g y hy
  exact ⟨c, ht, hb, isCartesianEdge_arrowClassTarget S c hc⟩

/-- The Cartesian edges of the restricted projection are exactly the pullback squares. -/
theorem isCartesianEdge_arrowClassTarget_iff {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (e : (Δ[1] : SSet.{u}) ⟶ arrowClassFullSubcategory S) :
    IsCartesianEdge (arrowClassTarget S) e ↔
      IsLimitDiagram (arrowCoherentSquare (e ≫ (arrowClassFullSubcategory S).ι)) := by
  rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
  refine ⟨fun he ↦ ?_, isCartesianEdge_arrowClassTarget S e⟩
  let i := (arrowClassFullSubcategory S).ι
  let p := arrowEndpoint X 1
  let q := arrowClassTarget S
  let : InnerFibration q := arrowClassTarget_innerFibration S
  let : InnerFibration p := arrowTarget_innerFibration
  obtain ⟨c, hcTarget, hcBase, hc⟩ := exists_arrowClassCartesianLift hS
    (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hX) (e ≫ q) (stdSimplex.δ 0 ≫ e)
    (Category.assoc _ _ _)
  have hc' : IsCartesianEdge q c := isCartesianEdge_arrowClassTarget S c hc
  obtain ⟨t, ht₀, ht₁, htq⟩ := exists_triangle_of_isCartesianEdge q hc' hcTarget hcBase
  have htCart : IsCartesianEdge q (stdSimplex.δ 0 ≫ t) := by rwa [ht₀]
  have hFirst := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last q t htCart).2 (by rwa [ht₁])
  let f := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t))
  have hinv : Nonempty f.InvStruct := by
    refine LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map q f ?_ ?_
    · rw [← isCartesianEdge_iff_shared]
      simpa only [f, Edge.mk'_edge, Equiv.symm_apply_apply] using hFirst
    · refine ⟨(Edge.InvStruct.invStructId
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e ≫ q))).ofEq ?_⟩
      rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        htq, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), stdSimplex_δ_two_comp_σ_zero,
        Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
  obtain ⟨I⟩ := hinv
  have hFirst' : IsCartesianEdge p (stdSimplex.δ 2 ≫ (t ≫ i)) := by
    rw [isCartesianEdge_iff_shared]
    refine LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct p _ ⟨(I.map i).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
  have hLast' : IsCartesianEdge p (stdSimplex.δ 0 ≫ (t ≫ i)) := by
    rw [← Category.assoc, ht₀]
    exact hc
  simpa only [← Category.assoc, ht₁] using
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p (t ≫ i) hLast').1 hFirst'

/-- A simplex in the chosen arrow class belongs to the pullback subcategory exactly when each
of its squares is a pullback in the original quasicategory. -/
theorem mem_arrowClassPullbackSubcategory_iff {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    {n : ℕ} (s : (arrowClassFullSubcategory S : SSet.{u}) _⦋n⦌) :
    s ∈ (arrowClassPullbackSubcategory S).obj (op ⦋n⦌) ↔
      ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[n],
        IsLimitDiagram (arrowCoherentSquare (a ≫ yonedaEquiv.symm s ≫ (arrowClassFullSubcategory S).ι)) := by
  rw [arrowClassPullbackSubcategory, mem_cartesianEdgeSubcomplex_iff]
  exact forall_congr' fun a ↦ by
    rw [← Category.assoc]
    exact isCartesianEdge_arrowClassTarget_iff hS hX _

/-- Restricting the chosen arrow class to pullback squares gives a right fibration. -/
theorem isRightFibration_arrowClassPullbackTarget {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c) :
    IsRightFibration (arrowClassPullbackTarget S) :=
  (isCartesianFibration_arrowClassTarget hS hX).isRightFibration_cartesianEdgeSubcomplex

end HigherToposTheory
