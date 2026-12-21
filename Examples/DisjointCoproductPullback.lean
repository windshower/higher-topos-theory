module

import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import LeanFormalizations.Quasicategories.NerveJoin
import Mathlib.CategoryTheory.FintypeCat
import HigherToposTheory.Chapter5.FactorizationLocalization

/-!
The two injections of singletons into a two-element set have empty intersection.
The same injection paired with itself has a singleton intersection, and the two
projections of that intersection are identities.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial nerveJoinIso_inl nerveJoinIso_inr)
open scoped Simplicial CategoryTheory.Prod

namespace DisjointCoproductPullbackExamples

open HigherToposTheory.DisjointCoproductPullback

noncomputable section

private abbrev FiniteSet := FintypeCat.Skeleton.{0}
private abbrev setOfSize (n : Nat) : FiniteSet := FintypeCat.Skeleton.mk n

private def inclusion (i : Bool) : setOfSize 1 ⟶ setOfSize 2 := fun _ ↦
  match i with
  | .false => (⟨0⟩ : ULift (Fin 2))
  | .true => (⟨1⟩ : ULift (Fin 2))

private def family : Discrete Bool ⥤ FiniteSet := Discrete.functor fun _ ↦ setOfSize 1

private def twoPoints : Cocone family where
  pt := setOfSize 2
  ι := Discrete.natTrans (fun i ↦ inclusion i.as)

private def twoPoints_isColimit : IsColimit twoPoints where
  desc s := fun (x : ULift (Fin 2)) ↦ s.ι.app ⟨x.down = (1 : Fin 2)⟩ (⟨0⟩ : ULift (Fin 1))
  fac s j := by
    funext x
    change ULift (Fin 1) at x
    have hx : x = (⟨0⟩ : ULift (Fin 1)) := Subsingleton.elim _ _
    subst x
    cases j with
    | mk j => cases j <;> rfl
  uniq s m hm := by
    funext x
    obtain ⟨x⟩ := x
    fin_cases x
    · change m (⟨0⟩ : ULift (Fin 2)) = s.ι.app ⟨false⟩ (⟨0⟩ : ULift (Fin 1))
      exact congrFun (hm ⟨false⟩) (⟨0⟩ : ULift (Fin 1))
    · change m (⟨1⟩ : ULift (Fin 2)) = s.ι.app ⟨true⟩ (⟨0⟩ : ULift (Fin 1))
      exact congrFun (hm ⟨true⟩) (⟨0⟩ : ULift (Fin 1))

private def twoPointDiagram := nerveCoconeDiagram twoPoints

private theorem twoPointDiagram_colimit : IsColimitDiagram twoPointDiagram :=
  (isColimitDiagram_nerveCoconeDiagram_iff twoPoints).2 ⟨twoPoints_isColimit⟩

private abbrev edge {a b : FiniteSet} (f : a ⟶ b) : (Δ[1] : SSet.{0}) ⟶ nerve FiniteSet :=
  SSet.yonedaEquiv.symm (nerve.edgeMk f).edge

private theorem twoPointDiagram_leg (i : Bool) :
    ordinaryNerveCoconeLeg (⟨i⟩ : Discrete Bool) ≫ twoPointDiagram = edge (inclusion i) := by
  exact SSet.yonedaEquiv.eq_symm_apply.mpr ((nerveCoconeDiagram_leg twoPoints ⟨i⟩).trans
    (nerve.edgeMk_edge (inclusion i)).symm)


private abbrev Point := ULift.{0} (Fin 1)
private abbrev Indices := Discrete Bool

private def chart : simplicialJoin (nerve Indices) (Δ[0] : SSet.{0}) ≅ nerve (Join Indices Point) :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (nerve Indices)).prod (SSet.stdSimplex.isoNerve 0)) ≪≫
    (nerveJoinIso Indices Point).symm

private theorem chart_left :
    simplicialJoinInl (nerve Indices) (Δ[0] : SSet.{0}) ≫ chart.hom =
      nerveMap (Join.inclLeft Indices Point) := by
  change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map
    (𝟙 (nerve Indices) ×ₘ (SSet.stdSimplex.isoNerve 0).hom) ≫ (nerveJoinIso Indices Point).inv = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  exact nerveJoinIso_inl Indices Point

private theorem chart_right :
    simplicialJoinInr (nerve Indices) (Δ[0] : SSet.{0}) ≫ chart.hom =
      (SSet.stdSimplex.isoNerve 0).hom ≫ nerveMap (Join.inclRight Indices Point) := by
  change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map
    (𝟙 (nerve Indices) ×ₘ (SSet.stdSimplex.isoNerve 0).hom) ≫ (nerveJoinIso Indices Point).inv = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  exact congrArg ((SSet.stdSimplex.isoNerve 0).hom ≫ ·) (nerveJoinIso_inr Indices Point)

set_option backward.isDefEq.respectTransparency false in
private theorem actual_leg_is_ordinary (i : Bool) :
    summand (𝟙 (simplicialJoin (nerve Indices) (Δ[0] : SSet.{0}))) i =
      ordinaryNerveCoconeLeg (⟨i⟩ : Indices) := by
  let e := summand (𝟙 (simplicialJoin (nerve Indices) (Δ[0] : SSet.{0}))) i
  let u : Point := ULift.up 0
  let f := Join.edge (⟨i⟩ : Indices) u
  have hOrd : ordinaryNerveCoconeLeg (⟨i⟩ : Indices) ≫ chart.hom =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) := by
    have hInv : chart.inv = (nerveJoinIso Indices Point).hom ≫ simplicialJoinBifunctor.map
        (𝟙 (nerve Indices) ×ₘ (SSet.stdSimplex.isoNerve 0).inv) := rfl
    rw [ordinaryNerveCoconeLeg, ← hInv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono chart.hom).1
  rw [hOrd]
  change e ≫ chart.hom = _
  apply SSet.yonedaEquiv.injective
  let s := SSet.yonedaEquiv (e ≫ chart.hom)
  have h₀ : s.left = Join.left (⟨i⟩ : Indices) := by
    have h : stdSimplex.δ (1 : Fin 2) ≫ e ≫ chart.hom =
        discreteNerveVertex Bool i ≫ nerveMap (Join.inclLeft Indices Point) := by
      rw [← Category.assoc, summand_source]
      simp only [Category.assoc, Category.id_comp, chart_left]
    have hn := congrArg SSet.yonedaEquiv h
    have hv : SSet.yonedaEquiv (discreteNerveVertex Bool i) =
        (ComposableArrows.mk₀ ⟨i⟩ : nerve Indices _⦋0⦌) :=
      (SSet.yonedaEquiv.apply_symm_apply _).trans (ComposableArrows.ext₀ rfl)
    rw [stdSimplex.yonedaEquiv_δ_comp] at hn
    have hm : SSet.yonedaEquiv (discreteNerveVertex Bool i ≫ nerveMap (Join.inclLeft Indices Point)) =
        (ComposableArrows.mk₀ (Join.left ⟨i⟩) : nerve (Join Indices Point) _⦋0⦌) :=
      (SSet.yonedaEquiv_comp _ _).trans
        ((congrArg (fun x ↦ (nerveMap (Join.inclLeft Indices Point)).app (op ⦋0⦌) x) hv).trans
          (nerveMap_app_mk₀ _ _))
    exact congrArg nerveEquiv (hn.trans hm)
  have h₁ : s.right = Join.right u := by
    have h : stdSimplex.δ (0 : Fin 2) ≫ e ≫ chart.hom =
        (SSet.stdSimplex.isoNerve 0).hom ≫ nerveMap (Join.inclRight Indices Point) := by
      rw [← Category.assoc, summand_target, Category.assoc, Category.id_comp, chart_right]
    have hn := congrArg SSet.yonedaEquiv h
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at hn
    exact congrArg nerveEquiv hn
  change s = SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ h₀ h₁ ?_
  have hSub : Subsingleton (s.left ⟶ s.right) := by
    rw [h₀, h₁]
    change Subsingleton PUnit
    infer_instance
  exact hSub.elim _ _

private theorem actual_summand (i : Bool) :
    summand twoPointDiagram i = edge (inclusion i) := by
  have h : summand twoPointDiagram i =
      summand (𝟙 (simplicialJoin (nerve Indices) (Δ[0] : SSet.{0}))) i ≫ twoPointDiagram := by
    simp only [summand, Category.comp_id, Category.assoc]
  rw [h, actual_leg_is_ordinary]
  exact twoPointDiagram_leg i

private def fromEmpty : setOfSize 0 ⟶ setOfSize 1 := fun x ↦ x.down.elim0

private theorem inclusion_distinct : inclusion false ≠ inclusion true := by
  intro h
  have hm := congrArg (fun f : setOfSize 1 ⟶ setOfSize 2 ↦ (f (⟨0⟩ : ULift (Fin 1))).down) h
  exact (by decide : (0 : Fin 2) ≠ 1) hm

private def distinctPullbackCone : PullbackCone (inclusion false) (inclusion true) :=
  PullbackCone.mk fromEmpty fromEmpty (by funext x; exact x.down.elim0)

private def distinctPullbackCone_isLimit : IsLimit distinctPullbackCone :=
  PullbackCone.IsLimit.mk _ (fun s x ↦ by
    have h := congrArg (fun f : s.pt ⟶ setOfSize 2 ↦ (f x).down) s.condition
    change (inclusion false (s.fst x)).down = (inclusion true (s.snd x)).down at h
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h))
    (fun _ ↦ by
      funext x
      exact @Subsingleton.elim (ULift (Fin 1)) inferInstance _ _)
    (fun _ ↦ by
      funext x
      exact @Subsingleton.elim (ULift (Fin 1)) inferInstance _ _)
    (fun s m _ _ ↦ by funext x; exact (m x).down.elim0)

private def diagonalPullbackCone : PullbackCone (inclusion false) (inclusion false) :=
  PullbackCone.mk (𝟙 _) (𝟙 _) rfl

private def diagonalPullbackCone_isLimit : IsLimit diagonalPullbackCone :=
  PullbackCone.IsLimit.mk _ (fun s ↦ s.fst)
    (fun _ ↦ Category.comp_id _)
    (fun _ ↦ by
      funext x
      exact @Subsingleton.elim (ULift (Fin 1)) inferInstance _ _)
    (fun _ _ h _ ↦ (Category.comp_id _).symm.trans h)


open SSet.HomotopyCategory (homMk) in
private theorem nerve_composition {a b c : FiniteSet} (f : a ⟶ b) (g : b ⟶ c) :
    homMk (nerve.edgeMk f) ≫ homMk (nerve.edgeMk g) = homMk (nerve.edgeMk (f ≫ g)) := by
  apply SSet.HomotopyCategory.homMk_comp_homMk
  exact SSet.Edge.CompStruct.mk (ComposableArrows.mk₂ f g)
    (nerve.δ₂_two _) (nerve.δ₂_zero _) (nerve.δ₁_mk₂_eq f g)

open SSet.HomotopyCategory (homMk) in
private theorem square_of_finite_pullback {i j : Bool}
    (c : PullbackCone (inclusion i) (inclusion j)) :
    ∃ σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve FiniteSet,
      upperSide ≫ σ = edge c.fst ∧ leftSide ≫ σ = edge c.snd ∧
        rightSide ≫ σ = summand twoPointDiagram i ∧ bottomSide ≫ σ = summand twoPointDiagram j := by
  have h : homMk (nerve.edgeMk c.fst) ≫ homMk (nerve.edgeMk (inclusion i)) =
      homMk (nerve.edgeMk c.snd) ≫ homMk (nerve.edgeMk (inclusion j)) := by
    rw [nerve_composition, nerve_composition, c.condition]
  simpa only [actual_summand] using
    (exists_square_of_commuting_edges (nerve.edgeMk c.fst) (nerve.edgeMk c.snd)
      (nerve.edgeMk (inclusion i)) (nerve.edgeMk (inclusion j)) h)

private theorem empty_initial :
    IsInitial (nerve FiniteSet) (nerveEquiv.symm (setOfSize 0)) := by
  rw [isInitial_nerve_iff_nonempty_isInitial]
  exact ⟨Limits.IsInitial.ofUniqueHom (fun _ x ↦ x.down.elim0)
    (fun _ _ ↦ by funext x; exact x.down.elim0)⟩

private theorem edge_source {a b : FiniteSet} (f : a ⟶ b) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ edge f) = nerveEquiv.symm a := by
  exact (congrArg SSet.yonedaEquiv (SSet.Edge.δ_one_yonedaEquiv_symm (nerve.edgeMk f))).trans
    (SSet.yonedaEquiv.apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
private theorem edge_identity (a : FiniteSet) : IsEquivalenceEdge (edge (𝟙 a)) := by
  have h : edge (𝟙 a) = SSet.const (nerveEquiv.symm a) := by
    change SSet.yonedaEquiv.symm (nerve.edgeMk (𝟙 a)).edge = _
    rw [nerve.edgeMk_id]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl
  rw [h]
  exact isEquivalenceEdge_const _

/-- A square on the two distinct inclusions has the empty original corner. -/
example :
    ∃ σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve FiniteSet,
      rightSide ≫ σ = summand twoPointDiagram false ∧
      bottomSide ≫ σ = summand twoPointDiagram true ∧
      IsInitial (nerve FiniteSet) (upperLeftCorner σ) ∧ Nonempty (IsLimit distinctPullbackCone) := by
  obtain ⟨σ, hTop, _, hRight, hBottom⟩ := square_of_finite_pullback distinctPullbackCone
  refine ⟨σ, hRight, hBottom, ?_, ⟨distinctPullbackCone_isLimit⟩⟩
  change IsInitial (nerve FiniteSet) (SSet.yonedaEquiv (cornerPoint ≫ σ))
  rw [← upperSide_source, Category.assoc, hTop, edge_source]
  exact empty_initial

/-- A square on the repeated inclusion has the identity as its actual upper edge. -/
example :
    ∃ σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve FiniteSet,
      rightSide ≫ σ = summand twoPointDiagram false ∧
      bottomSide ≫ σ = summand twoPointDiagram false ∧
      IsEquivalenceEdge (upperSide ≫ σ) ∧ Nonempty (IsLimit diagonalPullbackCone) := by
  obtain ⟨σ, hTop, _, hRight, hBottom⟩ := square_of_finite_pullback diagonalPullbackCone
  refine ⟨σ, hRight, hBottom, ?_, ⟨diagonalPullbackCone_isLimit⟩⟩
  rw [hTop]
  exact edge_identity (setOfSize 1)

example :
    IsColimitDiagram twoPointDiagram ∧
      summand twoPointDiagram false ≠ summand twoPointDiagram true := by
  refine ⟨twoPointDiagram_colimit, ?_⟩
  rw [actual_summand, actual_summand]
  intro h
  have he := SSet.yonedaEquiv.symm.injective h
  have h' : inclusion false = inclusion true := by
    rw [← Arrow.mk_inj]
    exact congrArg ComposableArrows.arrowEquiv he
  exact inclusion_distinct h'

end

end DisjointCoproductPullbackExamples
