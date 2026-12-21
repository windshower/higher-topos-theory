import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import HigherToposTheory.Chapter2.BergnerEquivalenceLifting
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

open CategoryTheory EnrichedCategory MonoidalCategory SSet Simplicial HigherToposTheory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped SSet.modelCategoryQuillen

namespace SimplicialOrdinaryActionTests
noncomputable section

-- Each hom is the walking arrow. Composition takes the maximum and
-- a round trip through the other object always has value one.
private abbrev I : SSet.{0} := Δ[1]
private def v (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private def turn (x y z : Bool) : Fin 2 := if x ≠ y ∧ y ≠ z then 1 else 0

private def mul (x y z : Bool) : I ⊗ I ⟶ I where
  app _ := ↾fun p ↦ stdSimplex.objMk
    (((stdSimplex.objEquiv p.1).toOrderHom ⊔ (stdSimplex.objEquiv p.2).toOrderHom) ⊔
      OrderHom.const _ (turn x y z))
  naturality _ _ _ := rfl

private theorem mul_left : ∀ x y (a : Fin 2), (0 ⊔ a) ⊔ turn x x y = a := by decide
private theorem mul_right : ∀ x y (a : Fin 2), (a ⊔ 0) ⊔ turn x y y = a := by decide
private theorem mul_assoc : ∀ x y z w (a b c : Fin 2),
    (a ⊔ ((b ⊔ c) ⊔ turn y z w)) ⊔ turn x y w =
    (((a ⊔ b) ⊔ turn x y z) ⊔ c) ⊔ turn x z w := by decide

local instance : EnrichedCategory SSet.{0} Bool where
  Hom _ _ := I
  id _ := SSet.const (v 0)
  comp := mul
  id_comp x y := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact mul_left x y ((stdSimplex.objEquiv a).toOrderHom i)
  comp_id x y := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact mul_right x y ((stdSimplex.objEquiv a).toOrderHom i)
  assoc x y z w := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i : 3
    symm
    exact mul_assoc x y z w ((stdSimplex.objEquiv a.1).toOrderHom i)
      ((stdSimplex.objEquiv a.2.1).toOrderHom i) ((stdSimplex.objEquiv a.2.2).toOrderHom i)

private def F : EnrichedFunctor SSet.{0} Bool Bool where
  obj _ := false
  map _ _ := SSet.const (v 0)
  map_id _ := rfl
  map_comp _ _ _ := rfl

private def standardEdge : I.Edge (v 0) (v 1) :=
  Edge.mk (stdSimplex.edge 1 0 1 (by decide))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)

private theorem segment : Joined (realizedVertex (v 1)) (realizedVertex (v 0)) := by
  have h := congrArg (realizationComponentEquiv I) (π₀.sound standardEdge).symm
  rw [realizationComponentEquiv_mk, realizationComponentEquiv_mk] at h
  exact Quotient.exact h

private theorem reach : SimplicialFunctor.IsEssentiallySurjective F := by
  apply (SimplicialFunctor.isEssentiallySurjective_iff F).2
  rintro (_ | _)
  · exact ⟨false, v 0, v 0, Joined.refl _, Joined.refl _⟩
  · exact ⟨false, v 0, v 0, segment, segment⟩

-- Between different objects there are no strict inverse vertices.
example (f : (false ⟶[SSet.{0}] true) _⦋0⦌) (g : (true ⟶[SSet.{0}] false) _⦋0⦌) :
    (eComp SSet.{0} false true false).app _ (f, g) ≠ (eId SSet.{0} false).app _ PUnit.unit := by
  intro h
  have z : ((stdSimplex.obj₀Equiv f ⊔ stdSimplex.obj₀Equiv g) ⊔ 1 : Fin 2) = 0 :=
    congrArg stdSimplex.obj₀Equiv h
  exact (by decide : ∀ a b : Fin 2, (a ⊔ b) ⊔ 1 ≠ 0) _ _ z

private theorem collapse_fullyFaithful : SimplicialFunctor.IsFullyFaithful F := by
  intro x y
  exact Localization.inverts _ simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_stdSimplex (m := ⦋1⦌) (n := ⦋1⦌) (F.map x y))

-- The collapse is a geometric equivalence on homs and misses the other object.
example : (componentFunctor F).IsEquivalence ∧ ¬ Function.Surjective F.obj := by
  refine ⟨(collapse_fullyFaithful.isEquivalence_iff F).2 reach, fun hs ↦ ?_⟩
  obtain ⟨x, hx⟩ := hs true
  exact Bool.false_ne_true hx

-- A map into the walking arrow which misses its final object has no such inverse pair.
private def point := SimplicialThickening.functor (OrderHom.const (Fin 1) (0 : Fin 2))

example : ¬ SimplicialFunctor.IsEssentiallySurjective point := by
  intro h
  obtain ⟨x, _, g, _, _⟩ := (SimplicialFunctor.isEssentiallySurjective_iff point).1 h ⟨1⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    (SimplicialThickening.Path.le (show SimplicialThickening.Path (1 : Fin 2) 0 from g.obj 0))

open SimplicialFunctor

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "B" => simplicialGeometricHomotopyEnrichment Bool

private abbrev forward : of.{0} false ⟶ of.{0} true := homMk (v 1)
private abbrev backward : of.{0} true ⟶ of.{0} false := homMk (v 0)

example : geometricHomEquiv true true (𝟙 (of true)) = eId H (show B from true) :=
  geometricHomEquiv_id true

example : geometricHomEquiv false false (forward ≫ backward) = (λ_ (𝟙_ H)).inv ≫
    (geometricHomEquiv false true forward ⊗ₘ geometricHomEquiv true false backward) ≫
    eComp H (show B from false) true false :=
  geometricHomEquiv_comp forward backward

example : (geometricComponentComparison Bool).map ((componentFunctor F).map forward) =
    (simplicialGeometricHomotopyFunctor F).forget.map ((geometricComponentComparison Bool).map forward) :=
  geometricComponentComparison_map F forward

private theorem collapse_geometricEquivalence :
    EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor F) :=
  (SimplicialFunctor.isGeometricEquivalence_iff F).2 ⟨collapse_fullyFaithful, reach⟩

example (G : EnrichedFunctor SSet.{0} Bool Bool) :
    ((IsFullyFaithful (F.comp SSet.{0} G) ↔ IsFullyFaithful G) ∧
      (IsEssentiallySurjective (F.comp SSet.{0} G) ↔ IsEssentiallySurjective G)) ∧
    ((IsFullyFaithful (G.comp SSet.{0} F) ↔ IsFullyFaithful G) ∧
      (IsEssentiallySurjective (G.comp SSet.{0} F) ↔ IsEssentiallySurjective G)) :=
  ⟨precomp_geometricEquivalence_iff F G collapse_geometricEquivalence,
    postcomp_geometricEquivalence_iff G F collapse_geometricEquivalence⟩

-- Both endpoint horns are needed to move a chosen vertex in its component.
example :
    (∃ a : I _⦋0⦌, (𝟙 I : I ⟶ I).app _ a = v 1 ∧ π₀.mk a = π₀.mk (v 0)) ∧
    (∃ a : I _⦋0⦌, (𝟙 I : I ⟶ I).app _ a = v 0 ∧ π₀.mk a = π₀.mk (v 1)) := by
  constructor
  · obtain ⟨a, ha, hc⟩ := liftEndpointInComponent (𝟙 I) standardEdge.edge 1 0 (v 0)
      standardEdge.src_eq.symm
    exact ⟨a, ha.trans standardEdge.tgt_eq, hc⟩
  · obtain ⟨a, ha, hc⟩ := liftEndpointInComponent (𝟙 I) standardEdge.edge 0 1 (v 1)
      standardEdge.tgt_eq.symm
    exact ⟨a, ha.trans standardEdge.src_eq, hc⟩

private theorem vertexComponent (a : I _⦋0⦌) : π₀.mk a = π₀.mk (v 0) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  fin_cases i
  · rfl
  · exact (π₀.sound standardEdge).symm

private instance : Subsingleton (π₀ I) where
  allEq x y := by
    obtain ⟨a, rfl⟩ := π₀.mk_surjective x
    obtain ⟨b, rfl⟩ := π₀.mk_surjective y
    exact (vertexComponent a).trans (vertexComponent b).symm

private theorem vertexIso (x y : Bool) (a : (x ⟶[SSet.{0}] y) _⦋0⦌) : IsIso (homMk a) := by
  have he (z : Bool) (f g : of.{0} z ⟶ of.{0} z) : f = g :=
    (homEquiv z z).injective (Subsingleton.elim (α := π₀ I) _ _)
  let i : of.{0} x ≅ of.{0} y := ⟨homMk a, homMk (v 0), he x _ _, he y _ _⟩
  exact i.isIso_hom

-- Swapping objects gives an original homwise Kan fibration with non-Kan target
-- homs. The equivalences between different objects have no strict inverses.
private def swap : EnrichedFunctor SSet.{0} Bool Bool where
  obj x := !x
  map _ _ := 𝟙 I
  map_id _ := rfl
  map_comp x y z := by cases x <;> cases y <;> cases z <;> rfl

private theorem swapKan (x y : Bool) : HomotopicalAlgebra.Fibration (swap.map x y) :=
  inferInstanceAs (HomotopicalAlgebra.Fibration (𝟙 I))

private theorem swapLifts : StrictEquivalenceLifting swap := by
  intro x y a _
  cases y
  · exact ⟨true, rfl, a, vertexIso x true a, rfl⟩
  · exact ⟨false, rfl, a, vertexIso x false a, rfl⟩

example : ¬ ((true ⟶[SSet.{0}] false)).KanComplex := not_kanComplex_stdSimplex_one

-- The original arrow is arbitrary. Its image equation holds in the non-Kan
-- hom itself and both distinct objects occur in the lift.
example (a : (true ⟶[SSet.{0}] false) _⦋0⦌) :
    ∃ b : (false ⟶[SSet.{0}] true) _⦋0⦌,
      IsIso (localizedVertex b) ∧ (swap.map false true).app _ b = a := by
  have h := (componentIsoLifting_iff_strictEquivalenceLifting swap swapKan).2 swapLifts
  obtain ⟨x', hx', b, hb, he⟩ :=
    (componentIsoLifting_iff_localizedVertexLifting swap swapKan).1 h false false a
      ((isIso_homMk_iff_isIso_localizedVertex a).1 (vertexIso true false a))
  change (!x') = false at hx'
  have ht : x' = true :=
    (Bool.not_not x').symm.trans (congrArg Bool.not hx')
  subst x'
  exact ⟨b, hb, he⟩

end
end SimplicialOrdinaryActionTests
