module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedFilteredModel
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import HigherToposTheory.Chapter5.AdjointColimitPreservation

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Joint surjectivity on functor components along the given opposite cone. -/
@[expose] def CatInfinityCoconeComponents (A : SSet.{u}) {J : SSet.{u+1}}
    (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u}) : Prop :=
  ∀ f : A ⟶ catInfinityUnderlying (catInfinityCoconeApex c),
    ∃ (j : J _⦋0⦌)
      (g : A ⟶ catInfinityUnderlying ((simplicialLeftConeDiagram.app J ≫ c).app (op ⦋0⦌) j)),
      functionSpaceIsoClass (g ≫ catInfinityCoconeLeg c j) = functionSpaceIsoClass f

set_option backward.isDefEq.respectTransparency false in
/-- Taking the opposite cone commutes with reindexing on the actual join. -/
theorem catInfinityOppositeCocone_reindex {I J : SSet.{u+1}} (v : I ⟶ J)
    (c : simplicialRightCone J ⟶ filteredColimitCatInfinity.{u}) :
    catInfinityOppositeCocone (simplicialRightConeFunctor.map v ≫ c) =
      simplicialLeftConeFunctor.map (opFunctor.map v) ≫ catInfinityOppositeCocone c := by
  have h := oppositeUnderJoinSimplexIso_inv_diagram_naturality v ⦋0⦌
  simp only [catInfinityOppositeCocone, oppositeCoconeDiagram, Functor.map_comp, Category.assoc]
  let e := opFunctor.map c ≫ (opFunctorCompOpFunctorIso.app ambientOppositeCatInfinity.{u}).hom
  change (oppositeUnderJoinSimplexIso I ⦋0⦌).inv ≫
      opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (v ×ₘ 𝟙 (Δ[0] : SSet.{u+1}))) ≫ e =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ opFunctor.map v) ≫
      (oppositeUnderJoinSimplexIso J ⦋0⦌).inv ≫ e
  simpa only [Category.assoc] using congrArg (fun t ↦ t ≫ e) h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem leftReindexPoint {I J : SSet.{u+1}} (v : I ⟶ J) :
    simplicialLeftConePoint.app I ≫ simplicialLeftConeFunctor.map v = simplicialLeftConePoint.app J := by
  change simplicialJoinInl Δ[0] I ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ v) = _
  rw [simplicialJoinInl_naturality, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem leftReindexVertex {I J : SSet.{u+1}} (v : I ⟶ J)
    (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u}) (i : I _⦋0⦌) :
    (simplicialLeftConeDiagram.app I ≫ (simplicialLeftConeFunctor.map v ≫ c)).app (op ⦋0⦌) i =
      (simplicialLeftConeDiagram.app J ≫ c).app (op ⦋0⦌) (v.app (op ⦋0⦌) i) := by
  have hn : simplicialLeftConeDiagram.app I ≫ simplicialLeftConeFunctor.map v =
      v ≫ simplicialLeftConeDiagram.app J := (simplicialLeftConeDiagram.naturality v).symm
  rw [← Category.assoc, hn, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem leftReindexEdge {I J : SSet.{u+1}} (v : I ⟶ J)
    (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u}) (i : I _⦋0⦌) :
    (catInfinityCoconeEdge (simplicialLeftConeFunctor.map v ≫ c) i).edge =
      (catInfinityCoconeEdge c (v.app (op ⦋0⦌) i)).edge := by
  change yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ yonedaEquiv.symm i) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ v) ≫ c) =
    yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ yonedaEquiv.symm (v.app _ i)) ≫ c)
  rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
    prod_comp, Category.id_comp, yonedaEquiv_symm_comp]

private theorem underlyingMap_transport {x y x' y' : ambientOppositeCatInfinity.{u} _⦋0⦌}
    (hx : x = x') (hy : y = y') (e : Edge x y) (e' : Edge x' y')
    (he : e.edge = e'.edge) :
    catInfinityUnderlyingMap e ≫ eqToHom (congrArg catInfinityUnderlying hx) =
      eqToHom (congrArg catInfinityUnderlying hy) ≫ catInfinityUnderlyingMap e' := by
  subst x'
  subst y'
  cases e
  cases e'
  cases he
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A factorization over a reindexed opposite cone gives a factorization
over the original stage at its image, through exactly the original leg. -/
theorem CatInfinityCoconeComponents.of_reindex {A : SSet.{u}} {I J : SSet.{u+1}}
    {c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u}} (v : I ⟶ J)
    (h : CatInfinityCoconeComponents A (simplicialLeftConeFunctor.map v ≫ c)) :
    CatInfinityCoconeComponents A c := by
  have hp : catInfinityCoconeApex (simplicialLeftConeFunctor.map v ≫ c) = catInfinityCoconeApex c := by
    simp only [catInfinityCoconeApex, ← Category.assoc, leftReindexPoint]
  intro f
  obtain ⟨i, g, hg⟩ := h (f ≫ eqToHom (congrArg catInfinityUnderlying hp.symm))
  let j := v.app (op ⦋0⦌) i
  have hj := leftReindexVertex v c i
  have he := leftReindexEdge v c i
  refine ⟨j, g ≫ eqToHom (congrArg catInfinityUnderlying hj), ?_⟩
  have hm := underlyingMap_transport hp hj _ _ he
  rw [Category.assoc, ← hm, ← Category.assoc, ← post_functionSpaceIsoClass, hg,
    post_functionSpaceIsoClass, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- To prove the finite-component comparison on the original cocone it
suffices to prove it on arbitrary cocones on lifted small filtered poset
nerves. No replacement of the chosen apex or its legs enters reindexing. -/
theorem catInfinityCoconeComponents_of_smallFilteredPosets (A : SSet.{u})
    (h : ∀ (P : Type u) [PartialOrder P] [CategoryTheory.IsFiltered P],
      ∀ (c : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve P)) ⟶
        filteredColimitCatInfinity.{u}), IsColimitDiagram c →
          CatInfinityCoconeComponents A (catInfinityOppositeCocone c))
    {J : SSet.{u+1}} [FunctorToTypes.Small.{u} J]
    (hJ : IsKappaFiltered J Cardinal.aleph0.{u})
    (c : simplicialRightCone J ⟶ filteredColimitCatInfinity.{u}) (hc : IsColimitDiagram c) :
    CatInfinityCoconeComponents A (catInfinityOppositeCocone c) := by
  let : ambientOppositeCatInfinity.{u}.Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u+1} ambientOppositeQuasicategories.{u}) _ _
      ambientOppositeQuasicategories_kanComplex
  let : filteredColimitCatInfinity.{u}.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨P, hP, v, hfilt, _, hcol⟩ := exists_smallFilteredPoset_colimitRestriction hJ c hc
  let : PartialOrder P := hP
  let : CategoryTheory.IsFiltered P := hfilt
  apply CatInfinityCoconeComponents.of_reindex (opFunctor.map v)
  rw [← catInfinityOppositeCocone_reindex]
  exact h P _ hcol

end

end HigherToposTheory
