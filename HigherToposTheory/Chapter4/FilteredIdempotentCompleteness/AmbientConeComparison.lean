module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ThreeSkeletonSplitting
public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter3.MarkedMappingSpaces
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Recover the original small value from a vertex of the Book's opposite
ambient quasicategory. -/
abbrev catInfinityUnderlying (x : ambientOppositeCatInfinity.{u} _⦋0⦌) : SSet.{u} :=
  (show SmallQuasicategory.{u}ᵒᵖ from coherentNerveVertexEquiv _ x).unop.1

instance (x : ambientOppositeCatInfinity.{u} _⦋0⦌) : (catInfinityUnderlying x).Quasicategory :=
  (show SmallQuasicategory.{u}ᵒᵖ from coherentNerveVertexEquiv _ x).unop.2

/-- Evaluate a vertex of the actual sharp Hom and use fullness of the
universe lift to return the map between original small simplicial sets. -/
def ambientOppositeHomVertexMap {a b : ambientOppositeQuasicategories.{u}}
    (t : (a ⟶[SSet.{u+1}] b) _⦋0⦌) :
    (show SmallQuasicategory.{u}ᵒᵖ from b).unop.1 ⟶ (show SmallQuasicategory.{u}ᵒᵖ from a).unop.1 := by
  let s : 𝟙_ SSet.{u+1} ⟶ (ihom (ambientMarkedValue b).obj).obj (ambientMarkedValue a).obj :=
    (SSet.unitHomEquiv _).symm t ≫ (MarkedSSet.sharpMap _ _).ι ≫ (MarkedSSet.ihomSubcomplex _ _).ι
  exact fullyFaithfulSSetULift.{u,u+1}.preimage ((ρ_ (ambientMarkedValue b).obj).inv ≫ uncurry s)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the vertex induced by a specified marked map recovers that
very map after lifting. This is the computation used for strict model legs. -/
theorem ambientOppositeHomVertexMap_markedMap {a b : ambientOppositeQuasicategories.{u}}
    (f : ambientMarkedValue b ⟶ ambientMarkedValue a) :
    (SSet.uliftFunctor.{u+1,u}).map (ambientOppositeHomVertexMap (a := a) (b := b)
      ((SSet.unitHomEquiv _) ((MarkedSSet.sharpMapEquiv (𝟙_ SSet.{u+1}) _ _).symm
        (CartesianMonoidalCategory.snd _ _ ≫ f)))) = f.hom := by
  let X := ambientMarkedValue b
  let Y := ambientMarkedValue a
  let F : MarkedSSet.sharp.obj (𝟙_ SSet.{u+1}) ⊗ X ⟶ Y :=
    CartesianMonoidalCategory.snd _ _ ≫ f
  have hf : ((MarkedSSet.sharpMapEquiv (𝟙_ SSet.{u+1}) X Y).symm F ≫
      (MarkedSSet.sharpMap X Y).ι) ≫ (MarkedSSet.ihomSubcomplex X Y).ι =
        curry ((β_ X.obj (𝟙_ SSet.{u+1})).hom ≫ F.hom) := rfl
  dsimp only [ambientOppositeHomVertexMap]
  rw [fullyFaithfulSSetULift.map_preimage, Equiv.symm_apply_apply, ← Category.assoc, hf, uncurry_curry]
  change (ρ_ X.obj).inv ≫ (β_ X.obj (𝟙_ SSet.{u+1})).hom ≫ (λ_ X.obj).hom ≫ f.hom = _
  rw [← Category.assoc ((β_ X.obj (𝟙_ SSet.{u+1})).hom),
    braiding_leftUnitor, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Read an actual edge of the opposite ambient category as a functor
between its original small values, in the direction of the underlying functor. -/
def catInfinityUnderlyingMap {x y : ambientOppositeCatInfinity.{u} _⦋0⦌}
    (e : Edge x y) : catInfinityUnderlying y ⟶ catInfinityUnderlying x := by
  let a := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} x
  let b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} y
  let z : CoherentNerveEdge a b := ⟨yonedaEquiv.symm e.edge, by
    constructor
    · change coherentNerveVertexEquiv _ (yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        yonedaEquiv.symm e.edge)) = a
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.src_eq]
    · change coherentNerveVertexEquiv _ (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        yonedaEquiv.symm e.edge)) = b
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.tgt_eq]⟩
  exact ambientOppositeHomVertexMap (coherentNerveEdgeEquiv a b z)

/-- The actual left cone in the opposite of `Cat∞` encodes the original
colimit cocone in `Cat∞`. This vertex is its given apex. -/
abbrev catInfinityCoconeApex {J : SSet.{u+1}} (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u}) :
    ambientOppositeCatInfinity.{u} _⦋0⦌ :=
  yonedaEquiv (simplicialLeftConePoint.app J ≫ c)

set_option backward.isDefEq.respectTransparency false in
/-- Extract the edge of the given opposite cone from its apex to an original stage vertex. -/
def catInfinityCoconeEdge {J : SSet.{u+1}} (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
    (j : J _⦋0⦌) : Edge (catInfinityCoconeApex c)
      ((simplicialLeftConeDiagram.app J ≫ c).app (op ⦋0⦌) j) := by
  let q := (simplicialJoinStdIso.{u+1} 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ yonedaEquiv.symm j) ≫ c
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u+1} 0 0).inv = simplicialJoinInl _ _ := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
    congr 1; ext i; fin_cases i; rfl
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u+1} 0 0).inv = simplicialJoinInr _ _ := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
    congr 1; ext i; fin_cases i; rfl
  let k : simplicialJoin (Δ[0] : SSet.{u+1}) Δ[0] ⟶ simplicialJoin (Δ[0] : SSet.{u+1}) J :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ yonedaEquiv.symm j)
  have hkl : simplicialJoinInl _ _ ≫ k = simplicialLeftConePoint.app J := by
    dsimp only [k]
    rw [simplicialJoinInl_naturality, Category.id_comp]
    rfl
  have hkr : simplicialJoinInr _ _ ≫ k = yonedaEquiv.symm j ≫ simplicialLeftConeDiagram.app J := by
    dsimp only [k]
    rw [simplicialJoinInr_naturality]
    rfl
  refine Edge.mk (yonedaEquiv q) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫ k ≫ c) = _
    rw [h₀, ← Category.assoc, hkl]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫ k ≫ c) = _
    rw [h₁, ← Category.assoc, hkr, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- Underlying map of the original cocone leg from the given stage to the given apex. -/
abbrev catInfinityCoconeLeg {J : SSet.{u+1}} (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
    (j : J _⦋0⦌) : catInfinityUnderlying ((simplicialLeftConeDiagram.app J ≫ c).app (op ⦋0⦌) j) ⟶
      catInfinityUnderlying (catInfinityCoconeApex c) :=
  catInfinityUnderlyingMap (catInfinityCoconeEdge c j)

/-- The ambient quasicategory of the given small quasicategories, expressed
as the opposite of the Book's naturally marked opposite classifier. -/
abbrev filteredColimitCatInfinity : SSet.{u+1} := ambientOppositeCatInfinity.{u}.op

/-- Turn the supplied right cocone into the actual left cone in the Book's
opposite presentation, retaining the original diagram and apex. -/
def catInfinityOppositeCocone {J : SSet.{u+1}} (c : simplicialRightCone J ⟶ filteredColimitCatInfinity.{u}) :
    simplicialLeftCone J.op ⟶ ambientOppositeCatInfinity.{u} :=
  oppositeCoconeDiagram c ≫ (opFunctorCompOpFunctorIso.app ambientOppositeCatInfinity.{u}).hom

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem catInfinityOppositeCocone_diagram {J : SSet.{u+1}}
    (c : simplicialRightCone J ⟶ filteredColimitCatInfinity.{u}) :
    simplicialLeftConeDiagram.app J.op ≫ catInfinityOppositeCocone c =
      opFunctor.map (simplicialRightConeDiagram.app J ≫ c) ≫
        (opFunctorCompOpFunctorIso.app ambientOppositeCatInfinity.{u}).hom := by
  exact oppositeCoconeDiagram_restrict_assoc c _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem catInfinityOppositeCocone_point {J : SSet.{u+1}}
    (c : simplicialRightCone J ⟶ filteredColimitCatInfinity.{u}) :
    simplicialLeftConePoint.app J.op ≫ catInfinityOppositeCocone c =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConePoint.app J ≫ c) ≫
        (opFunctorCompOpFunctorIso.app ambientOppositeCatInfinity.{u}).hom := by
  have h : simplicialLeftConePoint.app J.op ≫ (oppositeUnderJoinSimplexIso J ⦋0⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConePoint.app J) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] J.op =
      _ ≫ opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr J (stdSimplex.obj ⦋0⦌)) ≫ _
    rw [oppositeUnderJoinSimplexIso_free, Iso.inv_hom_id_assoc]
  rw [catInfinityOppositeCocone, ← Category.assoc, oppositeCoconeDiagram, ← Category.assoc, h]
  simp only [Functor.map_comp, Category.assoc]

/-- This change of presentation detects the colimit property of the supplied
cocone. -/
theorem isLimitDiagram_catInfinityOppositeCocone_iff {J : SSet.{u+1}}
    (c : simplicialRightCone J ⟶ filteredColimitCatInfinity.{u}) :
    IsLimitDiagram (catInfinityOppositeCocone c) ↔ IsColimitDiagram c := by
  let : ambientOppositeCatInfinity.{u}.Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u+1} ambientOppositeQuasicategories.{u}) _ _
      ambientOppositeQuasicategories_kanComplex
  let : filteredColimitCatInfinity.{u}.Quasicategory := HigherToposTheory.quasicategory_op
  let : ((opFunctor ⋙ opFunctor).obj ambientOppositeCatInfinity.{u}).Quasicategory :=
    HigherToposTheory.quasicategory_op (X := filteredColimitCatInfinity.{u})
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (C := (opFunctor ⋙ opFunctor).obj ambientOppositeCatInfinity.{u})
    (D := ambientOppositeCatInfinity.{u}) (categoricalEquivalences.of_isIso (opFunctorCompOpFunctorIso.app ambientOppositeCatInfinity.{u}).hom)
    (oppositeCoconeDiagram c)).trans (isColimitDiagram_iff_isLimitDiagram_opposite c).symm

/-- From the actual chosen cocone it suffices to factor maps of the finite
idempotent three-skeleton, up to coherent isomorphism, through one original
leg. The output splits the given coherent idempotent at the given apex. -/
theorem isIdempotentComplete_of_catInfinityCocone_finiteFactorization
    {J : SSet.{u+1}} (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
    (hc : ∀ j : J _⦋0⦌, IsIdempotentComplete
      (catInfinityUnderlying ((simplicialLeftConeDiagram.app J ≫ c).app (op ⦋0⦌) j)))
    (h : ∀ f : (filteredIdempotentThreeSkeleton : SSet.{u}) ⟶ catInfinityUnderlying (catInfinityCoconeApex c),
      ∃ (j : J _⦋0⦌) (g : (filteredIdempotentThreeSkeleton : SSet.{u}) ⟶
        catInfinityUnderlying ((simplicialLeftConeDiagram.app J ≫ c).app (op ⦋0⦌) j)),
        ∃ H : (filteredIdempotentThreeSkeleton : SSet.{u}) ⊗ coherentIso.{u} ⟶
            catInfinityUnderlying (catInfinityCoconeApex c),
          CartesianMonoidalCategory.lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = g ≫ catInfinityCoconeLeg c j ∧
          CartesianMonoidalCategory.lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = f) :
    IsIdempotentComplete (catInfinityUnderlying (catInfinityCoconeApex c)) := by
  intro F
  obtain ⟨j, g, H, h₀, h₁⟩ := h (filteredIdempotentThreeSkeleton.ι ≫ F)
  exact isEffective_of_threeSkeleton_factors_up_to_equivalence (hc j) (catInfinityCoconeLeg c j) F g H h₀ h₁

/-- For the finite test shape, joint surjectivity on the equivalence classes
of the actual functor-space vertices suffices. -/
theorem isIdempotentComplete_of_catInfinityCocone_finiteComponents
    {J : SSet.{u+1}} (c : simplicialLeftCone J ⟶ ambientOppositeCatInfinity.{u})
    (hc : ∀ j : J _⦋0⦌, IsIdempotentComplete
      (catInfinityUnderlying ((simplicialLeftConeDiagram.app J ≫ c).app (op ⦋0⦌) j)))
    (h : ∀ f : (filteredIdempotentThreeSkeleton : SSet.{u}) ⟶ catInfinityUnderlying (catInfinityCoconeApex c),
      ∃ (j : J _⦋0⦌) (g : (filteredIdempotentThreeSkeleton : SSet.{u}) ⟶
        catInfinityUnderlying ((simplicialLeftConeDiagram.app J ≫ c).app (op ⦋0⦌) j)),
        functionSpaceIsoClass (g ≫ catInfinityCoconeLeg c j) = functionSpaceIsoClass f) :
    IsIdempotentComplete (catInfinityUnderlying (catInfinityCoconeApex c)) := by
  apply isIdempotentComplete_of_catInfinityCocone_finiteFactorization c hc
  intro f
  obtain ⟨j, g, hg⟩ := h f
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq hg
  exact ⟨j, g, H, h₀, h₁⟩

end

end HigherToposTheory
