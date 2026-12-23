module

public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import HigherToposTheory.Chapter1.BisimplicialReedyInjective
public import HigherToposTheory.Chapter1.CosimplicialSimplexReedy
public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.LeftQuillenBifunctors
public import HigherToposTheory.Chapter1.ReedyMatchingOpposite
public import HigherToposTheory.Chapter1.ReedyQuillenEquivalences
public import HigherToposTheory.Chapter1.ReedySimplexCategory
public import HigherToposTheory.Chapter1.ReedyStageExtensionEquivalence
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.End

import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Coend left Quillen bifunctors and geometric realization on simplicial objects

This module formalizes:
- [HTT Example A.2.9.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=867) (April 9, 2017,
  printed p. 849): for any simplicial model category `A`, the coend
  `∫_Δ : Fun(Δ, A) × Fun(Δᵒᵖ, Set_Δ) → A` is a left Quillen bifunctor with respect to the Reedy
  model structures; fixing a Reedy cofibrant cosimplicial object `X•` yields a left Quillen
  functor from bisimplicial sets (with the Reedy = injective model structure of Example A.2.9.21)
  to `A`.
- [HTT Example A.2.9.29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=867) (April 9, 2017,
  printed p. 849): for any simplicial model category `A`, the coend
  `∫_{Δᵒᵖ} : Fun(Δᵒᵖ, A) × Fun(Δ, Set_Δ) → A` is a left Quillen bifunctor with respect to the
  Reedy model structures; `Δ• → 1` is a Reedy cofibrant replacement; `X• ↦ ∫_{Δᵒᵖ} (X•, 1)` is
  naturally isomorphic to `colim X•`, which is left Quillen for the projective model structure
  but not for the Reedy model structure (witnessed explicitly on `A = Set_Δ`); and geometric
  realization `|X•| = ∫_{Δᵒᵖ} (X•, Δ•)` is a left Quillen functor for the Reedy model structure.

## Overlap and consolidation note

Sections 1–3 (`NatReedy`, `reedyModelCategory`, `coendBifunctor`, and
`isLeftQuillenBifunctor_coendBifunctor`) provide a self-contained implementation on `main` for
small Reedy categories with objects in bijection with `ℕ` (one object per degree) and trivial
distinguished endomorphisms. This overlaps with open PRs
`higher-category-formalization/higher-topos-theory#1382` (general Reedy categories with
`HasTrivialEndomorphisms`, proving Proposition A.2.9.26) and
`higher-category-formalization/higher-topos-theory#1697` (Reedy model structure on `Δᵒᵖ`-diagrams).
Keeping Sections 1–3 scoped in `HigherToposTheory.ReedyCoendExamples` avoids stacking on open PRs
and requires only `HasLimitsOfSize.{0, 0}` / `HasColimitsOfSize.{0, 0}` (whereas `#1382`'s
`isLeftQuillenBifunctor_coendBifunctor` currently asks for larger colimits, though its
`pushoutProductModelAxiom_coendBifunctor` needs only small colimit preservation). Once `#1382` is
merged to `main`, Sections 1–3 should be retired in a consolidation pass by rebasing Sections 4–5
directly onto `#1382`'s general Reedy model structure and coend bifunctor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial

namespace HigherToposTheory.ReedyCoendExamples

open ReedyCategory

noncomputable section

/-! ## Section 1: `ℕ`-graded Reedy categories with trivial distinguished endomorphisms -/

/-- A small Reedy category whose objects are bijectively graded by `ℕ` strictly increasing along
strict Reedy steps, with all distinguished endomorphisms equal to identities. Both `Δ` and `Δᵒᵖ`
carry this structure. -/
structure NatReedy (J : Type) [SmallCategory J] (R : ReedyCategory J) where
  deg : J ≃ ℕ
  deg_lt : ∀ ⦃X Y : J⦄, reedyStep R.left R.right X Y → deg X < deg Y
  left_endo : ∀ (x : J) (e : x ⟶ x), R.left e → e = 𝟙 x
  right_endo : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x

/-- The simplex category `Δ` is `ℕ`-graded by `SimplexCategory.len` with trivial distinguished
endomorphisms. -/
def simplexNatReedy : NatReedy SimplexCategory simplexReedyCategory where
  deg :=
    { toFun := SimplexCategory.len
      invFun := SimplexCategory.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  deg_lt _ _ h := SimplexCategory.reedyStructure.deg_lt_of_reedyStep h
  left_endo x e he := by
    have : Epi e := SimplexCategory.epi_iff_surjective.mpr ((simplexReedyCategory_left_iff e).mp he)
    have : IsIso e := (SimplexCategory.isIso_iff_of_epi e).mpr rfl
    obtain ⟨h, rfl⟩ := simplexReedyCategory.iso_eqToHom e
    rfl
  right_endo x e he := by
    have : Mono e := SimplexCategory.mono_iff_injective.mpr ((simplexReedyCategory_right_iff e).mp he)
    have : IsIso e := (SimplexCategory.isIso_iff_of_mono e).mpr rfl
    obtain ⟨h, rfl⟩ := simplexReedyCategory.iso_eqToHom e
    rfl

/-- Opposite of an `ℕ`-graded Reedy category. -/
def NatReedy.op {J : Type} [SmallCategory J] {R : ReedyCategory J} (N : NatReedy J R) :
    NatReedy Jᵒᵖ R.op where
  deg :=
    { toFun := fun x ↦ N.deg x.unop
      invFun := fun n ↦ Opposite.op (N.deg.symm n)
      left_inv := fun x ↦ by
        show Opposite.op (N.deg.symm (N.deg x.unop)) = x
        rw [N.deg.symm_apply_apply]
      right_inv := fun n ↦ N.deg.apply_symm_apply n }
  deg_lt _ _ h := N.deg_lt (reedyStep_op_iff.mp h)
  left_endo x e he := Quiver.Hom.unop_inj (N.right_endo x.unop e.unop he)
  right_endo x e he := Quiver.Hom.unop_inj (N.left_endo x.unop e.unop he)

/-- `Δᵒᵖ` is `ℕ`-graded with trivial distinguished endomorphisms. -/
def simplexOpNatReedy : NatReedy SimplexCategoryᵒᵖ simplexReedyCategory.op :=
  simplexNatReedy.op

section Stages

variable {J : Type} [SmallCategory J] {R : ReedyCategory J} (N : NatReedy J R)

/-- Objects of degree strictly below `n`. -/
def stageProp (n : ℕ) : ObjectProperty J := fun x ↦ N.deg x < n

/-- The unique object of degree `n`. -/
def stageObj (n : ℕ) : J := N.deg.symm n

@[simp]
theorem deg_stageObj (n : ℕ) : N.deg (stageObj N n) = n :=
  N.deg.apply_symm_apply n

/-- Stage `n` adjoins `stageObj N n` to `stageProp N n`, satisfying all corrected `StageExtension`
axioms. -/
theorem stageExtension (n : ℕ) : R.StageExtension (stageProp N n) (stageObj N n) where
  earlier _ _ h hy := (N.deg_lt h).trans hy
  predecessors _ h := by
    change N.deg _ < n
    simpa [stageObj] using N.deg_lt h
  new_not_earlier := by
    change ¬ N.deg (N.deg.symm n) < n
    simp
  left_endomorphism := N.left_endo _
  right_endomorphism := N.right_endo _

theorem enlargedStageProperty_iff_stageProp_succ (n : ℕ) (x : J) :
    enlargedStageProperty (stageProp N n) (stageObj N n) x ↔ stageProp N (n + 1) x := by
  change (N.deg x < n ∨ x = N.deg.symm n) ↔ N.deg x < n + 1
  constructor
  · rintro (h | rfl)
    · exact Nat.lt_succ_of_lt h
    · simp
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (N.deg.injective (by simp [h]))

/-- Strict isomorphism identifying the enlarged stage at `n` with `stageProp N (n + 1)`. -/
def enlargedStageEquivSucc (n : ℕ) :
    (enlargedStageProperty (stageProp N n) (stageObj N n)).FullSubcategory ≌
      (stageProp N (n + 1)).FullSubcategory where
  functor := ObjectProperty.ιOfLE (fun x hx ↦ (enlargedStageProperty_iff_stageProp_succ N n x).1 hx)
  inverse := ObjectProperty.ιOfLE (fun x hx ↦ (enlargedStageProperty_iff_stageProp_succ N n x).2 hx)
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

/-- Inclusion of stage `m` into stage `n` whenever `m ≤ n`. -/
def stageIncl {m n : ℕ} (h : m ≤ n) :
    (stageProp N m).FullSubcategory ⥤ (stageProp N n).FullSubcategory :=
  ObjectProperty.ιOfLE (fun _ hx ↦ lt_of_lt_of_le hx h)

@[simp]
theorem stageIncl_refl (n : ℕ) : stageIncl N (le_refl n) = 𝟭 _ := rfl

theorem stageIncl_comp {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    stageIncl N h₁ ⋙ stageIncl N h₂ = stageIncl N (h₁.trans h₂) := rfl

end Stages

/-! ## Section 2: The Reedy model structure on `J ⥤ A` for an `ℕ`-graded Reedy category -/

section ReedyModel

set_option backward.isDefEq.respectTransparency false

variable {J : Type} [SmallCategory J] (R : ReedyCategory J)
variable {A : Type*} [Category* A]

/-- The map on matching objects induced by a natural transformation of diagrams. -/
def matchingLimitMap [HasLimitsOfSize.{0, 0} A] {F G : J ⥤ A} (f : F ⟶ G) (j : J) :
    R.matchingObject F j ⟶ R.matchingObject G j :=
  limMap (Functor.whiskerLeft (R.matchingIndexToBase j) f)

@[reassoc (attr := simp)]
theorem matchingLimitMap_π [HasLimitsOfSize.{0, 0} A] {F G : J ⥤ A} (f : F ⟶ G) (j : J)
    (a : R.MatchingIndex j) :
    matchingLimitMap R f j ≫ limit.π (R.matchingDiagram G j) a =
      limit.π (R.matchingDiagram F j) a ≫ f.app a.obj.right :=
  limit.lift_π _ _

set_option backward.isDefEq.respectTransparency false in
theorem matchingSquare [HasLimitsOfSize.{0, 0} A] {F G : J ⥤ A} (f : F ⟶ G) (j : J) :
    f.app j ≫ R.matchingMap G j = R.matchingMap F j ≫ matchingLimitMap R f j := by
  apply limit.hom_ext
  intro a
  rw [Category.assoc, R.matchingMap_π, Category.assoc, matchingLimitMap_π,
    ← Category.assoc, R.matchingMap_π]
  exact (f.naturality a.obj.hom).symm

/-- The relative matching map `F(j) ⟶ G(j) ×_{M_j(G)} M_j(F)` of HTT Proposition A.2.9.19. -/
def relativeMatchingMap [HasLimitsOfSize.{0, 0} A] {F G : J ⥤ A} (f : F ⟶ G) (j : J) :
    F.obj j ⟶ pullback (R.matchingMap G j) (matchingLimitMap R f j) :=
  pullback.lift (f.app j) (R.matchingMap F j) (matchingSquare R f j)

@[reassoc (attr := simp)]
theorem relativeMatchingMap_fst [HasLimitsOfSize.{0, 0} A] {F G : J ⥤ A} (f : F ⟶ G) (j : J) :
    relativeMatchingMap R f j ≫ pullback.fst (R.matchingMap G j) (matchingLimitMap R f j) =
      f.app j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeMatchingMap_snd [HasLimitsOfSize.{0, 0} A] {F G : J ⥤ A} (f : F ⟶ G) (j : J) :
    relativeMatchingMap R f j ≫ pullback.snd (R.matchingMap G j) (matchingLimitMap R f j) =
      R.matchingMap F j :=
  pullback.lift_snd _ _ _

/-- Reedy cofibrations: maps whose relative latching maps are cofibrations at every object. -/
def reedyCofibrations (A : Type*) [Category* A] [ModelCategory A] [HasColimitsOfSize.{0, 0} A] :
    MorphismProperty (J ⥤ A) :=
  fun _ _ f ↦ ∀ j : J, Cofibration (relativeLatchingMap f R j)

/-- Reedy fibrations: maps whose relative matching maps are fibrations at every object. -/
def reedyFibrations (A : Type*) [Category* A] [ModelCategory A] [HasLimitsOfSize.{0, 0} A] :
    MorphismProperty (J ⥤ A) :=
  fun _ _ f ↦ ∀ j : J, Fibration (relativeMatchingMap R f j)

section TrivialCharacterization

variable {R}

private theorem isRightSieve_latchingObjects (j : J) :
    IsRightSieve (R.latchingObjects j) := by
  intro a b g hb he
  have hba : reedyStep R.left R.right a.left.obj b.left.obj :=
    reedyStep_iff.2 ⟨fun e ↦ hb (e.symm.trans he), Or.inl ⟨g.left.hom, g.left.property⟩⟩
  rw [he] at hba
  have hab : reedyStep R.left R.right b.left.obj j :=
    reedyStep_iff.2 ⟨hb, Or.inl ⟨b.hom.hom, b.hom.property⟩⟩
  exact R.wellFounded_step.asymmetric _ _ hba hab

private theorem trivialCofibration_latchingColimitMap [ModelCategory A] [HasColimitsOfSize.{0, 0} A]
    (hEnd : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    {F G : J ⥤ A} (f : F ⟶ G) (j : J)
    (hf : ∀ a : R.RightSlice j, R.latchingObjects j a →
      trivialCofibrations A (relativeLatchingMap f R a.left.obj)) :
    trivialCofibrations A (rightSieveColimitMap f (R.latchingObjects j)) := by
  let I₀ : ObjectProperty (R.RightSlice j) := ⊥
  have hI₀ : ∀ a, I₀ a → R.latchingObjects j a := fun _ h ↦ h.elim
  have : IsEmpty I₀.FullSubcategory := ⟨fun a ↦ a.property⟩
  have hInit (D : J ⥤ A) : IsInitial (colimit (rightSieveDiagram D I₀)) :=
    (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _)).toFun (colimit.isColimit _)
  have : IsIso (rightSieveColimitMap f I₀) := by
    rw [(hInit F).hom_ext (rightSieveColimitMap f I₀) ((hInit F).uniqueUpToIso (hInit G)).hom]
    infer_instance
  have h := trivialCofibration_rightSieveComparison (fun _ _ _ hb ↦ hb.elim)
    (isRightSieve_latchingObjects j) hI₀ hEnd f hf
  have hfac : pushout.inl (rightSieveInclusionMap F hI₀) (rightSieveColimitMap f I₀) ≫
      rightSieveComparison f hI₀ = rightSieveColimitMap f (R.latchingObjects j) :=
    pushout.inl_desc _ _ _
  rw [← hfac]
  have hi : IsIso (pushout.inl (rightSieveInclusionMap F hI₀) (rightSieveColimitMap f I₀)) :=
    (IsPushout.of_hasPushout _ _).isIso_inl_of_isIso
  exact (trivialCofibrations A).comp_mem _ _ ((trivialCofibrations A).of_isIso _) h

/-- A map of diagrams is a Reedy cofibration and an objectwise weak equivalence if and only if
every relative latching map is a trivial cofibration in `A`. -/
theorem reedyTrivialCofibration_iff [ModelCategory A] [HasColimitsOfSize.{0, 0} A]
    (N : NatReedy J R) {F G : J ⥤ A} (f : F ⟶ G) :
    (reedyCofibrations R A f ∧ diagramWeakEquivalences J A f) ↔
      ∀ j : J, trivialCofibrations A (relativeLatchingMap f R j) := by
  constructor
  · rintro ⟨hc, hw⟩ j
    suffices ∀ n : ℕ, ∀ x : J, N.deg x = n →
        trivialCofibrations A (relativeLatchingMap f R x) from this (N.deg j) j rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      have hlat : trivialCofibrations A (rightSieveColimitMap f (R.latchingObjects x)) := by
        apply trivialCofibration_latchingColimitMap N.right_endo f x
        intro a ha
        have hlt : N.deg a.left.obj < n := by
          rw [← hx]
          exact N.deg_lt (reedyStep_iff.2 ⟨ha, Or.inl ⟨a.hom.hom, a.hom.property⟩⟩)
        exact ih _ hlt _ rfl
      have hinl : trivialCofibrations A
          (pushout.inl (latchingMap F R x) (rightSieveColimitMap f (R.latchingObjects x))) :=
        (trivialCofibrations A).of_isPushout (IsPushout.of_hasPushout _ _) hlat
      have hfac : pushout.inl (latchingMap F R x) (rightSieveColimitMap f (R.latchingObjects x)) ≫
          relativeLatchingMap f R x = f.app x := pushout.inl_desc _ _ _
      have hwx : WeakEquivalence (f.app x) := (diagramWeakEquivalences_iff f).1 hw x
      have hwinl : WeakEquivalence
          (pushout.inl (latchingMap F R x) (rightSieveColimitMap f (R.latchingObjects x))) :=
        (mem_trivialCofibrations_iff _).1 hinl |>.2
      have hwr : WeakEquivalence (relativeLatchingMap f R x) :=
        weakEquivalence_of_precomp_of_fac hfac
      exact (mem_trivialCofibrations_iff _).2 ⟨hc x, hwr⟩
  · intro ht
    refine ⟨fun j ↦ ((mem_trivialCofibrations_iff _).1 (ht j)).1,
      (diagramWeakEquivalences_iff f).2 fun j ↦ ?_⟩
    have hlat : trivialCofibrations A (rightSieveColimitMap f (R.latchingObjects j)) :=
      trivialCofibration_latchingColimitMap N.right_endo f j fun a _ ↦ ht a.left.obj
    have hinl : trivialCofibrations A
        (pushout.inl (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j))) :=
      (trivialCofibrations A).of_isPushout (IsPushout.of_hasPushout _ _) hlat
    have hfac : pushout.inl (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j)) ≫
        relativeLatchingMap f R j = f.app j := pushout.inl_desc _ _ _
    have hcomp := (trivialCofibrations A).comp_mem _ _ hinl (ht j)
    rw [hfac] at hcomp
    exact ((mem_trivialCofibrations_iff _).1 hcomp).2

/-- Compatibility of `matchingIsoOppositeLatching` with `matchingLimitMap`. -/
private theorem matchingLimitMap_comp_iso [HasLimitsOfSize.{0, 0} A] {F G : J ⥤ A}
    (f : F ⟶ G) (j : J) :
    matchingLimitMap R f j ≫ (R.matchingIsoOppositeLatching G j).hom =
      (R.matchingIsoOppositeLatching F j).hom ≫
        (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j))).unop := by
  apply (cancel_mono (R.matchingIsoOppositeLatching G j).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro a
  rw [Category.assoc, matchingLimitMap_π, Category.assoc,
    R.matchingIsoOppositeLatching_inv_π]
  have hr : (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j))).unop ≫
      (colimit.ι (R.oppositeLatchingDiagram G j) (R.matchingIndexOp j a)).unop =
      (colimit.ι (R.oppositeLatchingDiagram F j) (R.matchingIndexOp j a)).unop ≫ f.app a.obj.right := by
    have h := congrArg Quiver.Hom.unop
      (rightSieveColimitMap_ι (NatTrans.op f) (R.op.latchingObjects (op j)) (R.matchingIndexOp j a))
    rw [unop_comp, unop_comp] at h
    exact h
  rw [hr, ← R.matchingIsoOppositeLatching_inv_π, Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The opposite of `relativeMatchingMap R f j` is isomorphic as an arrow in `Aᵒᵖ` to
`relativeLatchingMap (NatTrans.op f) R.op (op j)`. -/
private def relativeMatchingMapOpArrowIso [HasLimitsOfSize.{0, 0} A] {F G : J ⥤ A}
    (f : F ⟶ G) (j : J) :
    Arrow.mk (relativeLatchingMap (NatTrans.op f) R.op (op j)) ≅
      Arrow.mk (relativeMatchingMap R f j).op := by
  have hpb : IsPullback
      (pullback.fst (R.matchingMap G j) (matchingLimitMap R f j))
      (pullback.snd (R.matchingMap G j) (matchingLimitMap R f j))
      (R.matchingMap G j) (matchingLimitMap R f j) :=
    IsPullback.of_hasPullback _ _
  have hpo_op : IsPushout
      (R.matchingMap G j).op (matchingLimitMap R f j).op
      (pullback.fst (R.matchingMap G j) (matchingLimitMap R f j)).op
      (pullback.snd (R.matchingMap G j) (matchingLimitMap R f j)).op :=
    hpb.op.flip
  let eF := (R.matchingIsoOppositeLatching F j).op
  let eG := (R.matchingIsoOppositeLatching G j).op
  have h1 : eG.hom ≫ (R.matchingMap G j).op = R.op.latchingMap G.op (op j) := by
    apply Quiver.Hom.unop_inj
    simpa [eG] using (R.matchingMap_comp_matchingIsoOppositeLatching G j)
  have h2 : eG.hom ≫ (matchingLimitMap R f j).op =
      rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j)) ≫ eF.hom := by
    apply Quiver.Hom.unop_inj
    simpa [eF, eG] using (matchingLimitMap_comp_iso f j)
  let c : PushoutCocone (latchingMap G.op R.op (op j))
      (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j))) :=
    PushoutCocone.mk
      (pullback.fst (R.matchingMap G j) (matchingLimitMap R f j)).op
      (eF.hom ≫ (pullback.snd (R.matchingMap G j) (matchingLimitMap R f j)).op)
      (by
        rw [← h1, Category.assoc, hpo_op.w, ← Category.assoc, h2, Category.assoc])
  let hc : IsColimit c :=
    PushoutCocone.IsColimit.mk _
      (fun s ↦ hpo_op.isColimit.desc (PushoutCocone.mk s.inl (eF.inv ≫ s.inr) (by
        have hs : (eG.hom ≫ (R.matchingMap G j).op) ≫ s.inl =
            rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j)) ≫ s.inr := by
          simpa [h1] using s.condition
        have h2' : (matchingLimitMap R f j).op ≫ eF.inv =
            eG.inv ≫ rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j)) := by
          apply (cancel_mono eF.hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, ← h2,
            Iso.inv_hom_id_assoc]
        calc (R.matchingMap G j).op ≫ s.inl
            = eG.inv ≫ (eG.hom ≫ (R.matchingMap G j).op) ≫ s.inl := by
              rw [← Category.assoc, Iso.inv_hom_id_assoc]
          _ = eG.inv ≫ rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j)) ≫ s.inr := by
              rw [hs]
          _ = (matchingLimitMap R f j).op ≫ eF.inv ≫ s.inr := by
              rw [← Category.assoc, ← h2', Category.assoc])))
      (fun s ↦ hpo_op.isColimit.fac _ WalkingSpan.left)
      (fun s ↦ by
        change (eF.hom ≫ (pullback.snd (R.matchingMap G j) (matchingLimitMap R f j)).op) ≫ _ = s.inr
        rw [Category.assoc]
        erw [hpo_op.isColimit.fac _ WalkingSpan.right]
        exact Iso.hom_inv_id_assoc _ _)
      (fun s m hml hmr ↦ hpo_op.isColimit.uniq (PushoutCocone.mk s.inl (eF.inv ≫ s.inr) _) m (by
        rintro (_ | _ | _)
        · change ((R.matchingMap G j).op ≫ (pullback.fst _ _).op) ≫ m = (R.matchingMap G j).op ≫ s.inl
          rw [Category.assoc, hml]
        · exact hml
        · have hmr' : eF.hom ≫ (pullback.snd (R.matchingMap G j) (matchingLimitMap R f j)).op ≫ m = s.inr := by
            simpa [Category.assoc] using hmr
          change (pullback.snd (R.matchingMap G j) (matchingLimitMap R f j)).op ≫ m = eF.inv ≫ s.inr
          rw [← hmr', Iso.inv_hom_id_assoc]))
  let isoDom : pushout (latchingMap G.op R.op (op j))
      (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j))) ≅
      op (pullback (R.matchingMap G j) (matchingLimitMap R f j)) :=
    colimit.isoColimitCocone ⟨c, hc⟩
  refine Arrow.isoMk isoDom (Iso.refl _) ?_
  apply pushout.hom_ext
  · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.refl_hom, Category.comp_id]
    have hleg : pushout.inl (latchingMap G.op R.op (op j))
        (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j))) ≫
        isoDom.hom = (pullback.fst (R.matchingMap G j) (matchingLimitMap R f j)).op :=
      colimit.isoColimitCocone_ι_hom ⟨c, hc⟩ WalkingSpan.left
    rw [relativeLatchingMap, pushout.inl_desc, ← Category.assoc, hleg]
    apply Quiver.Hom.unop_inj
    simp
  · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.refl_hom, Category.comp_id]
    have hleg : pushout.inr (latchingMap G.op R.op (op j))
        (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (op j))) ≫
        isoDom.hom = eF.hom ≫ (pullback.snd (R.matchingMap G j) (matchingLimitMap R f j)).op :=
      colimit.isoColimitCocone_ι_hom ⟨c, hc⟩ WalkingSpan.right
    rw [relativeLatchingMap, pushout.inr_desc, ← Category.assoc, hleg, Category.assoc]
    apply Quiver.Hom.unop_inj
    simpa [eF] using (R.matchingMap_comp_matchingIsoOppositeLatching F j)

/-- Dual characterization: a map of diagrams is a Reedy fibration and an objectwise weak
equivalence if and only if every relative matching map is a trivial fibration in `A`. -/
theorem reedyTrivialFibration_iff [ModelCategory A] [HasLimitsOfSize.{0, 0} A]
    (N : NatReedy J R) {F G : J ⥤ A} (f : F ⟶ G) :
    (reedyFibrations R A f ∧ diagramWeakEquivalences J A f) ↔
      ∀ j : J, trivialFibrations A (relativeMatchingMap R f j) := by
  have hLatOp : reedyCofibrations R.op Aᵒᵖ (NatTrans.op f) ↔ reedyFibrations R A f := by
    constructor
    · intro h j
      have hc : cofibrations Aᵒᵖ (relativeLatchingMap (NatTrans.op f) R.op (op j)) :=
        (cofibration_iff _).1 (h (op j))
      have hc' : cofibrations Aᵒᵖ (relativeMatchingMap R f j).op :=
        ((cofibrations Aᵒᵖ).arrow_mk_iso_iff (relativeMatchingMapOpArrowIso f j)).1 hc
      exact (fibration_iff _).2 (by rwa [cofibrations_op] at hc')
    · intro h j
      have hf : fibrations A (relativeMatchingMap R f j.unop) := (fibration_iff _).1 (h j.unop)
      have hc' : cofibrations Aᵒᵖ (relativeMatchingMap R f j.unop).op := by
        rwa [cofibrations_op]
      exact (cofibration_iff _).2
        (((cofibrations Aᵒᵖ).arrow_mk_iso_iff (relativeMatchingMapOpArrowIso f j.unop)).2 hc')
  have hWeakOp : diagramWeakEquivalences Jᵒᵖ Aᵒᵖ (NatTrans.op f) ↔
      diagramWeakEquivalences J A f := by
    constructor
    · intro h j
      have hw : weakEquivalences Aᵒᵖ (f.app j).op := h (op j)
      rwa [weakEquivalences_op] at hw
    · intro h j
      change weakEquivalences Aᵒᵖ (f.app j.unop).op
      rw [weakEquivalences_op]
      exact h j.unop
  have hOp := reedyTrivialCofibration_iff N.op (NatTrans.op f)
  rw [hLatOp, hWeakOp] at hOp
  rw [hOp]
  constructor
  · intro h j
    have ht := h (op j)
    have ht' : trivialCofibrations Aᵒᵖ (relativeMatchingMap R f j).op :=
      ((trivialCofibrations Aᵒᵖ).arrow_mk_iso_iff (relativeMatchingMapOpArrowIso f j)).1 ht
    rwa [trivialCofibrations_op] at ht'
  · intro h j
    have ht' : trivialCofibrations Aᵒᵖ (relativeMatchingMap R f j.unop).op := by
      rw [trivialCofibrations_op]
      exact h j.unop
    exact ((trivialCofibrations Aᵒᵖ).arrow_mk_iso_iff
      (relativeMatchingMapOpArrowIso f j.unop)).2 ht'

end TrivialCharacterization

section Retracts

variable {R}

private theorem rightSieveColimitMap_comp [HasColimitsOfSize.{0, 0} A]
    {F₁ F₂ F₃ : J ⥤ A} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) (j : J) :
    rightSieveColimitMap f (R.latchingObjects j) ≫ rightSieveColimitMap g (R.latchingObjects j) =
      rightSieveColimitMap (f ≫ g) (R.latchingObjects j) := by
  apply colimit.hom_ext
  intro a
  rw [rightSieveColimitMap_ι_assoc, Category.assoc, rightSieveColimitMap_ι, rightSieveColimitMap_ι,
    ← Category.assoc]
  rfl

private theorem rightSieveColimitMap_id [HasColimitsOfSize.{0, 0} A] (F : J ⥤ A) (j : J) :
    rightSieveColimitMap (𝟙 F) (R.latchingObjects j) = 𝟙 _ := by
  apply colimit.hom_ext
  intro a
  rw [rightSieveColimitMap_ι, Category.comp_id]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
private theorem matchingLimitMap_comp [HasLimitsOfSize.{0, 0} A]
    {F₁ F₂ F₃ : J ⥤ A} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) (j : J) :
    matchingLimitMap R f j ≫ matchingLimitMap R g j = matchingLimitMap R (f ≫ g) j := by
  apply limit.hom_ext
  intro a
  rw [Category.assoc, matchingLimitMap_π, ← Category.assoc, matchingLimitMap_π,
    matchingLimitMap_π, Category.assoc, NatTrans.comp_app]

set_option backward.isDefEq.respectTransparency false in
private theorem matchingLimitMap_id [HasLimitsOfSize.{0, 0} A] (F : J ⥤ A) (j : J) :
    matchingLimitMap R (𝟙 F) j = 𝟙 _ := by
  apply limit.hom_ext
  intro a
  rw [matchingLimitMap_π, Category.id_comp]
  exact Category.comp_id _

/-- A retract of natural transformations induces a retract of their relative latching maps. -/
def retractArrow_relativeLatchingMap [HasColimitsOfSize.{0, 0} A]
    {F₁ G₁ F₂ G₂ : J ⥤ A} {f : F₁ ⟶ G₁} {g : F₂ ⟶ G₂}
    (ret : RetractArrow f g) (j : J) :
    RetractArrow (relativeLatchingMap f R j) (relativeLatchingMap g R j) where
  i := Arrow.homMk
    (pushout.map _ _ _ _ (ret.i.left.app j)
      (rightSieveColimitMap ret.i.right (R.latchingObjects j))
      (rightSieveColimitMap ret.i.left (R.latchingObjects j))
      (latchingSquare ret.i.left R j)
      (by
        rw [rightSieveColimitMap_comp, rightSieveColimitMap_comp]
        exact congrArg (fun τ ↦ rightSieveColimitMap τ (R.latchingObjects j)) ret.i.w.symm))
    (ret.i.right.app j)
    (by
      apply pushout.hom_ext
      · simp only [Arrow.mk_hom, relativeLatchingMap, pushout.map, pushout.inl_desc_assoc,
          pushout.inl_desc, Category.assoc]
        exact NatTrans.congr_app ret.i.w j
      · simp only [Arrow.mk_hom, relativeLatchingMap, pushout.map, pushout.inr_desc_assoc,
          pushout.inr_desc, Category.assoc]
        exact (latchingSquare ret.i.right R j).symm)
  r := Arrow.homMk
    (pushout.map _ _ _ _ (ret.r.left.app j)
      (rightSieveColimitMap ret.r.right (R.latchingObjects j))
      (rightSieveColimitMap ret.r.left (R.latchingObjects j))
      (latchingSquare ret.r.left R j)
      (by
        rw [rightSieveColimitMap_comp, rightSieveColimitMap_comp]
        exact congrArg (fun τ ↦ rightSieveColimitMap τ (R.latchingObjects j)) ret.r.w.symm))
    (ret.r.right.app j)
    (by
      apply pushout.hom_ext
      · simp only [Arrow.mk_hom, relativeLatchingMap, pushout.map, pushout.inl_desc_assoc,
          pushout.inl_desc, Category.assoc]
        exact NatTrans.congr_app ret.r.w j
      · simp only [Arrow.mk_hom, relativeLatchingMap, pushout.map, pushout.inr_desc_assoc,
          pushout.inr_desc, Category.assoc]
        exact (latchingSquare ret.r.right R j).symm)
  retract := by
    ext
    · apply pushout.hom_ext
      · simp only [Arrow.comp_left, Arrow.homMk_left, Arrow.id_left, Arrow.mk_left, Arrow.mk_right,
          pushout.map, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, Category.comp_id]
        have h : ret.i.left.app j ≫ ret.r.left.app j = 𝟙 (F₁.obj j) :=
          NatTrans.congr_app (congrArg CommaMorphism.left ret.retract) j
        rw [← Category.assoc, h, Category.id_comp]
      · simp only [Arrow.comp_left, Arrow.homMk_left, Arrow.id_left, Arrow.mk_left, Arrow.mk_right,
          pushout.map, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, Category.comp_id]
        rw [← Category.assoc, rightSieveColimitMap_comp]
        have h : ret.i.right ≫ ret.r.right = 𝟙 G₁ := congrArg CommaMorphism.right ret.retract
        rw [h, rightSieveColimitMap_id, Category.id_comp]
    · exact NatTrans.congr_app (congrArg CommaMorphism.right ret.retract) j

/-- A retract of natural transformations induces a retract of their relative matching maps. -/
def retractArrow_relativeMatchingMap [HasLimitsOfSize.{0, 0} A]
    {F₁ G₁ F₂ G₂ : J ⥤ A} {f : F₁ ⟶ G₁} {g : F₂ ⟶ G₂}
    (ret : RetractArrow f g) (j : J) :
    RetractArrow (relativeMatchingMap R f j) (relativeMatchingMap R g j) where
  i := Arrow.homMk (ret.i.left.app j)
    (pullback.map _ _ _ _ (ret.i.right.app j)
      (matchingLimitMap R ret.i.left j) (matchingLimitMap R ret.i.right j)
      (matchingSquare R ret.i.right j).symm
      (by
        rw [matchingLimitMap_comp, matchingLimitMap_comp]
        exact congrArg (fun τ ↦ matchingLimitMap R τ j) ret.i.w.symm))
    (by
      apply pullback.hom_ext
      · simp only [Arrow.mk_hom, Category.assoc, pullback.map, pullback.lift_fst,
          relativeMatchingMap_fst, relativeMatchingMap_fst_assoc]
        exact NatTrans.congr_app ret.i.w j
      · simp only [Arrow.mk_hom, Category.assoc, pullback.map, pullback.lift_snd,
          relativeMatchingMap_snd, relativeMatchingMap_snd_assoc]
        exact matchingSquare R ret.i.left j)
  r := Arrow.homMk (ret.r.left.app j)
    (pullback.map _ _ _ _ (ret.r.right.app j)
      (matchingLimitMap R ret.r.left j) (matchingLimitMap R ret.r.right j)
      (matchingSquare R ret.r.right j).symm
      (by
        rw [matchingLimitMap_comp, matchingLimitMap_comp]
        exact congrArg (fun τ ↦ matchingLimitMap R τ j) ret.r.w.symm))
    (by
      apply pullback.hom_ext
      · simp only [Arrow.mk_hom, Category.assoc, pullback.map, pullback.lift_fst,
          relativeMatchingMap_fst, relativeMatchingMap_fst_assoc]
        exact NatTrans.congr_app ret.r.w j
      · simp only [Arrow.mk_hom, Category.assoc, pullback.map, pullback.lift_snd,
          relativeMatchingMap_snd, relativeMatchingMap_snd_assoc]
        exact matchingSquare R ret.r.left j)
  retract := by
    ext
    · exact NatTrans.congr_app (congrArg CommaMorphism.left ret.retract) j
    · apply pullback.hom_ext
      · simp only [Arrow.comp_right, Arrow.homMk_right, Arrow.id_right, Arrow.mk_left, Arrow.mk_right,
          pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
        have h : ret.i.right.app j ≫ ret.r.right.app j = 𝟙 (G₁.obj j) :=
          NatTrans.congr_app (congrArg CommaMorphism.right ret.retract) j
        rw [h, Category.comp_id]
      · simp only [Arrow.comp_right, Arrow.homMk_right, Arrow.id_right, Arrow.mk_left, Arrow.mk_right,
          pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
        rw [matchingLimitMap_comp]
        have h : ret.i.left ≫ ret.r.left = 𝟙 F₁ := congrArg CommaMorphism.left ret.retract
        rw [h, matchingLimitMap_id, Category.comp_id]

end Retracts

section StageGlobalComparison

variable {R}

private def colimitIsoOfEq {K : Type*} [Category* K] {D₁ D₂ : K ⥤ A} (h : D₁ = D₂)
    [HasColimit D₁] [HasColimit D₂] : colimit D₁ ≅ colimit D₂ := by
  subst h; exact Iso.refl _

private theorem colimitIsoOfEq_ι {K : Type*} [Category* K] {D₁ D₂ : K ⥤ A} (h : D₁ = D₂)
    [HasColimit D₁] [HasColimit D₂] (k : K) :
    colimit.ι D₁ k ≫ (colimitIsoOfEq h).hom =
      eqToHom (congrArg (fun D ↦ D.obj k) h) ≫ colimit.ι D₂ k := by
  subst h; simp [colimitIsoOfEq]

private def limitIsoOfEq {K : Type*} [Category* K] {D₁ D₂ : K ⥤ A} (h : D₁ = D₂)
    [HasLimit D₁] [HasLimit D₂] : limit D₁ ≅ limit D₂ := by
  subst h; exact Iso.refl _

private theorem limitIsoOfEq_inv_π {K : Type*} [Category* K] {D₁ D₂ : K ⥤ A} (h : D₁ = D₂)
    [HasLimit D₁] [HasLimit D₂] (k : K) :
    (limitIsoOfEq h).inv ≫ limit.π D₁ k =
      limit.π D₂ k ≫ eqToHom (congrArg (fun D ↦ D.obj k) h.symm) := by
  subst h; simp [limitIsoOfEq]

private def latchingColimitMapIso {P : ObjectProperty J} {j : J}
    {X Y : P.FullSubcategory ⥤ A} (e : X ≅ Y)
    [HasColimit (R.latchingDiagram (j := j) X)] [HasColimit (R.latchingDiagram (j := j) Y)] :
    colimit (R.latchingDiagram (j := j) X) ≅ colimit (R.latchingDiagram (j := j) Y) where
  hom := R.latchingColimitMap e.hom
  inv := R.latchingColimitMap e.inv
  hom_inv_id := by rw [← R.latchingColimitMap_comp, e.hom_inv_id, R.latchingColimitMap_id]
  inv_hom_id := by rw [← R.latchingColimitMap_comp, e.inv_hom_id, R.latchingColimitMap_id]

private def matchingLimitMapIso {P : ObjectProperty J} {j : J}
    {X Y : P.FullSubcategory ⥤ A} (e : X ≅ Y)
    [HasLimit (R.stageMatchingDiagram (j := j) X)] [HasLimit (R.stageMatchingDiagram (j := j) Y)] :
    limit (R.stageMatchingDiagram (j := j) X) ≅ limit (R.stageMatchingDiagram (j := j) Y) where
  hom := R.matchingLimitMap e.hom
  inv := R.matchingLimitMap e.inv
  hom_inv_id := by rw [← R.matchingLimitMap_comp, e.hom_inv_id, R.matchingLimitMap_id]
  inv_hom_id := by rw [← R.matchingLimitMap_comp, e.inv_hom_id, R.matchingLimitMap_id]

private def globalLatchingIsoStage [HasColimitsOfSize.{0, 0} A] (N : NatReedy J R)
    (F : J ⥤ A) (n : ℕ) :
    colimit (rightSieveDiagram F (R.latchingObjects (stageObj N n))) ≅
      colimit (R.latchingDiagram (j := stageObj N n)
        (earlierToEnlargedStage (stageProp N n) (stageObj N n) ⋙
          (enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ F)) :=
  colimitIsoOfEq (R.notationLatchingDiagram_restrict (stageExtension N n).toFiltrationStage F).symm ≪≫
    R.notationLatchingIso (stageExtension N n).toFiltrationStage ((stageProp N n).ι ⋙ F)

private theorem globalLatchingIsoStage_ι [HasColimitsOfSize.{0, 0} A] (N : NatReedy J R)
    (F : J ⥤ A) (n : ℕ) (a : (R.latchingObjects (stageObj N n)).FullSubcategory) :
    colimit.ι (rightSieveDiagram F (R.latchingObjects (stageObj N n))) a ≫
      (globalLatchingIsoStage N F n).hom =
      colimit.ι (R.latchingDiagram (j := stageObj N n)
          (earlierToEnlargedStage (stageProp N n) (stageObj N n) ⋙
            (enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ F))
        ((R.latchingObjectsEquivStageLatchingIndex (stageExtension N n).toFiltrationStage).functor.obj a) := by
  let h := (stageExtension N n).toFiltrationStage
  unfold globalLatchingIsoStage
  rw [Iso.trans_hom, ← Category.assoc, colimitIsoOfEq_ι]
  have heq : eqToHom (congrArg (fun D : (R.latchingObjects (stageObj N n)).FullSubcategory ⥤ A ↦ D.obj a)
      (R.notationLatchingDiagram_restrict h F).symm) = 𝟙 _ := rfl
  rw [heq, Category.id_comp]
  exact R.notationLatchingIso_ι h ((stageProp N n).ι ⋙ F) a

private theorem globalLatchingIsoStage_incoming [HasColimitsOfSize.{0, 0} A] (N : NatReedy J R)
    (F : J ⥤ A) (n : ℕ) :
    (globalLatchingIsoStage N F n).hom ≫
      R.stageIncoming ((enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ F) =
      latchingMap F R (stageObj N n) := by
  apply colimit.hom_ext
  intro a
  rw [← Category.assoc, globalLatchingIsoStage_ι]
  exact (R.stageIncoming_ι ((enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ F)
    ((R.latchingObjectsEquivStageLatchingIndex (stageExtension N n).toFiltrationStage).functor.obj a)).trans
    (latchingMap_ι F R (stageObj N n) a).symm

private theorem globalLatchingIsoStage_natural [HasColimitsOfSize.{0, 0} A] (N : NatReedy J R)
    {F G : J ⥤ A} (f : F ⟶ G) (n : ℕ) :
    rightSieveColimitMap f (R.latchingObjects (stageObj N n)) ≫ (globalLatchingIsoStage N G n).hom =
      (globalLatchingIsoStage N F n).hom ≫
        R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage (stageProp N n) (stageObj N n))
          (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι f)) := by
  apply colimit.hom_ext
  intro a
  rw [rightSieveColimitMap_ι_assoc, Category.assoc, globalLatchingIsoStage_ι, ← Category.assoc,
    globalLatchingIsoStage_ι]
  exact (R.latchingColimitMap_ι (P := stageProp N n) (j := stageObj N n)
    (Functor.whiskerLeft (earlierToEnlargedStage (stageProp N n) (stageObj N n))
      (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι f))
    ((R.latchingObjectsEquivStageLatchingIndex (stageExtension N n).toFiltrationStage).functor.obj a)).symm

/-- Identification of the global relative latching map at `stageObj N n` with the stage relative
latching map on `enlargedStageProperty (stageProp N n) (stageObj N n)`. -/
private def globalVsStageRelativeLatchingIso [HasColimitsOfSize.{0, 0} A] (N : NatReedy J R)
    {F G : J ⥤ A} (f : F ⟶ G) (n : ℕ) :
    Arrow.mk (relativeLatchingMap f R (stageObj N n)) ≅
      Arrow.mk (R.stageRelativeLatchingMap (P := stageProp N n) (j := stageObj N n)
        (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι f)) := by
  let P := stageProp N n
  let j := stageObj N n
  let eF := globalLatchingIsoStage N F n
  let eG := globalLatchingIsoStage N G n
  let domIso : pushout (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j)) ≅
      pushout (R.stageIncoming ((enlargedStageProperty P j).ι ⋙ F))
        (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j)
          (Functor.whiskerLeft (enlargedStageProperty P j).ι f))) :=
    asIso (pushout.map _ _ _ _ (𝟙 _) eG.hom eF.hom
      (by rw [Category.comp_id]; exact (globalLatchingIsoStage_incoming N F n).symm)
      (globalLatchingIsoStage_natural N f n))
  refine Arrow.isoMk domIso (Iso.refl _) ?_
  apply pushout.hom_ext
  · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.refl_hom, Category.comp_id,
      domIso, asIso_hom, pushout.map, relativeLatchingMap, pushout.inl_desc_assoc,
      pushout.inl_desc, Category.id_comp]
    exact R.stageRelativeLatchingMap_inl (P := P) (j := j)
      (Functor.whiskerLeft (enlargedStageProperty P j).ι f)
  · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.refl_hom, Category.comp_id,
      domIso, asIso_hom, pushout.map, relativeLatchingMap, pushout.inr_desc_assoc,
      pushout.inr_desc, Category.assoc]
    rw [R.stageRelativeLatchingMap_inr]
    exact globalLatchingIsoStage_incoming N G n

private def globalMatchingIsoStage [HasLimitsOfSize.{0, 0} A] (N : NatReedy J R)
    (F : J ⥤ A) (n : ℕ) :
    R.matchingObject F (stageObj N n) ≅
      limit (R.stageMatchingDiagram (j := stageObj N n)
        (earlierToEnlargedStage (stageProp N n) (stageObj N n) ⋙
          (enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ F)) :=
  limitIsoOfEq (R.notationMatchingDiagram_restrict (stageExtension N n).toFiltrationStage F).symm ≪≫
    R.notationMatchingIso (stageExtension N n).toFiltrationStage ((stageProp N n).ι ⋙ F)

private theorem globalMatchingIsoStage_inv_π [HasLimitsOfSize.{0, 0} A] (N : NatReedy J R)
    (F : J ⥤ A) (n : ℕ) (a : R.MatchingIndex (stageObj N n)) :
    (globalMatchingIsoStage N F n).inv ≫ limit.π (R.matchingDiagram F (stageObj N n)) a =
      limit.π (R.stageMatchingDiagram (j := stageObj N n)
          (earlierToEnlargedStage (stageProp N n) (stageObj N n) ⋙
            (enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ F))
        ((R.matchingIndexEquivStageMatchingIndex (stageExtension N n).toFiltrationStage).functor.obj a) := by
  let h := (stageExtension N n).toFiltrationStage
  unfold globalMatchingIsoStage
  rw [Iso.trans_inv, Category.assoc, limitIsoOfEq_inv_π]
  have heq : eqToHom (congrArg (fun D : R.MatchingIndex (stageObj N n) ⥤ A ↦ D.obj a)
      (R.notationMatchingDiagram_restrict h F).symm.symm) = 𝟙 _ := rfl
  rw [heq, Category.comp_id]
  exact R.notationMatchingIso_inv_π h ((stageProp N n).ι ⋙ F) a

private theorem globalMatchingIsoStage_outgoing [HasLimitsOfSize.{0, 0} A] (N : NatReedy J R)
    (F : J ⥤ A) (n : ℕ) :
    R.matchingMap F (stageObj N n) ≫ (globalMatchingIsoStage N F n).hom =
      R.stageOutgoing ((enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ F) := by
  apply (cancel_mono (globalMatchingIsoStage N F n).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro a
  rw [R.matchingMap_π, Category.assoc, globalMatchingIsoStage_inv_π]
  exact (R.stageOutgoing_π ((enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ F)
    ((R.matchingIndexEquivStageMatchingIndex (stageExtension N n).toFiltrationStage).functor.obj a)).symm

private theorem globalMatchingIsoStage_natural [HasLimitsOfSize.{0, 0} A] (N : NatReedy J R)
    {F G : J ⥤ A} (f : F ⟶ G) (n : ℕ) :
    matchingLimitMap R f (stageObj N n) ≫ (globalMatchingIsoStage N G n).hom =
      (globalMatchingIsoStage N F n).hom ≫
        R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage (stageProp N n) (stageObj N n))
          (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι f)) := by
  apply (cancel_mono (globalMatchingIsoStage N G n).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro a
  rw [matchingLimitMap_π, Category.assoc, Category.assoc, globalMatchingIsoStage_inv_π]
  have h1 := R.matchingLimitMap_π
    (Functor.whiskerLeft (earlierToEnlargedStage (stageProp N n) (stageObj N n))
      (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι f))
    ((R.matchingIndexEquivStageMatchingIndex (stageExtension N n).toFiltrationStage).functor.obj a)
  rw [h1, ← Category.assoc, ← globalMatchingIsoStage_inv_π, Iso.hom_inv_id_assoc]
  rfl

/-- Identification of the global relative matching map at `stageObj N n` with the stage relative
matching map on `enlargedStageProperty (stageProp N n) (stageObj N n)`. -/
private def globalVsStageRelativeMatchingIso [HasLimitsOfSize.{0, 0} A] (N : NatReedy J R)
    {F G : J ⥤ A} (f : F ⟶ G) (n : ℕ) :
    Arrow.mk (relativeMatchingMap R f (stageObj N n)) ≅
      Arrow.mk (R.stageRelativeMatchingMap (P := stageProp N n) (j := stageObj N n)
        (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι f)) := by
  let P := stageProp N n
  let j := stageObj N n
  let eF := globalMatchingIsoStage N F n
  let eG := globalMatchingIsoStage N G n
  let codIso : pullback (R.matchingMap G j) (matchingLimitMap R f j) ≅
      pullback (R.stageOutgoing ((enlargedStageProperty P j).ι ⋙ G))
        (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j)
          (Functor.whiskerLeft (enlargedStageProperty P j).ι f))) :=
    asIso (pullback.map _ _ _ _ (𝟙 _) eF.hom eG.hom
      (by rw [Category.id_comp]; exact globalMatchingIsoStage_outgoing N G n)
      (globalMatchingIsoStage_natural N f n))
  refine Arrow.isoMk (Iso.refl _) codIso ?_
  apply pullback.hom_ext
  · dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.refl_hom, codIso, asIso_hom, P, j]
    rw [Category.id_comp, Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id,
      R.stageRelativeMatchingMap_fst]
    exact (relativeMatchingMap_fst R f (stageObj N n)).symm
  · dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.refl_hom, codIso, asIso_hom, P, j]
    rw [Category.id_comp, Category.assoc, pullback.map, pullback.lift_snd,
      R.stageRelativeMatchingMap_snd, relativeMatchingMap_snd_assoc]
    exact (globalMatchingIsoStage_outgoing N F n).symm

end StageGlobalComparison

section LiftingAndFactorization

variable {R}

/-- Global Reedy lifting theorem for an `ℕ`-graded Reedy category: if every relative latching map
of `f` lifts against the corresponding relative matching map of `g`, then `f` lifts against `g`. -/
theorem hasLiftingProperty_of_relativeLatching_relativeMatching (N : NatReedy J R)
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    {F G X Y : J ⥤ A} (f : F ⟶ G) (g : X ⟶ Y)
    (hlift : ∀ j : J, HasLiftingProperty (relativeLatchingMap f R j) (relativeMatchingMap R g j)) :
    HasLiftingProperty f g := by
  refine ⟨fun {top bottom} sq ↦ ?_⟩
  let PartialLift (n : ℕ) :=
    { l : (stageProp N n).ι ⋙ G ⟶ (stageProp N n).ι ⋙ X //
      Functor.whiskerLeft (stageProp N n).ι f ≫ l = Functor.whiskerLeft (stageProp N n).ι top ∧
      l ≫ Functor.whiskerLeft (stageProp N n).ι g = Functor.whiskerLeft (stageProp N n).ι bottom }
  let step : ∀ (n : ℕ) (p : PartialLift n),
      { l' : PartialLift (n + 1) // Functor.whiskerLeft (stageIncl N (Nat.le_succ n)) l'.1 = p.1 } :=
    fun n ⟨l, hltop, hlbot⟩ ↦ by
      let h := stageExtension N n
      let f' := Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι f
      let g' := Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι g
      let top' := Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι top
      let bot' := Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι bottom
      have hsq' : top' ≫ g' = f' ≫ bot' := by
        ext x; exact NatTrans.congr_app sq.w x.obj
      have hstageLift : HasLiftingProperty
          (R.stageRelativeLatchingMap (P := stageProp N n) (j := stageObj N n) f')
          (R.stageRelativeMatchingMap (P := stageProp N n) (j := stageObj N n) g') := by
        have h1 := (HasLiftingProperty.iff_of_arrow_iso_left
          (globalVsStageRelativeLatchingIso N f n) _).1 (hlift (stageObj N n))
        exact (HasLiftingProperty.iff_of_arrow_iso_right _
          (globalVsStageRelativeMatchingIso N g n)).1 h1
      let d : (R.stageLiftSquare (P := stageProp N n) (j := stageObj N n)
          f' g' top' bot' hsq' l hltop hlbot).LiftStruct :=
        Nonempty.some (hstageLift.sq_hasLift _).exists_lift
      let extL := (R.stageLiftEquiv h f' g' top' bot' hsq' l hltop hlbot).symm d
      let lSucc : (stageProp N (n + 1)).ι ⋙ G ⟶ (stageProp N (n + 1)).ι ⋙ X :=
        Functor.whiskerLeft (enlargedStageEquivSucc N n).inverse extL.1
      refine ⟨⟨lSucc, ?_, ?_⟩, ?_⟩
      · ext x; exact NatTrans.congr_app extL.2.2.1 ((enlargedStageEquivSucc N n).inverse.obj x)
      · ext x; exact NatTrans.congr_app extL.2.2.2 ((enlargedStageEquivSucc N n).inverse.obj x)
      · ext x; exact NatTrans.congr_app extL.2.1 x
  let seq : ∀ n : ℕ, PartialLift n := Nat.rec
    ⟨{ app x := False.elim (Nat.not_lt_zero _ x.property)
       naturality x := False.elim (Nat.not_lt_zero _ x.property) },
      by ext x; exact False.elim (Nat.not_lt_zero _ x.property),
      by ext x; exact False.elim (Nat.not_lt_zero _ x.property)⟩
    (fun n prev ↦ (step n prev).1)
  have seq_compat : ∀ {m n : ℕ} (hmn : m ≤ n) (x : (stageProp N m).FullSubcategory),
      (seq n).1.app ((stageIncl N hmn).obj x) = (seq m).1.app x := by
    intro m n hmn
    induction hmn with
    | refl => intro x; rfl
    | @step k hmk ih =>
      intro x
      have hs := NatTrans.congr_app (step k (seq k)).2 ((stageIncl N hmk).obj x)
      exact hs.trans (ih x)
  let lift : G ⟶ X :=
    { app j := (seq (N.deg j + 1)).1.app ⟨j, Nat.lt_succ_self _⟩
      naturality {j₁ j₂} u := by
        let m := max (N.deg j₁) (N.deg j₂) + 1
        have h1 : N.deg j₁ + 1 ≤ m := Nat.succ_le_succ (le_max_left _ _)
        have h2 : N.deg j₂ + 1 ≤ m := Nat.succ_le_succ (le_max_right _ _)
        have hn := (seq m).1.naturality
          (X := (stageIncl N h1).obj ⟨j₁, Nat.lt_succ_self _⟩)
          (Y := (stageIncl N h2).obj ⟨j₂, Nat.lt_succ_self _⟩)
          (ObjectProperty.homMk u)
        rw [seq_compat h1 ⟨j₁, Nat.lt_succ_self _⟩, seq_compat h2 ⟨j₂, Nat.lt_succ_self _⟩] at hn
        exact hn }
  refine CommSq.HasLift.mk' ⟨lift, ?_, ?_⟩
  · ext j
    exact NatTrans.congr_app (seq (N.deg j + 1)).2.1 ⟨j, Nat.lt_succ_self _⟩
  · ext j
    exact NatTrans.congr_app (seq (N.deg j + 1)).2.2 ⟨j, Nat.lt_succ_self _⟩

/-! ### Modular stage factorization and gluing -/

private structure StageFacData (N : NatReedy J R) {X Z : J ⥤ A} (f : X ⟶ Z) (n : ℕ) where
  Y : (stageProp N n).FullSubcategory ⥤ A
  f₁ : (stageProp N n).ι ⋙ X ⟶ Y
  f₂ : Y ⟶ (stageProp N n).ι ⋙ Z
  comp : f₁ ≫ f₂ = Functor.whiskerLeft (stageProp N n).ι f

private def stageFacEmpty (N : NatReedy J R) {X Z : J ⥤ A} (f : X ⟶ Z) : StageFacData N f 0 where
  Y :=
    { obj x := False.elim (Nat.not_lt_zero _ x.property)
      map {x} := False.elim (Nat.not_lt_zero _ x.property)
      map_id x := False.elim (Nat.not_lt_zero _ x.property)
      map_comp {x} := False.elim (Nat.not_lt_zero _ x.property) }
  f₁ :=
    { app x := False.elim (Nat.not_lt_zero _ x.property)
      naturality x := False.elim (Nat.not_lt_zero _ x.property) }
  f₂ :=
    { app x := False.elim (Nat.not_lt_zero _ x.property)
      naturality x := False.elim (Nat.not_lt_zero _ x.property) }
  comp := by ext x; exact False.elim (Nat.not_lt_zero _ x.property)

private structure StageFacStep (N : NatReedy J R) [HasLimitsOfSize.{0, 0} A]
    [HasColimitsOfSize.{0, 0} A] (L M : MorphismProperty A)
    {X Z : J ⥤ A} {f : X ⟶ Z} {n : ℕ} (S : StageFacData N f n) where
  next : StageFacData N f (n + 1)
  hY : stageIncl N (Nat.le_succ n) ⋙ next.Y = S.Y
  hf₁ : Functor.whiskerLeft (stageIncl N (Nat.le_succ n)) next.f₁ = S.f₁ ≫ eqToHom hY.symm
  hf₂ : Functor.whiskerLeft (stageIncl N (Nat.le_succ n)) next.f₂ = eqToHom hY ≫ S.f₂
  hL : L (R.stageRelativeLatchingMap (P := stageProp N n) (j := stageObj N n)
    (Functor.whiskerLeft (enlargedStageEquivSucc N n).functor next.f₁))
  hM : M (R.stageRelativeMatchingMap (P := stageProp N n) (j := stageObj N n)
    (Functor.whiskerLeft (enlargedStageEquivSucc N n).functor next.f₂))

private theorem lmf_incoming_eq {P : ObjectProperty J} {j : J}
    {Y₀ : P.FullSubcategory ⥤ A}
    [HasColimit (R.latchingDiagram (j := j) Y₀)] [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    {T₁ T₂ : R.LatchingMatchingFactorization (j := j) Y₀} (h : T₁ = T₂) :
    T₁.incoming ≫ eqToHom (congrArg LatchingMatchingFactorization.obj h) = T₂.incoming := by
  subst h; simp

private theorem lmf_outgoing_eq {P : ObjectProperty J} {j : J}
    {Y₀ : P.FullSubcategory ⥤ A}
    [HasColimit (R.latchingDiagram (j := j) Y₀)] [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    {T₁ T₂ : R.LatchingMatchingFactorization (j := j) Y₀} (h : T₁ = T₂) :
    eqToHom (congrArg LatchingMatchingFactorization.obj h).symm ≫ T₁.outgoing = T₂.outgoing := by
  subst h; simp

/-- Transparent one-stage factorization step built directly from
`R.enlargedStageFunctorEquivLatchingMatching` and `R.stageNatTransEquiv`. -/
private def mkStageFacStep (N : NatReedy J R) [HasLimitsOfSize.{0, 0} A]
    [HasColimitsOfSize.{0, 0} A] (L M : MorphismProperty A) [L.RespectsIso] [M.RespectsIso]
    [L.HasFactorization M] {X Z : J ⥤ A} {f : X ⟶ Z} (n : ℕ) (S : StageFacData N f n) :
    StageFacStep N L M S := by
  let P := stageProp N n
  let j := stageObj N n
  let h := stageExtension N n
  let X' := (enlargedStageProperty P j).ι ⋙ X
  let Z' := (enlargedStageProperty P j).ι ⋙ Z
  let f' : X' ⟶ Z' := Functor.whiskerLeft _ f
  let map := R.stageFactorizationMap (P := P) (j := j) f' S.f₁ S.f₂ S.comp
  let d := MorphismProperty.factorizationData L M map
  let T : R.LatchingMatchingFactorization (j := j) S.Y :=
    { obj := d.Z
      incoming := pushout.inr (R.stageIncoming X') (R.latchingColimitMap S.f₁) ≫ d.i
      outgoing := d.p ≫ pullback.snd (R.stageOutgoing Z') (R.matchingLimitMap S.f₂)
      fac := by
        rw [Category.assoc, ← Category.assoc d.i, d.fac]
        exact R.stageFactorizationMap_inr_snd f' S.f₁ S.f₂ S.comp }
  let midPair := (R.enlargedStageFunctorEquivLatchingMatching h S.Y).symm T
  let mid : (enlargedStageProperty P j).FullSubcategory ⥤ A := midPair.1
  have hmid : earlierToEnlargedStage P j ⋙ mid = S.Y := midPair.2
  have hExt : R.enlargedStageExtraction S.Y midPair = T := by
    rw [R.enlargedStageExtraction_eq_equiv h S.Y midPair]
    exact (R.enlargedStageFunctorEquivLatchingMatching h S.Y).apply_symm_apply T
  have hObj : d.Z = mid.obj ⟨j, Or.inr rfl⟩ :=
    (congrArg LatchingMatchingFactorization.obj hExt.symm).trans
      (R.enlargedStageExtraction_obj S.Y midPair)
  have hInc : R.latchingColimitMap (eqToHom hmid.symm) ≫ R.stageIncoming mid =
      T.incoming ≫ eqToHom hObj := by
    have h1 := R.stageIncoming_eqToHom hmid
    have h2 := lmf_incoming_eq hExt.symm
    rw [h1, ← h2, Category.assoc, eqToHom_trans]
  have hOut : R.stageOutgoing mid ≫ R.matchingLimitMap (eqToHom hmid) =
      eqToHom hObj.symm ≫ T.outgoing := by
    have h1 := R.stageOutgoing_eqToHom hmid
    have h2 := lmf_outgoing_eq hExt.symm
    rw [h1, ← h2, ← Category.assoc, eqToHom_trans]
  have hOut' : eqToHom hObj ≫ R.stageOutgoing mid =
      T.outgoing ≫ R.matchingLimitMap (eqToHom hmid.symm) := by
    calc eqToHom hObj ≫ R.stageOutgoing mid
        = eqToHom hObj ≫ (R.stageOutgoing mid ≫ R.matchingLimitMap (eqToHom hmid)) ≫
            R.matchingLimitMap (eqToHom hmid.symm) := by
          rw [Category.assoc (R.stageOutgoing mid), ← R.matchingLimitMap_comp, eqToHom_trans,
            eqToHom_refl, R.matchingLimitMap_id, Category.comp_id]
      _ = T.outgoing ≫ R.matchingLimitMap (eqToHom hmid.symm) := by
          rw [hOut, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp]
  have hInc' : R.stageIncoming mid ≫ eqToHom hObj.symm =
      R.latchingColimitMap (eqToHom hmid) ≫ T.incoming := by
    calc R.stageIncoming mid ≫ eqToHom hObj.symm
        = (R.latchingColimitMap (eqToHom hmid) ≫ R.latchingColimitMap (eqToHom hmid.symm) ≫
            R.stageIncoming mid) ≫ eqToHom hObj.symm := by
          rw [← Category.assoc (R.latchingColimitMap (eqToHom hmid)), ← R.latchingColimitMap_comp,
            eqToHom_trans, eqToHom_refl, R.latchingColimitMap_id, Category.id_comp]
      _ = R.latchingColimitMap (eqToHom hmid) ≫ T.incoming := by
          rw [hInc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- Build `g₁ : X' ⟶ mid` via `stageNatTransEquiv`.
  let m₁ : R.StageMorphismData (P := P) (j := j) (S.f₁ ≫ eqToHom hmid.symm) :=
    { app := pushout.inl (R.stageIncoming X') (R.latchingColimitMap S.f₁) ≫ d.i ≫ eqToHom hObj
      comm_latching := by
        rw [R.latchingColimitMap_comp, Category.assoc, hInc, ← Category.assoc, ← Category.assoc,
          pushout.condition]
        dsimp only [T]
        simp only [Category.assoc]
      comm_matching := by
        rw [Category.assoc, Category.assoc, hOut', R.matchingLimitMap_comp, ← Category.assoc d.i]
        dsimp only [T]
        rw [← Category.assoc d.i, d.fac]
        have hfac := R.stageFactorizationMap_inl_snd f' S.f₁ S.f₂ S.comp
        dsimp only [map]
        rw [← Category.assoc (pushout.inl _ _) (R.stageFactorizationMap _ _ _ _ ≫ pullback.snd _ _),
          hfac, Category.assoc] }
  let g₁Pair := (R.stageNatTransEquiv h X' mid (S.f₁ ≫ eqToHom hmid.symm)).symm m₁
  have hg₁_new : g₁Pair.1.app ⟨j, Or.inr rfl⟩ =
      pushout.inl (R.stageIncoming X') (R.latchingColimitMap S.f₁) ≫ d.i ≫ eqToHom hObj :=
    R.stageNatTransEquiv_symm_app_new h X' mid _ m₁
  -- Build `g₂ : mid ⟶ Z'` via `stageNatTransEquiv`.
  let sf₂ : S.Y ⟶ earlierToEnlargedStage P j ⋙ Z' := S.f₂
  let m₂ : R.StageMorphismData (P := P) (j := j) (eqToHom hmid ≫ sf₂) :=
    { app := eqToHom hObj.symm ≫ d.p ≫ pullback.fst (R.stageOutgoing Z') (R.matchingLimitMap S.f₂)
      comm_latching := by
        calc R.stageIncoming mid ≫ eqToHom hObj.symm ≫ d.p ≫
                pullback.fst (R.stageOutgoing Z') (R.matchingLimitMap S.f₂)
            = (R.stageIncoming mid ≫ eqToHom hObj.symm) ≫ d.p ≫
                pullback.fst (R.stageOutgoing Z') (R.matchingLimitMap S.f₂) := by
              rw [Category.assoc]
          _ = R.latchingColimitMap (eqToHom hmid) ≫
                pushout.inr (R.stageIncoming X') (R.latchingColimitMap S.f₁) ≫
                (d.i ≫ d.p) ≫ pullback.fst (R.stageOutgoing Z') (R.matchingLimitMap S.f₂) := by
              rw [hInc']; dsimp only [T]; simp only [Category.assoc]
          _ = R.latchingColimitMap (eqToHom hmid) ≫
                pushout.inr (R.stageIncoming X') (R.latchingColimitMap S.f₁) ≫
                map ≫ pullback.fst (R.stageOutgoing Z') (R.matchingLimitMap S.f₂) := by
              rw [d.fac]
          _ = R.latchingColimitMap (eqToHom hmid ≫ sf₂) ≫ R.stageIncoming Z' := by
              rw [R.latchingColimitMap_comp, Category.assoc]
              exact congrArg (R.latchingColimitMap (eqToHom hmid) ≫ ·)
                (R.stageFactorizationMap_inr_fst f' S.f₁ S.f₂ S.comp)
      comm_matching := by
        rw [R.matchingLimitMap_comp, ← Category.assoc (R.stageOutgoing mid), hOut]
        dsimp only [T, sf₂]
        simp only [Category.assoc, pullback.condition] }
  let g₂Pair := (R.stageNatTransEquiv h mid Z' (eqToHom hmid ≫ sf₂)).symm m₂
  have hg₂_new : g₂Pair.1.app ⟨j, Or.inr rfl⟩ =
      eqToHom hObj.symm ≫ d.p ≫ pullback.fst (R.stageOutgoing Z') (R.matchingLimitMap S.f₂) :=
    R.stageNatTransEquiv_symm_app_new h mid Z' _ m₂
  have hcomp : g₁Pair.1 ≫ g₂Pair.1 = f' := by
    ext x
    rcases x with ⟨xo, hx⟩
    rcases hx with hx | hxj
    · change g₁Pair.1.app ⟨xo, Or.inl hx⟩ ≫ g₂Pair.1.app ⟨xo, Or.inl hx⟩ = f'.app ⟨xo, Or.inl hx⟩
      rw [R.stageNatTransEquiv_symm_app_earlier h X' mid _ m₁ ⟨xo, hx⟩,
        R.stageNatTransEquiv_symm_app_earlier h mid Z' _ m₂ ⟨xo, hx⟩]
      have hfac := NatTrans.congr_app S.comp ⟨xo, hx⟩
      simpa [sf₂, X', Z', f', Category.assoc] using hfac
    · cases hxj
      change g₁Pair.1.app ⟨j, Or.inr rfl⟩ ≫ g₂Pair.1.app ⟨j, Or.inr rfl⟩ = f'.app ⟨j, Or.inr rfl⟩
      rw [hg₁_new, hg₂_new, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, ← Category.assoc d.i, d.fac]
      exact R.stageFactorizationMap_inl_fst f' S.f₁ S.f₂ S.comp
  -- Arrow iso `stageRelativeLatchingMap g₁Pair.1 ≅ d.i`.
  let eLat := latchingColimitMapIso (R := R) (j := j) (eqToIso hmid)
  let eDom : pushout (R.stageIncoming X')
      (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g₁Pair.1)) ≅
      pushout (R.stageIncoming X') (R.latchingColimitMap S.f₁) :=
    { hom := pushout.map _ _ _ _ (𝟙 _) eLat.hom (𝟙 _) (by simp) (by
        change R.latchingColimitMap _ ≫ R.latchingColimitMap (eqToHom hmid) =
          𝟙 _ ≫ R.latchingColimitMap S.f₁
        rw [Category.id_comp, ← R.latchingColimitMap_comp, g₁Pair.2, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id])
      inv := pushout.map _ _ _ _ (𝟙 _) eLat.inv (𝟙 _) (by simp) (by
        change R.latchingColimitMap S.f₁ ≫ R.latchingColimitMap (eqToHom hmid.symm) =
          𝟙 _ ≫ R.latchingColimitMap _
        rw [Category.id_comp, ← R.latchingColimitMap_comp, g₁Pair.2])
      hom_inv_id := by
        apply pushout.hom_ext
        · simp only [pushout.map, pushout.inl_desc_assoc, pushout.inl_desc,
            Category.id_comp, Category.comp_id]
        · simp only [pushout.map, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
            Category.comp_id]
          rw [← Category.assoc, eLat.hom_inv_id, Category.id_comp]
      inv_hom_id := by
        apply pushout.hom_ext
        · simp only [pushout.map, pushout.inl_desc_assoc, pushout.inl_desc,
            Category.id_comp, Category.comp_id]
        · simp only [pushout.map, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
            Category.comp_id]
          rw [← Category.assoc, eLat.inv_hom_id, Category.id_comp] }
  have hL : L (R.stageRelativeLatchingMap (P := P) (j := j) g₁Pair.1) := by
    refine (L.arrow_mk_iso_iff (Arrow.isoMk eDom (eqToIso hObj.symm) ?_)).2 d.hi
    apply pushout.hom_ext
    · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, eDom, pushout.map,
        pushout.inl_desc_assoc, Category.id_comp, R.stageRelativeLatchingMap_inl_assoc,
        eqToIso.hom, hg₁_new, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, eDom, pushout.map,
        pushout.inr_desc_assoc, R.stageRelativeLatchingMap_inr_assoc, eqToIso.hom]
      rw [Category.assoc]
      exact hInc'.symm
  -- Arrow iso `stageRelativeMatchingMap g₂Pair.1 ≅ d.p`.
  let eMat := matchingLimitMapIso (R := R) (j := j) (eqToIso hmid)
  let eCod : pullback (R.stageOutgoing Z')
      (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g₂Pair.1)) ≅
      pullback (R.stageOutgoing Z') (R.matchingLimitMap S.f₂) :=
    { hom := pullback.map _ _ _ _ (𝟙 _) eMat.hom (𝟙 _) (by simp) (by
        rw [Category.comp_id]
        change R.matchingLimitMap _ = R.matchingLimitMap (eqToHom hmid) ≫ R.matchingLimitMap S.f₂
        rw [← R.matchingLimitMap_comp, g₂Pair.2])
      inv := pullback.map _ _ _ _ (𝟙 _) eMat.inv (𝟙 _) (by simp) (by
        rw [Category.comp_id]
        change R.matchingLimitMap S.f₂ = R.matchingLimitMap (eqToHom hmid.symm) ≫ R.matchingLimitMap _
        rw [← R.matchingLimitMap_comp, g₂Pair.2, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [pullback.map, Category.assoc, pullback.lift_fst,
            Category.comp_id, Category.id_comp]
        · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.id_comp]
          rw [eMat.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp only [pullback.map, Category.assoc, pullback.lift_fst,
            Category.comp_id, Category.id_comp]
        · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.id_comp]
          rw [eMat.inv_hom_id, Category.comp_id] }
  have hM : M (R.stageRelativeMatchingMap (P := P) (j := j) g₂Pair.1) := by
    refine (M.arrow_mk_iso_iff (Arrow.isoMk (eqToIso hObj.symm) eCod ?_)).2 d.hp
    apply pullback.hom_ext
    · dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, eCod, eqToIso.hom]
      rw [Category.assoc, Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id,
        R.stageRelativeMatchingMap_fst, hg₂_new]
    · dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, eCod, eqToIso.hom]
      rw [Category.assoc, Category.assoc, pullback.map, pullback.lift_snd,
        R.stageRelativeMatchingMap_snd_assoc]
      exact hOut.symm
  exact
    { next :=
        { Y := (enlargedStageEquivSucc N n).inverse ⋙ mid
          f₁ := Functor.whiskerLeft (enlargedStageEquivSucc N n).inverse g₁Pair.1
          f₂ := Functor.whiskerLeft (enlargedStageEquivSucc N n).inverse g₂Pair.1
          comp := by ext x; exact NatTrans.congr_app hcomp ((enlargedStageEquivSucc N n).inverse.obj x) }
      hY := hmid
      hf₁ := g₁Pair.2
      hf₂ := g₂Pair.2
      hL := hL
      hM := hM }

private structure StageFacChain (N : NatReedy J R) {X Z : J ⥤ A} (f : X ⟶ Z) where
  stage : ∀ n : ℕ, StageFacData N f n
  hY : ∀ n : ℕ, stageIncl N (Nat.le_succ n) ⋙ (stage (n + 1)).Y = (stage n).Y
  hf₁ : ∀ n : ℕ, Functor.whiskerLeft (stageIncl N (Nat.le_succ n)) (stage (n + 1)).f₁ =
    (stage n).f₁ ≫ eqToHom (hY n).symm
  hf₂ : ∀ n : ℕ, Functor.whiskerLeft (stageIncl N (Nat.le_succ n)) (stage (n + 1)).f₂ =
    eqToHom (hY n) ≫ (stage n).f₂

private theorem stageFacChain_restrict_Y {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) {m n : ℕ} (hmn : m ≤ n) :
    stageIncl N hmn ⋙ (C.stage n).Y = (C.stage m).Y := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    rw [← stageIncl_comp N hmk (Nat.le_succ k), Functor.assoc, C.hY k, ih]

private theorem stageFacChain_restrict_f₁ {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) {m n : ℕ} (hmn : m ≤ n) :
    Functor.whiskerLeft (stageIncl N hmn) (C.stage n).f₁ =
      (C.stage m).f₁ ≫ eqToHom (stageFacChain_restrict_Y C hmn).symm := by
  induction hmn with
  | refl =>
    ext x
    change (C.stage m).f₁.app x = (C.stage m).f₁.app x ≫ 𝟙 _
    exact (Category.comp_id _).symm
  | @step k hmk ih =>
    ext x
    have hx := NatTrans.congr_app (C.hf₁ k) ((stageIncl N hmk).obj x)
    have hih := NatTrans.congr_app ih x
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at hx hih ⊢
    change (C.stage (k + 1)).f₁.app ((stageIncl N (Nat.le_succ k)).obj ((stageIncl N hmk).obj x)) =
      (C.stage m).f₁.app x ≫ eqToHom _
    rw [hx, hih, Category.assoc, eqToHom_trans]

private theorem stageFacChain_restrict_f₂ {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) {m n : ℕ} (hmn : m ≤ n) :
    Functor.whiskerLeft (stageIncl N hmn) (C.stage n).f₂ =
      eqToHom (stageFacChain_restrict_Y C hmn) ≫ (C.stage m).f₂ := by
  induction hmn with
  | refl =>
    ext x
    change (C.stage m).f₂.app x = 𝟙 _ ≫ (C.stage m).f₂.app x
    exact (Category.id_comp _).symm
  | @step k hmk ih =>
    ext x
    have hx := NatTrans.congr_app (C.hf₂ k) ((stageIncl N hmk).obj x)
    have hih := NatTrans.congr_app ih x
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at hx hih ⊢
    change (C.stage (k + 1)).f₂.app ((stageIncl N (Nat.le_succ k)).obj ((stageIncl N hmk).obj x)) =
      eqToHom _ ≫ (C.stage m).f₂.app x
    rw [hx, hih, ← Category.assoc, eqToHom_trans]

private theorem stageFacChain_obj_eq {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) {m n : ℕ} (hmn : m ≤ n) (x : (stageProp N m).FullSubcategory) :
    (C.stage n).Y.obj ((stageIncl N hmn).obj x) = (C.stage m).Y.obj x :=
  congrArg (fun F ↦ F.obj x) (stageFacChain_restrict_Y C hmn)

private theorem stageFacChain_map_compat {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) {m n : ℕ} (hmn : m ≤ n) {x y : (stageProp N m).FullSubcategory}
    (u : x ⟶ y) :
    eqToHom (stageFacChain_obj_eq C hmn x).symm ≫ (C.stage n).Y.map ((stageIncl N hmn).map u) ≫
      eqToHom (stageFacChain_obj_eq C hmn y) = (C.stage m).Y.map u := by
  have h := Functor.congr_hom (stageFacChain_restrict_Y C hmn).symm u
  simpa [Functor.comp_map] using h.symm

private def stageFacChain_glueY {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) : J ⥤ A where
  obj j := (C.stage (N.deg j + 1)).Y.obj ⟨j, Nat.lt_succ_self _⟩
  map {j₁ j₂} u :=
    let m := max (N.deg j₁) (N.deg j₂) + 1
    have h1 : N.deg j₁ + 1 ≤ m := Nat.succ_le_succ (le_max_left _ _)
    have h2 : N.deg j₂ + 1 ≤ m := Nat.succ_le_succ (le_max_right _ _)
    eqToHom (stageFacChain_obj_eq C h1 ⟨j₁, Nat.lt_succ_self _⟩).symm ≫
      (C.stage m).Y.map (X := (stageIncl N h1).obj ⟨j₁, Nat.lt_succ_self _⟩)
        (Y := (stageIncl N h2).obj ⟨j₂, Nat.lt_succ_self _⟩) (ObjectProperty.homMk u) ≫
      eqToHom (stageFacChain_obj_eq C h2 ⟨j₂, Nat.lt_succ_self _⟩)
  map_id j := by
    dsimp only
    have h1 : N.deg j + 1 ≤ max (N.deg j) (N.deg j) + 1 := Nat.succ_le_succ (le_max_left _ _)
    have hm := stageFacChain_map_compat C h1 (𝟙 (⟨j, Nat.lt_succ_self _⟩ : (stageProp N (N.deg j + 1)).FullSubcategory))
    exact hm.trans ((C.stage (N.deg j + 1)).Y.map_id _)
  map_comp {j₁ j₂ j₃} u v := by
    dsimp only
    let m₁₂ := max (N.deg j₁) (N.deg j₂) + 1
    let m₂₃ := max (N.deg j₂) (N.deg j₃) + 1
    let m₁₃ := max (N.deg j₁) (N.deg j₃) + 1
    let M := max (max (N.deg j₁) (N.deg j₂)) (N.deg j₃) + 1
    have h₁₂M : m₁₂ ≤ M := Nat.succ_le_succ (le_max_left _ _)
    have h₂₃M : m₂₃ ≤ M := Nat.succ_le_succ (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    have h₁₃M : m₁₃ ≤ M := Nat.succ_le_succ (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    have h1 : N.deg j₁ + 1 ≤ m₁₂ := Nat.succ_le_succ (le_max_left _ _)
    have h2 : N.deg j₂ + 1 ≤ m₁₂ := Nat.succ_le_succ (le_max_right _ _)
    have h2' : N.deg j₂ + 1 ≤ m₂₃ := Nat.succ_le_succ (le_max_left _ _)
    have h3 : N.deg j₃ + 1 ≤ m₂₃ := Nat.succ_le_succ (le_max_right _ _)
    have h1' : N.deg j₁ + 1 ≤ m₁₃ := Nat.succ_le_succ (le_max_left _ _)
    have h3' : N.deg j₃ + 1 ≤ m₁₃ := Nat.succ_le_succ (le_max_right _ _)
    have hu := stageFacChain_map_compat C h₁₂M
      (x := (stageIncl N h1).obj ⟨j₁, Nat.lt_succ_self _⟩)
      (y := (stageIncl N h2).obj ⟨j₂, Nat.lt_succ_self _⟩) (ObjectProperty.homMk u)
    have hv := stageFacChain_map_compat C h₂₃M
      (x := (stageIncl N h2').obj ⟨j₂, Nat.lt_succ_self _⟩)
      (y := (stageIncl N h3).obj ⟨j₃, Nat.lt_succ_self _⟩) (ObjectProperty.homMk v)
    have huv := stageFacChain_map_compat C h₁₃M
      (x := (stageIncl N h1').obj ⟨j₁, Nat.lt_succ_self _⟩)
      (y := (stageIncl N h3').obj ⟨j₃, Nat.lt_succ_self _⟩) (ObjectProperty.homMk (u ≫ v))
    have hcomp : (C.stage M).Y.map
        (X := (stageIncl N (h1'.trans h₁₃M)).obj ⟨j₁, Nat.lt_succ_self _⟩)
        (Y := (stageIncl N (h3'.trans h₁₃M)).obj ⟨j₃, Nat.lt_succ_self _⟩)
        (ObjectProperty.homMk (u ≫ v)) =
      (C.stage M).Y.map
        (X := (stageIncl N (h1.trans h₁₂M)).obj ⟨j₁, Nat.lt_succ_self _⟩)
        (Y := (stageIncl N (h2.trans h₁₂M)).obj ⟨j₂, Nat.lt_succ_self _⟩)
        (ObjectProperty.homMk u) ≫
      (C.stage M).Y.map
        (X := (stageIncl N (h2'.trans h₂₃M)).obj ⟨j₂, Nat.lt_succ_self _⟩)
        (Y := (stageIncl N (h3.trans h₂₃M)).obj ⟨j₃, Nat.lt_succ_self _⟩)
        (ObjectProperty.homMk v) :=
      (C.stage M).Y.map_comp
        (X := (stageIncl N (h1.trans h₁₂M)).obj ⟨j₁, Nat.lt_succ_self _⟩)
        (Y := (stageIncl N (h2.trans h₁₂M)).obj ⟨j₂, Nat.lt_succ_self _⟩)
        (Z := (stageIncl N (h3.trans h₂₃M)).obj ⟨j₃, Nat.lt_succ_self _⟩)
        (ObjectProperty.homMk u) (ObjectProperty.homMk v)
    rw [← hu, ← hv, ← huv]
    dsimp only [stageIncl, ObjectProperty.ιOfLE_map, ObjectProperty.homMk_hom]
    rw [hcomp]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private def stageFacChain_glueYRestrictIso {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) (n : ℕ) : (stageProp N n).ι ⋙ stageFacChain_glueY C ≅ (C.stage n).Y :=
  NatIso.ofComponents
    (fun x ↦ eqToIso (stageFacChain_obj_eq C (Nat.succ_le_of_lt x.property) ⟨x.obj, Nat.lt_succ_self _⟩).symm)
    (fun {x y} u ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map, eqToIso.hom, stageFacChain_glueY,
        ObjectProperty.ι_obj, ObjectProperty.ι_map]
      let m := max (N.deg x.obj) (N.deg y.obj) + 1
      have hm : m ≤ n := Nat.succ_le_of_lt (max_lt x.property y.property)
      have h1 : N.deg x.obj + 1 ≤ m := Nat.succ_le_succ (le_max_left _ _)
      have h2 : N.deg y.obj + 1 ≤ m := Nat.succ_le_succ (le_max_right _ _)
      have hcompat := stageFacChain_map_compat C hm
        (x := (stageIncl N h1).obj ⟨x.obj, Nat.lt_succ_self _⟩)
        (y := (stageIncl N h2).obj ⟨y.obj, Nat.lt_succ_self _⟩) (ObjectProperty.homMk u.hom)
      have hu : (stageIncl N hm).map
          (X := (stageIncl N h1).obj ⟨x.obj, Nat.lt_succ_self _⟩)
          (Y := (stageIncl N h2).obj ⟨y.obj, Nat.lt_succ_self _⟩) (ObjectProperty.homMk u.hom) = u :=
        rfl
      rw [hu] at hcompat
      change (eqToHom _ ≫ (C.stage m).Y.map
          (X := (stageIncl N h1).obj ⟨x.obj, Nat.lt_succ_self _⟩)
          (Y := (stageIncl N h2).obj ⟨y.obj, Nat.lt_succ_self _⟩) (ObjectProperty.homMk u.hom) ≫
          eqToHom _) ≫ eqToHom _ = eqToHom _ ≫ (C.stage n).Y.map u
      rw [← hcompat]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id])

private def stageFacChain_glueF₁ {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) : X ⟶ stageFacChain_glueY C where
  app j := (C.stage (N.deg j + 1)).f₁.app ⟨j, Nat.lt_succ_self _⟩
  naturality {j₁ j₂} u := by
    dsimp only [stageFacChain_glueY]
    let m := max (N.deg j₁) (N.deg j₂) + 1
    have h1 : N.deg j₁ + 1 ≤ m := Nat.succ_le_succ (le_max_left _ _)
    have h2 : N.deg j₂ + 1 ≤ m := Nat.succ_le_succ (le_max_right _ _)
    have hn := (C.stage m).f₁.naturality
      (X := (stageIncl N h1).obj ⟨j₁, Nat.lt_succ_self _⟩)
      (Y := (stageIncl N h2).obj ⟨j₂, Nat.lt_succ_self _⟩) (ObjectProperty.homMk u)
    have h1f := NatTrans.congr_app (stageFacChain_restrict_f₁ C h1) ⟨j₁, Nat.lt_succ_self _⟩
    have h2f := NatTrans.congr_app (stageFacChain_restrict_f₁ C h2) ⟨j₂, Nat.lt_succ_self _⟩
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at h1f h2f
    change X.map u ≫ (C.stage (N.deg j₂ + 1)).f₁.app ⟨j₂, Nat.lt_succ_self _⟩ =
      (C.stage (N.deg j₁ + 1)).f₁.app ⟨j₁, Nat.lt_succ_self _⟩ ≫ eqToHom _ ≫ _ ≫ eqToHom _
    rw [← Category.assoc, ← h1f, ← Category.assoc, ← hn, Category.assoc, h2f, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl

private def stageFacChain_glueF₂ {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) : stageFacChain_glueY C ⟶ Z where
  app j := (C.stage (N.deg j + 1)).f₂.app ⟨j, Nat.lt_succ_self _⟩
  naturality {j₁ j₂} u := by
    dsimp only [stageFacChain_glueY]
    let m := max (N.deg j₁) (N.deg j₂) + 1
    have h1 : N.deg j₁ + 1 ≤ m := Nat.succ_le_succ (le_max_left _ _)
    have h2 : N.deg j₂ + 1 ≤ m := Nat.succ_le_succ (le_max_right _ _)
    have hn := (C.stage m).f₂.naturality
      (X := (stageIncl N h1).obj ⟨j₁, Nat.lt_succ_self _⟩)
      (Y := (stageIncl N h2).obj ⟨j₂, Nat.lt_succ_self _⟩) (ObjectProperty.homMk u)
    have h1f := NatTrans.congr_app (stageFacChain_restrict_f₂ C h1) ⟨j₁, Nat.lt_succ_self _⟩
    have h2f := NatTrans.congr_app (stageFacChain_restrict_f₂ C h2) ⟨j₂, Nat.lt_succ_self _⟩
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at h1f h2f
    change (eqToHom _ ≫ (C.stage m).Y.map
        (X := (stageIncl N h1).obj ⟨j₁, Nat.lt_succ_self _⟩)
        (Y := (stageIncl N h2).obj ⟨j₂, Nat.lt_succ_self _⟩) (ObjectProperty.homMk u) ≫
        eqToHom _) ≫ (C.stage (N.deg j₂ + 1)).f₂.app ⟨j₂, Nat.lt_succ_self _⟩ =
      (C.stage (N.deg j₁ + 1)).f₂.app ⟨j₁, Nat.lt_succ_self _⟩ ≫ Z.map u
    rw [Category.assoc, Category.assoc, ← h2f, hn, ← Category.assoc, h1f, ← Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp]
    rfl

private theorem stageFacChain_glue_comp {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) : stageFacChain_glueF₁ C ≫ stageFacChain_glueF₂ C = f := by
  ext j
  exact NatTrans.congr_app (C.stage (N.deg j + 1)).comp ⟨j, Nat.lt_succ_self _⟩

private theorem stageFacChain_glueF₁_restrict {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) (n : ℕ) :
    Functor.whiskerLeft (stageProp N n).ι (stageFacChain_glueF₁ C) ≫
        (stageFacChain_glueYRestrictIso C n).hom = (C.stage n).f₁ := by
  ext ⟨xo, hx⟩
  have h := NatTrans.congr_app (stageFacChain_restrict_f₁ C (Nat.succ_le_of_lt hx))
    ⟨xo, Nat.lt_succ_self _⟩
  dsimp only [Functor.whiskerLeft_app, NatTrans.comp_app, stageFacChain_glueF₁,
    stageFacChain_glueYRestrictIso, NatIso.ofComponents_hom_app, eqToIso.hom,
    ObjectProperty.ι_obj] at h ⊢
  rw [eqToHom_app] at h
  exact h.symm

private theorem stageFacChain_glueF₂_restrict {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z}
    (C : StageFacChain N f) (n : ℕ) :
    (stageFacChain_glueYRestrictIso C n).inv ≫
        Functor.whiskerLeft (stageProp N n).ι (stageFacChain_glueF₂ C) = (C.stage n).f₂ := by
  ext ⟨xo, hx⟩
  have h := NatTrans.congr_app (stageFacChain_restrict_f₂ C (Nat.succ_le_of_lt hx))
    ⟨xo, Nat.lt_succ_self _⟩
  dsimp only [Functor.whiskerLeft_app, NatTrans.comp_app, stageFacChain_glueF₂,
    stageFacChain_glueYRestrictIso, NatIso.ofComponents_inv_app, eqToIso.inv,
    ObjectProperty.ι_obj] at h ⊢
  rw [eqToHom_app] at h
  exact h.symm

private def stageFacChain_glueRelativeLatchingArrowIso [HasColimitsOfSize.{0, 0} A]
    {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z} (C : StageFacChain N f) (n : ℕ) :
    Arrow.mk (R.stageRelativeLatchingMap (P := stageProp N n) (j := stageObj N n)
      (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι
        (stageFacChain_glueF₁ C))) ≅
    Arrow.mk (R.stageRelativeLatchingMap (P := stageProp N n) (j := stageObj N n)
      (Functor.whiskerLeft (enlargedStageEquivSucc N n).functor (C.stage (n + 1)).f₁)) := by
  let α : (enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ stageFacChain_glueY C ≅
      (enlargedStageEquivSucc N n).functor ⋙ (C.stage (n + 1)).Y :=
    Functor.isoWhiskerLeft (enlargedStageEquivSucc N n).functor
      (stageFacChain_glueYRestrictIso C (n + 1))
  have hα : Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι
        (stageFacChain_glueF₁ C) ≫ α.hom =
      Functor.whiskerLeft (enlargedStageEquivSucc N n).functor (C.stage (n + 1)).f₁ := by
    ext x
    exact NatTrans.congr_app (stageFacChain_glueF₁_restrict C (n + 1))
      ((enlargedStageEquivSucc N n).functor.obj x)
  let eLat := latchingColimitMapIso (R := R) (j := stageObj N n)
    (Functor.isoWhiskerLeft (earlierToEnlargedStage (stageProp N n) (stageObj N n)) α)
  let eDom : pushout (R.stageIncoming ((enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ X))
      (R.latchingColimitMap (Functor.whiskerLeft _
        (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι
          (stageFacChain_glueF₁ C)))) ≅
      pushout (R.stageIncoming ((enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ X))
        (R.latchingColimitMap (Functor.whiskerLeft _
          (Functor.whiskerLeft (enlargedStageEquivSucc N n).functor (C.stage (n + 1)).f₁))) :=
    { hom := pushout.map _ _ _ _ (𝟙 _) eLat.hom (𝟙 _) (by simp) (by
        rw [Category.id_comp]
        change R.latchingColimitMap _ ≫ R.latchingColimitMap _ = R.latchingColimitMap _
        rw [← R.latchingColimitMap_comp, Functor.isoWhiskerLeft_hom, ← Functor.whiskerLeft_comp,
          hα])
      inv := pushout.map _ _ _ _ (𝟙 _) eLat.inv (𝟙 _) (by simp) (by
        rw [Category.id_comp]
        change R.latchingColimitMap _ ≫ R.latchingColimitMap _ = R.latchingColimitMap _
        have hαi : Functor.whiskerLeft (enlargedStageEquivSucc N n).functor (C.stage (n + 1)).f₁ ≫ α.inv =
            Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι
              (stageFacChain_glueF₁ C) := by rw [← hα, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [← R.latchingColimitMap_comp, Functor.isoWhiskerLeft_inv, ← Functor.whiskerLeft_comp,
          hαi])
      hom_inv_id := by
        apply pushout.hom_ext
        · simp only [pushout.map, pushout.inl_desc_assoc, pushout.inl_desc,
            Category.id_comp, Category.comp_id]
        · simp only [pushout.map, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
            Category.comp_id]
          rw [← Category.assoc, eLat.hom_inv_id, Category.id_comp]
      inv_hom_id := by
        apply pushout.hom_ext
        · simp only [pushout.map, pushout.inl_desc_assoc, pushout.inl_desc,
            Category.id_comp, Category.comp_id]
        · simp only [pushout.map, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
            Category.comp_id]
          rw [← Category.assoc, eLat.inv_hom_id, Category.id_comp] }
  refine Arrow.isoMk eDom (α.app ⟨stageObj N n, Or.inr rfl⟩) ?_
  apply pushout.hom_ext
  · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, eDom, pushout.map,
      pushout.inl_desc_assoc, Category.id_comp, R.stageRelativeLatchingMap_inl,
      R.stageRelativeLatchingMap_inl_assoc]
    exact (NatTrans.congr_app hα ⟨stageObj N n, Or.inr rfl⟩).symm
  · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, eDom, pushout.map,
      pushout.inr_desc_assoc, R.stageRelativeLatchingMap_inr_assoc]
    apply colimit.hom_ext
    intro a
    rw [Category.assoc eLat.hom, R.stageRelativeLatchingMap_inr, R.stageIncoming_ι_assoc]
    dsimp only [eLat, latchingColimitMapIso]
    rw [R.latchingColimitMap_ι_assoc, R.stageIncoming_ι]
    exact (α.hom.naturality (ObjectProperty.homMk
      (X := (⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :
        (enlargedStageProperty (stageProp N n) (stageObj N n)).FullSubcategory))
      (Y := (⟨stageObj N n, Or.inr rfl⟩ :
        (enlargedStageProperty (stageProp N n) (stageObj N n)).FullSubcategory)) a.obj.hom)).symm

private def stageFacChain_glueRelativeMatchingArrowIso [HasLimitsOfSize.{0, 0} A]
    {N : NatReedy J R} {X Z : J ⥤ A} {f : X ⟶ Z} (C : StageFacChain N f) (n : ℕ) :
    Arrow.mk (R.stageRelativeMatchingMap (P := stageProp N n) (j := stageObj N n)
      (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι
        (stageFacChain_glueF₂ C))) ≅
    Arrow.mk (R.stageRelativeMatchingMap (P := stageProp N n) (j := stageObj N n)
      (Functor.whiskerLeft (enlargedStageEquivSucc N n).functor (C.stage (n + 1)).f₂)) := by
  let α : (enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ stageFacChain_glueY C ≅
      (enlargedStageEquivSucc N n).functor ⋙ (C.stage (n + 1)).Y :=
    Functor.isoWhiskerLeft (enlargedStageEquivSucc N n).functor
      (stageFacChain_glueYRestrictIso C (n + 1))
  have hα : α.inv ≫ Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι
        (stageFacChain_glueF₂ C) =
      Functor.whiskerLeft (enlargedStageEquivSucc N n).functor (C.stage (n + 1)).f₂ := by
    ext x
    exact NatTrans.congr_app (stageFacChain_glueF₂_restrict C (n + 1))
      ((enlargedStageEquivSucc N n).functor.obj x)
  have hα' : Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι
        (stageFacChain_glueF₂ C) =
      α.hom ≫ Functor.whiskerLeft (enlargedStageEquivSucc N n).functor (C.stage (n + 1)).f₂ := by
    rw [← hα, Iso.hom_inv_id_assoc]
  let eMat := matchingLimitMapIso (R := R) (j := stageObj N n)
    (Functor.isoWhiskerLeft (earlierToEnlargedStage (stageProp N n) (stageObj N n)) α)
  let eCod : pullback (R.stageOutgoing ((enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ Z))
      (R.matchingLimitMap (Functor.whiskerLeft _
        (Functor.whiskerLeft (enlargedStageProperty (stageProp N n) (stageObj N n)).ι
          (stageFacChain_glueF₂ C)))) ≅
      pullback (R.stageOutgoing ((enlargedStageProperty (stageProp N n) (stageObj N n)).ι ⋙ Z))
        (R.matchingLimitMap (Functor.whiskerLeft _
          (Functor.whiskerLeft (enlargedStageEquivSucc N n).functor (C.stage (n + 1)).f₂))) :=
    { hom := pullback.map _ _ _ _ (𝟙 _) eMat.hom (𝟙 _) (by simp) (by
        rw [Category.comp_id]
        change R.matchingLimitMap _ = R.matchingLimitMap _ ≫ R.matchingLimitMap _
        rw [← R.matchingLimitMap_comp, Functor.isoWhiskerLeft_hom, ← Functor.whiskerLeft_comp,
          ← hα'])
      inv := pullback.map _ _ _ _ (𝟙 _) eMat.inv (𝟙 _) (by simp) (by
        rw [Category.comp_id]
        change R.matchingLimitMap _ = R.matchingLimitMap _ ≫ R.matchingLimitMap _
        rw [← R.matchingLimitMap_comp, Functor.isoWhiskerLeft_inv, ← Functor.whiskerLeft_comp, hα])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [pullback.map, Category.assoc, pullback.lift_fst,
            Category.comp_id, Category.id_comp]
        · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.id_comp]
          rw [eMat.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp only [pullback.map, Category.assoc, pullback.lift_fst,
            Category.comp_id, Category.id_comp]
        · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.id_comp]
          rw [eMat.inv_hom_id, Category.comp_id] }
  refine Arrow.isoMk (α.app ⟨stageObj N n, Or.inr rfl⟩) eCod ?_
  apply pullback.hom_ext
  · dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, eCod]
    rw [Category.assoc, Category.assoc, pullback.map]
    erw [pullback.lift_fst]
    rw [Category.comp_id, R.stageRelativeMatchingMap_fst, R.stageRelativeMatchingMap_fst]
    exact (NatTrans.congr_app hα' ⟨stageObj N n, Or.inr rfl⟩).symm
  · dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, eCod]
    rw [Category.assoc, Category.assoc, pullback.map]
    erw [pullback.lift_snd]
    rw [R.stageRelativeMatchingMap_snd, R.stageRelativeMatchingMap_snd_assoc]
    apply limit.hom_ext
    intro b
    dsimp only [eMat, matchingLimitMapIso]
    rw [Category.assoc, Category.assoc (R.stageOutgoing _), R.matchingLimitMap_π,
      R.stageOutgoing_π_assoc, R.stageOutgoing_π]
    exact (α.hom.naturality (ObjectProperty.homMk
      (X := (⟨stageObj N n, Or.inr rfl⟩ :
        (enlargedStageProperty (stageProp N n) (stageObj N n)).FullSubcategory))
      (Y := (⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :
        (enlargedStageProperty (stageProp N n) (stageObj N n)).FullSubcategory)) b.obj.hom)).symm

/-- Global Reedy factorization for an `ℕ`-graded Reedy category: given a factorization system
`(L, M)` on `A` (both respecting isomorphisms), every morphism of diagrams factors as `f₁ ≫ f₂`
with every relative latching map of `f₁` in `L` and every relative matching map of `f₂` in `M`. -/
theorem exists_reedyFactorization (N : NatReedy J R)
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (L M : MorphismProperty A) [L.RespectsIso] [M.RespectsIso]
    [L.HasFactorization M]
    {X Z : J ⥤ A} (f : X ⟶ Z) :
    ∃ (Y : J ⥤ A) (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z),
      f₁ ≫ f₂ = f ∧
      (∀ j : J, L (relativeLatchingMap f₁ R j)) ∧
      (∀ j : J, M (relativeMatchingMap R f₂ j)) := by
  let seq : ∀ n : ℕ, StageFacData N f n :=
    Nat.rec (stageFacEmpty N f) (fun n prev ↦ (mkStageFacStep N L M n prev).next)
  let C : StageFacChain N f :=
    { stage := seq
      hY := fun n ↦ (mkStageFacStep N L M n (seq n)).hY
      hf₁ := fun n ↦ (mkStageFacStep N L M n (seq n)).hf₁
      hf₂ := fun n ↦ (mkStageFacStep N L M n (seq n)).hf₂ }
  refine ⟨stageFacChain_glueY C, stageFacChain_glueF₁ C, stageFacChain_glueF₂ C,
    stageFacChain_glue_comp C, fun j ↦ ?_, fun j ↦ ?_⟩
  · let n := N.deg j
    rw [← N.deg.symm_apply_apply j]
    exact (L.arrow_mk_iso_iff
      ((globalVsStageRelativeLatchingIso N (stageFacChain_glueF₁ C) n).trans
        (stageFacChain_glueRelativeLatchingArrowIso C n))).2
        (mkStageFacStep N L M n (seq n)).hL
  · let n := N.deg j
    rw [← N.deg.symm_apply_apply j]
    exact (M.arrow_mk_iso_iff
      ((globalVsStageRelativeMatchingIso N (stageFacChain_glueF₂ C) n).trans
        (stageFacChain_glueRelativeMatchingArrowIso C n))).2
        (mkStageFacStep N L M n (seq n)).hM

/-- **The Reedy model structure** on `J ⥤ A` for any small Reedy category `N : NatReedy J R`
whose objects are in bijection with `ℕ` (one object per degree, with trivial distinguished
endomorphisms; in particular `Δ` and `Δᵒᵖ`) and any model category `A` with small limits and
colimits (`HasLimitsOfSize.{0, 0} A` and `HasColimitsOfSize.{0, 0} A`). -/
@[instance_reducible]
def reedyModelCategory (N : NatReedy J R) [ModelCategory A] [HasLimitsOfSize.{0, 0} A]
    [HasColimitsOfSize.{0, 0} A] :
    ModelCategory (J ⥤ A) := by
  letI : CategoryWithFibrations (J ⥤ A) := ⟨reedyFibrations R A⟩
  letI : CategoryWithCofibrations (J ⥤ A) := ⟨reedyCofibrations R A⟩
  letI : CategoryWithWeakEquivalences (J ⥤ A) := ⟨diagramWeakEquivalences J A⟩
  refine
    { categoryWithFibrations := ⟨reedyFibrations R A⟩
      categoryWithCofibrations := ⟨reedyCofibrations R A⟩
      categoryWithWeakEquivalences := ⟨diagramWeakEquivalences J A⟩
      cm1a := inferInstance
      cm1b := inferInstance
      cm2 :=
        { comp_mem f g hf hg := fun j ↦
            (weakEquivalences A).comp_mem (f.app j) (g.app j) (hf j) (hg j)
          of_precomp f g hf h := fun j ↦
            (weakEquivalences A).of_precomp (f.app j) (g.app j) (hf j) (h j)
          of_postcomp f g hg h := fun j ↦
            (weakEquivalences A).of_postcomp (f.app j) (g.app j) (hg j) (h j) }
      cm3a := ⟨fun {X Y Z W f g} ret hg ↦ fun j ↦
        (weakEquivalences A).of_retract
          { i := Arrow.homMk (ret.i.left.app j) (ret.i.right.app j) (NatTrans.congr_app ret.i.w j)
            r := Arrow.homMk (ret.r.left.app j) (ret.r.right.app j) (NatTrans.congr_app ret.r.w j)
            retract := by
              ext
              · exact NatTrans.congr_app (congrArg CommaMorphism.left ret.retract) j
              · exact NatTrans.congr_app (congrArg CommaMorphism.right ret.retract) j } (hg j)⟩
      cm3b := ⟨fun {X Y Z W f g} ret hg ↦ fun j ↦ (fibration_iff _).2
        ((fibrations A).of_retract (retractArrow_relativeMatchingMap ret j) ((fibration_iff _).1 (hg j)))⟩
      cm3c := ⟨fun {X Y Z W f g} ret hg ↦ fun j ↦ (cofibration_iff _).2
        ((cofibrations A).of_retract (retractArrow_relativeLatchingMap ret j) ((cofibration_iff _).1 (hg j)))⟩
      cm4a := fun {F G X Y} i p hi hw hp ↦
        hasLiftingProperty_of_relativeLatching_relativeMatching N i p fun j ↦ by
          have ht := (reedyTrivialCofibration_iff N i).1 ⟨(cofibration_iff i).1 hi, (weakEquivalence_iff i).1 hw⟩ j
          have := ((mem_trivialCofibrations_iff _).1 ht).1
          have := ((mem_trivialCofibrations_iff _).1 ht).2
          have := ((fibration_iff p).1 hp) j
          infer_instance
      cm4b := fun {F G X Y} i p hi hp hw ↦
        hasLiftingProperty_of_relativeLatching_relativeMatching N i p fun j ↦ by
          have ht := (reedyTrivialFibration_iff N p).1 ⟨(fibration_iff p).1 hp, (weakEquivalence_iff p).1 hw⟩ j
          have := ((mem_trivialFibrations_iff _).1 ht).1
          have := ((mem_trivialFibrations_iff _).1 ht).2
          have := ((cofibration_iff i).1 hi) j
          infer_instance
      cm5a := ⟨fun f ↦ by
        obtain ⟨Y, f₁, f₂, hcomp, hL, hM⟩ :=
          exists_reedyFactorization N (trivialCofibrations A) (fibrations A) f
        have h1 : trivialCofibrations (J ⥤ A) f₁ := by
          have ⟨hc, hw⟩ := (reedyTrivialCofibration_iff N f₁).2 hL
          exact ⟨hc, hw⟩
        exact ⟨⟨Y, f₁, f₂, hcomp, h1, fun j ↦ (fibration_iff _).2 (hM j)⟩⟩⟩
      cm5b := ⟨fun f ↦ by
        obtain ⟨Y, f₁, f₂, hcomp, hL, hM⟩ :=
          exists_reedyFactorization N (cofibrations A) (trivialFibrations A) f
        have h2 : trivialFibrations (J ⥤ A) f₂ := by
          have ⟨hf, hw⟩ := (reedyTrivialFibration_iff N f₂).2 hM
          exact ⟨hf, hw⟩
        exact ⟨⟨Y, f₁, f₂, hcomp, fun j ↦ (cofibration_iff _).2 (hL j), h2⟩⟩⟩ }

/-- The three classes of `reedyModelCategory N` are literally the Reedy cofibrations, Reedy
fibrations, and objectwise weak equivalences. -/
theorem reedyModelCategory_classes (N : NatReedy J R) [ModelCategory A] [HasLimitsOfSize.{0, 0} A]
    [HasColimitsOfSize.{0, 0} A] :
    letI := reedyModelCategory N (A := A)
    cofibrations (J ⥤ A) = reedyCofibrations R A ∧
      fibrations (J ⥤ A) = reedyFibrations R A ∧
      weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A :=
  ⟨rfl, rfl, rfl⟩

end LiftingAndFactorization

end ReedyModel

/-! ## Section 3: Coend left Quillen bifunctor on `ℕ`-graded Reedy categories

For any `ℕ`-graded Reedy category `N : NatReedy J R` and left Quillen bifunctor
`B : A ⥤ E ⥤ C` admitting both parametrized right adjoints `a : B ⊣₂ G` and `b : B.flip ⊣₂ H`,
the coend bifunctor
`∫_J : (J ⥤ A) ⥤ (Jᵒᵖ ⥤ E) ⥤ C`, `(F, K) ↦ ∫^j B(F(j), K(j))`
is a left Quillen bifunctor with respect to `reedyModelCategory N` and `reedyModelCategory N.op`.
This is the `ℕ`-graded Reedy case of HTT Proposition A.2.9.26 (in particular covering `Δ` and
`Δᵒᵖ` for HTT Examples A.2.9.28 and A.2.9.29).
-/

section CoendBifunctor

variable {J : Type} [SmallCategory J] {R : ReedyCategory J}
variable {A : Type u₁} [Category.{v₁} A]
variable {E : Type u₂} [Category.{v₂} E]
variable {C : Type u₃} [Category.{v₃} C]

/-- The integrand `Jᵒᵖ ⥤ J ⥤ C` of the coend `(F, K) ↦ ∫^j B(F j, K (op j))`. -/
abbrev coendIntegrand (B : A ⥤ E ⥤ C) (F : J ⥤ A) (K : Jᵒᵖ ⥤ E) : Jᵒᵖ ⥤ J ⥤ C where
  obj j := F ⋙ B.flip.obj (K.obj j)
  map {j₁ j₂} u :=
    { app k := (B.obj (F.obj k)).map (K.map u)
      naturality {k₁ k₂} v := ((B.map (F.map v)).naturality (K.map u)).symm }
  map_id j := by ext k; simp
  map_comp u v := by ext k; simp

/-- Naturality of `coendIntegrand` in the covariant diagram variable `F`. -/
def coendIntegrandMapLeft (B : A ⥤ E ⥤ C) {F₁ F₂ : J ⥤ A} (f : F₁ ⟶ F₂) (K : Jᵒᵖ ⥤ E) :
    coendIntegrand B F₁ K ⟶ coendIntegrand B F₂ K where
  app j :=
    { app k := (B.map (f.app k)).app (K.obj j)
      naturality {k₁ k₂} v := by
        dsimp only [coendIntegrand, Functor.comp_obj, Functor.comp_map,
          Functor.flip_obj_obj, Functor.flip_obj_map]
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← B.map_comp, ← B.map_comp,
          f.naturality v] }
  naturality {j₁ j₂} u := by
    ext k
    exact (B.map (f.app k)).naturality (K.map u)

/-- Naturality of `coendIntegrand` in the contravariant diagram variable `K`. -/
def coendIntegrandMapRight (B : A ⥤ E ⥤ C) (F : J ⥤ A) {K₁ K₂ : Jᵒᵖ ⥤ E} (g : K₁ ⟶ K₂) :
    coendIntegrand B F K₁ ⟶ coendIntegrand B F K₂ where
  app j :=
    { app k := (B.obj (F.obj k)).map (g.app j)
      naturality {k₁ k₂} v := ((B.map (F.map v)).naturality (g.app j)).symm }
  naturality {j₁ j₂} u := by
    ext k
    dsimp only [coendIntegrand, NatTrans.comp_app]
    rw [← Functor.map_comp, ← Functor.map_comp, g.naturality u]

/-- The coend bifunctor `(J ⥤ A) ⥤ (Jᵒᵖ ⥤ E) ⥤ C`, sending `(F, K)` to `∫^j B(F j, K (op j))`. -/
def coendBifunctor [HasColimitsOfSize.{0, 0} C] (B : A ⥤ E ⥤ C) :
    (J ⥤ A) ⥤ (Jᵒᵖ ⥤ E) ⥤ C where
  obj F :=
    { obj K := coend (coendIntegrand B F K)
      map g := coend.map (coendIntegrandMapRight B F g)
      map_id K := by
        apply coend.hom_ext
        intro j
        rw [coend.ι_map, Category.comp_id]
        change (B.obj (F.obj j)).map (𝟙 (K.obj (op j))) ≫ coend.ι (coendIntegrand B F K) j =
          coend.ι (coendIntegrand B F K) j
        rw [(B.obj (F.obj j)).map_id]
        exact Category.id_comp _
      map_comp g₁ g₂ := by
        apply coend.hom_ext
        intro j
        rw [coend.ι_map, coend.ι_map_assoc, coend.ι_map]
        change (B.obj (F.obj j)).map (g₁.app (op j) ≫ g₂.app (op j)) ≫
            coend.ι (coendIntegrand B F _) j =
          (B.obj (F.obj j)).map (g₁.app (op j)) ≫ (B.obj (F.obj j)).map (g₂.app (op j)) ≫
            coend.ι (coendIntegrand B F _) j
        rw [(B.obj (F.obj j)).map_comp]
        exact Category.assoc _ _ _ }
  map f :=
    { app K := coend.map (coendIntegrandMapLeft B f K)
      naturality {K₁ K₂} g := by
        apply coend.hom_ext
        intro j
        rw [coend.ι_map_assoc, coend.ι_map, coend.ι_map_assoc, coend.ι_map]
        dsimp only [coendIntegrandMapLeft, coendIntegrandMapRight]
        have hnat := (B.map (f.app j)).naturality (g.app (op j))
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ coend.ι (coendIntegrand B _ K₂) j) hnat).trans
            (Category.assoc _ _ _)) }
  map_id F := by
    apply NatTrans.ext
    funext K
    apply coend.hom_ext
    intro j
    dsimp only [NatTrans.id_app]
    rw [coend.ι_map, Category.comp_id]
    change (B.map (𝟙 (F.obj j))).app (K.obj (op j)) ≫ coend.ι (coendIntegrand B F K) j =
      coend.ι (coendIntegrand B F K) j
    rw [B.map_id, NatTrans.id_app]
    exact Category.id_comp _
  map_comp f₁ f₂ := by
    apply NatTrans.ext
    funext K
    apply coend.hom_ext
    intro j
    dsimp only [NatTrans.comp_app]
    rw [coend.ι_map, coend.ι_map_assoc, coend.ι_map]
    change (B.map (f₁.app j ≫ f₂.app j)).app (K.obj (op j)) ≫ coend.ι (coendIntegrand B _ K) j =
      (B.map (f₁.app j)).app (K.obj (op j)) ≫ (B.map (f₂.app j)).app (K.obj (op j)) ≫
        coend.ι (coendIntegrand B _ K) j
    rw [B.map_comp, NatTrans.comp_app]
    exact Category.assoc _ _ _

/-- The parametrized right adjoint to `coendBifunctor B` built from `G : Aᵒᵖ ⥤ C ⥤ E`,
sending `(op F, Y)` to `op j ↦ (G.obj (op (F.obj j))).obj Y`. -/
def coendRightAdjoint (G : Aᵒᵖ ⥤ C ⥤ E) : (J ⥤ A)ᵒᵖ ⥤ C ⥤ (Jᵒᵖ ⥤ E) where
  obj F :=
    { obj Y := F.unop.op ⋙ G.flip.obj Y
      map {Y₁ Y₂} g :=
        { app j := (G.obj (op (F.unop.obj j.unop))).map g
          naturality {j₁ j₂} u := ((G.map (F.unop.map u.unop).op).naturality g).symm }
      map_id Y := by ext j; simp
      map_comp g₁ g₂ := by ext j; simp }
  map {F₁ F₂} f :=
    { app Y :=
        { app j := (G.map (f.unop.app j.unop).op).app Y
          naturality {j₁ j₂} u := by
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
              Functor.flip_obj_obj, Functor.flip_obj_map]
            rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← G.map_comp, ← G.map_comp,
              ← op_comp, ← op_comp, f.unop.naturality u.unop] }
      naturality {Y₁ Y₂} g := by
        ext j
        exact (G.map (f.unop.app j.unop).op).naturality g }
  map_id F := by ext Y j; simp
  map_comp f₁ f₂ := by ext Y j; simp

/-- The parametrized right adjoint to `(coendBifunctor B).flip` built from `H : Eᵒᵖ ⥤ C ⥤ A`,
sending `(op K, Y)` to `j ↦ (H.obj (op (K.obj (op j)))).obj Y`. -/
def coendFlipRightAdjoint (H : Eᵒᵖ ⥤ C ⥤ A) : (Jᵒᵖ ⥤ E)ᵒᵖ ⥤ C ⥤ (J ⥤ A) where
  obj K :=
    { obj Y :=
        { obj j := (H.obj (op (K.unop.obj (op j)))).obj Y
          map {j₁ j₂} u := (H.map (K.unop.map u.op).op).app Y
          map_id j := by simp
          map_comp u v := by
            rw [op_comp, Functor.map_comp, op_comp, Functor.map_comp, NatTrans.comp_app] }
      map {Y₁ Y₂} g :=
        { app j := (H.obj (op (K.unop.obj (op j)))).map g
          naturality {j₁ j₂} u := ((H.map (K.unop.map u.op).op).naturality g).symm }
      map_id Y := by ext j; simp
      map_comp g₁ g₂ := by ext j; simp }
  map {K₁ K₂} g :=
    { app Y :=
        { app j := (H.map (g.unop.app (op j)).op).app Y
          naturality {j₁ j₂} u := by
            dsimp only
            rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← H.map_comp, ← H.map_comp,
              ← op_comp, ← op_comp, g.unop.naturality u.op] }
      naturality {Y₁ Y₂} h := by
        ext j
        exact (H.map (g.unop.app (op j)).op).naturality h }
  map_id K := by ext Y j; simp
  map_comp g₁ g₂ := by ext Y j; simp

set_option backward.isDefEq.respectTransparency false in
/-- A parametrized adjunction `a : B ⊣₂ G` lifts to a parametrized adjunction
`coendBifunctor B ⊣₂ coendRightAdjoint G`. -/
def coendParametrizedAdjunction [HasColimitsOfSize.{0, 0} C]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G) :
    coendBifunctor (J := J) B ⊣₂ coendRightAdjoint (J := J) G :=
  ParametrizedAdjunction.mk'
    (fun F ↦ Adjunction.mkOfHomEquiv
      { homEquiv K Y :=
          { toFun φ :=
              { app j := (a.adj (F.obj j.unop)).homEquiv (K.obj j) Y
                  (coend.ι (coendIntegrand B F K) j.unop ≫ φ)
                naturality {j₁ j₂} u := by
                  dsimp only [coendRightAdjoint, Functor.comp_obj, Functor.comp_map,
                    Functor.op_obj, Functor.op_map, Functor.flip_obj_obj, Functor.flip_obj_map]
                  have h1 := ((a.adj (F.obj j₂.unop)).homEquiv_naturality_left
                    (K.map u) (coend.ι (coendIntegrand B F K) j₂.unop ≫ φ)).symm
                  have h2 := (a.homEquiv_naturality_one (F.map u.unop)
                    (coend.ι (coendIntegrand B F K) j₁.unop ≫ φ)).symm
                  have hcond := coend.condition (coendIntegrand B F K) u.unop
                  dsimp only [coendIntegrand, Functor.comp_obj, Functor.comp_map,
                    Functor.flip_obj_obj, Functor.flip_obj_map] at hcond
                  rw [Quiver.Hom.op_unop] at hcond
                  have h3 : (B.obj (F.obj j₂.unop)).map (K.map u) ≫
                        coend.ι (coendIntegrand B F K) j₂.unop ≫ φ =
                      (B.map (F.map u.unop)).app (K.obj j₁) ≫
                        coend.ι (coendIntegrand B F K) j₁.unop ≫ φ := by
                    rw [← Category.assoc, ← Category.assoc, hcond]
                  exact h1.trans ((congrArg ((a.adj (F.obj j₂.unop)).homEquiv (K.obj j₁) Y) h3).trans
                    h2.symm) }
            invFun ψ :=
              coend.desc (fun j ↦ ((a.adj (F.obj j)).homEquiv _ _).symm (ψ.app (op j)))
                (fun j₁ j₂ u ↦ by
                  dsimp only [coendIntegrand, Functor.comp_obj, Functor.comp_map,
                    Functor.flip_obj_obj, Functor.flip_obj_map]
                  have h1 := ((a.adj (F.obj j₁)).homEquiv_naturality_left_symm
                    (K.map u.op) (ψ.app (op j₁))).symm
                  have h2 := (a.homEquiv_symm_naturality_one
                    (F.map u) (ψ.app (op j₂))).symm
                  have hnat := ψ.naturality u.op
                  dsimp only [coendRightAdjoint, Functor.comp_obj, Functor.comp_map,
                    Functor.op_obj, Functor.op_map, Functor.flip_obj_obj, Functor.flip_obj_map] at hnat
                  exact h1.trans ((congrArg ((a.adj (F.obj j₁)).homEquiv _ _).symm hnat).trans
                    h2.symm))
            left_inv φ := by
              apply coend.hom_ext
              intro j
              rw [coend.ι_desc]
              exact ((a.adj (F.obj j)).homEquiv _ _).symm_apply_apply _
            right_inv ψ := by
              apply NatTrans.ext
              funext j
              dsimp only
              rw [coend.ι_desc]
              exact ((a.adj (F.obj j.unop)).homEquiv _ _).apply_symm_apply _ }
        homEquiv_naturality_left_symm {K₁ K₂ Y} g ψ := by
          apply coend.hom_ext
          intro j
          dsimp only [Equiv.coe_fn_symm_mk, coendBifunctor]
          rw [coend.ι_desc, coend.ι_map_assoc, coend.ι_desc]
          exact (a.adj (F.obj j)).homEquiv_naturality_left_symm _ _
        homEquiv_naturality_right {K Y₁ Y₂} φ g := by
          apply NatTrans.ext
          funext j
          change (a.adj (F.obj j.unop)).homEquiv _ _
              (coend.ι (coendIntegrand B F K) j.unop ≫ φ ≫ g) =
            (a.adj (F.obj j.unop)).homEquiv _ _ (coend.ι (coendIntegrand B F K) j.unop ≫ φ) ≫
              (G.obj (op (F.obj j.unop))).map g
          rw [← Category.assoc]
          exact (a.adj (F.obj j.unop)).homEquiv_naturality_right _ g })
    (fun {F₁ F₂} f K Y φ ↦ by
      rw [Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
      apply NatTrans.ext
      funext j
      change (a.adj (F₁.obj j.unop)).homEquiv _ _
          (coend.ι (coendIntegrand B F₁ K) j.unop ≫
            coend.map (coendIntegrandMapLeft B f K) ≫ φ) =
        (a.adj (F₂.obj j.unop)).homEquiv _ _ (coend.ι (coendIntegrand B F₂ K) j.unop ≫ φ) ≫
          (G.map (f.app j.unop).op).app Y
      rw [coend.ι_map_assoc]
      exact a.homEquiv_naturality_one (f.app j.unop) (coend.ι (coendIntegrand B F₂ K) j.unop ≫ φ))

set_option backward.isDefEq.respectTransparency false in
/-- A parametrized adjunction `b : B.flip ⊣₂ H` lifts to a parametrized adjunction
`(coendBifunctor B).flip ⊣₂ coendFlipRightAdjoint H`. -/
def coendFlipParametrizedAdjunction [HasColimitsOfSize.{0, 0} C]
    {B : A ⥤ E ⥤ C} {H : Eᵒᵖ ⥤ C ⥤ A} (b : B.flip ⊣₂ H) :
    (coendBifunctor (J := J) B).flip ⊣₂ coendFlipRightAdjoint (J := J) H :=
  ParametrizedAdjunction.mk'
    (fun K ↦ Adjunction.mkOfHomEquiv
      { homEquiv F Y :=
          { toFun φ :=
              { app j := (b.adj (K.obj (op j))).homEquiv (F.obj j) Y
                  (coend.ι (coendIntegrand B F K) j ≫ φ)
                naturality {j₁ j₂} u := by
                  dsimp only [coendFlipRightAdjoint]
                  have h1 := ((b.adj (K.obj (op j₂))).homEquiv_naturality_left
                    (F.map u) (coend.ι (coendIntegrand B F K) j₂ ≫ φ)).symm
                  have h2 := (b.homEquiv_naturality_one (K.map u.op)
                    (coend.ι (coendIntegrand B F K) j₁ ≫ φ)).symm
                  have hcond := coend.condition (coendIntegrand B F K) u
                  dsimp only [coendIntegrand, Functor.comp_obj, Functor.comp_map,
                    Functor.flip_obj_obj, Functor.flip_obj_map] at hcond
                  have h3 : (B.flip.obj (K.obj (op j₂))).map (F.map u) ≫
                        coend.ι (coendIntegrand B F K) j₂ ≫ φ =
                      (B.flip.map (K.map u.op)).app (F.obj j₁) ≫
                        coend.ι (coendIntegrand B F K) j₁ ≫ φ := by
                    rw [← Category.assoc, ← Category.assoc]
                    exact congrArg (· ≫ φ) hcond.symm
                  exact h1.trans ((congrArg ((b.adj (K.obj (op j₂))).homEquiv (F.obj j₁) Y) h3).trans
                    h2.symm) }
            invFun ψ :=
              coend.desc (fun j ↦ ((b.adj (K.obj (op j))).homEquiv _ _).symm (ψ.app j))
                (fun j₁ j₂ u ↦ by
                  dsimp only [coendIntegrand, Functor.comp_obj, Functor.comp_map,
                    Functor.flip_obj_obj, Functor.flip_obj_map]
                  have h1 := ((b.adj (K.obj (op j₂))).homEquiv_naturality_left_symm
                    (F.map u) (ψ.app j₂)).symm
                  have h2 := (b.homEquiv_symm_naturality_one
                    (K.map u.op) (ψ.app j₁)).symm
                  have hnat := (ψ.naturality u).symm
                  dsimp only [coendFlipRightAdjoint] at hnat
                  exact h2.trans ((congrArg ((b.adj (K.obj (op j₂))).homEquiv _ _).symm hnat).trans
                    h1.symm))
            left_inv φ := by
              apply coend.hom_ext
              intro j
              rw [coend.ι_desc]
              exact ((b.adj (K.obj (op j))).homEquiv _ _).symm_apply_apply _
            right_inv ψ := by
              apply NatTrans.ext
              funext j
              dsimp only
              rw [coend.ι_desc]
              exact ((b.adj (K.obj (op j))).homEquiv _ _).apply_symm_apply _ }
        homEquiv_naturality_left_symm {F₁ F₂ Y} f ψ := by
          apply coend.hom_ext
          intro j
          dsimp only [Equiv.coe_fn_symm_mk, coendBifunctor, Functor.flip_obj_map]
          rw [coend.ι_desc, coend.ι_map_assoc, coend.ι_desc]
          exact (b.adj (K.obj (op j))).homEquiv_naturality_left_symm _ _
        homEquiv_naturality_right {F Y₁ Y₂} φ g := by
          apply NatTrans.ext
          funext j
          change (b.adj (K.obj (op j))).homEquiv _ _
              (coend.ι (coendIntegrand B F K) j ≫ φ ≫ g) =
            (b.adj (K.obj (op j))).homEquiv _ _ (coend.ι (coendIntegrand B F K) j ≫ φ) ≫
              (H.obj (op (K.obj (op j)))).map g
          rw [← Category.assoc]
          exact (b.adj (K.obj (op j))).homEquiv_naturality_right _ g })
    (fun {K₁ K₂} g F Y φ ↦ by
      rw [Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
      apply NatTrans.ext
      funext j
      change (b.adj (K₁.obj (op j))).homEquiv _ _
          (coend.ι (coendIntegrand B F K₁) j ≫
            coend.map (coendIntegrandMapRight B F g) ≫ φ) =
        (b.adj (K₂.obj (op j))).homEquiv _ _ (coend.ι (coendIntegrand B F K₂) j ≫ φ) ≫
          (H.map (g.app (op j)).op).app Y
      rw [coend.ι_map_assoc]
      exact b.homEquiv_naturality_one (g.app (op j)) (coend.ι (coendIntegrand B F K₂) j ≫ φ))

/-- If `a : B ⊣₂ G` and `B.flip.obj K` preserves colimits of shape `D` for all `K`, then
`G.flip.obj Y : Aᵒᵖ ⥤ E` carries every colimit cocone in `A` to a limit cone in `E`. -/
private def isLimit_mapCone_op_of_isColimit
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    {Idx : Type*} [Category* Idx] {D : Idx ⥤ A} {c : Cocone D} (hc : IsColimit c)
    (hB : ∀ K : E, PreservesColimit D (B.flip.obj K)) (Y : C) :
    IsLimit ((G.flip.obj Y).mapCone c.op) where
  lift s :=
    a.homEquiv <|
      (isColimitOfPreserves (B.flip.obj s.pt) hc).desc
        { pt := Y
          ι :=
            { app k := a.homEquiv.symm (s.π.app (Opposite.op k))
              naturality {k₁ k₂} u := by
                dsimp only [Functor.comp_obj, Functor.comp_map, Functor.flip_obj_obj,
                  Functor.flip_obj_map, Functor.const_obj_obj, Functor.const_obj_map]
                rw [Category.comp_id, ← a.homEquiv_symm_naturality_one (D.map u)]
                have hs := s.π.naturality u.op
                dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
                  Functor.comp_map, Functor.op_obj, Functor.op_map,
                  Functor.flip_obj_obj, Functor.flip_obj_map] at hs
                rw [Category.id_comp] at hs
                exact congrArg a.homEquiv.symm hs.symm } }
  fac s k := by
    dsimp only [Functor.mapCone_π_app, Cocone.op, NatTrans.op_app, Functor.flip_obj_obj,
      Functor.flip_obj_map]
    rw [← a.homEquiv_naturality_one (c.ι.app k.unop)]
    have hfac := (isColimitOfPreserves (B.flip.obj s.pt) hc).fac
      { pt := Y
        ι :=
          { app k' := a.homEquiv.symm (s.π.app (Opposite.op k'))
            naturality {k₁ k₂} u := by
              dsimp only [Functor.comp_obj, Functor.comp_map, Functor.flip_obj_obj,
                Functor.flip_obj_map, Functor.const_obj_obj, Functor.const_obj_map]
              rw [Category.comp_id, ← a.homEquiv_symm_naturality_one (D.map u)]
              have hs := s.π.naturality u.op
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
                Functor.comp_map, Functor.op_obj, Functor.op_map,
                Functor.flip_obj_obj, Functor.flip_obj_map] at hs
              rw [Category.id_comp] at hs
              exact congrArg a.homEquiv.symm hs.symm } } k.unop
    dsimp only [Functor.mapCocone_ι_app, Functor.flip_obj_map] at hfac
    rw [hfac, a.homEquiv.apply_symm_apply]
  uniq s m hm := by
    apply a.homEquiv.symm.injective
    rw [a.homEquiv.symm_apply_apply]
    apply (isColimitOfPreserves (B.flip.obj s.pt) hc).uniq
      { pt := Y
        ι :=
          { app k' := a.homEquiv.symm (s.π.app (Opposite.op k'))
            naturality {k₁ k₂} u := by
              dsimp only [Functor.comp_obj, Functor.comp_map, Functor.flip_obj_obj,
                Functor.flip_obj_map, Functor.const_obj_obj, Functor.const_obj_map]
              rw [Category.comp_id, ← a.homEquiv_symm_naturality_one (D.map u)]
              have hs := s.π.naturality u.op
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
                Functor.comp_map, Functor.op_obj, Functor.op_map,
                Functor.flip_obj_obj, Functor.flip_obj_map] at hs
              rw [Category.id_comp] at hs
              exact congrArg a.homEquiv.symm hs.symm } }
    intro k
    dsimp only [Functor.mapCocone_ι_app, Functor.flip_obj_map]
    rw [← a.homEquiv_symm_naturality_one (c.ι.app k)]
    exact congrArg a.homEquiv.symm (hm (Opposite.op k))

/-- If `a : B ⊣₂ G` and `B.flip.obj K` preserves colimits for all `K`, then `G.flip.obj U` sends
every pushout in `A` to a pullback in `E`. -/
private theorem isPullback_of_isPushout
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    {W X Y Z : A} {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ Z} {inr : Y ⟶ Z}
    (h : IsPushout f g inl inr) (U : C) :
    IsPullback ((G.map inl.op).app U) ((G.map inr.op).app U)
      ((G.map f.op).app U) ((G.map g.op).app U) := by
  have hw : (G.map inl.op).app U ≫ (G.map f.op).app U =
      (G.map inr.op).app U ≫ (G.map g.op).app U := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← G.map_comp, ← G.map_comp,
      ← op_comp, ← op_comp, h.w]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦ a.homEquiv <|
      have := hB s.pt
      (h.map (B.flip.obj s.pt)).desc (a.homEquiv.symm s.fst) (a.homEquiv.symm s.snd) (by
        dsimp only [Functor.flip_obj_map]
        rw [← a.homEquiv_symm_naturality_one f, ← a.homEquiv_symm_naturality_one g, s.condition]))
    (fun s ↦ by
      rw [← a.homEquiv_naturality_one inl]
      have := hB s.pt
      have hfac := (h.map (B.flip.obj s.pt)).inl_desc
        (a.homEquiv.symm s.fst) (a.homEquiv.symm s.snd) (by
          dsimp only [Functor.flip_obj_map]
          rw [← a.homEquiv_symm_naturality_one f, ← a.homEquiv_symm_naturality_one g, s.condition])
      dsimp only [Functor.flip_obj_map] at hfac
      rw [hfac, a.homEquiv.apply_symm_apply])
    (fun s ↦ by
      rw [← a.homEquiv_naturality_one inr]
      have := hB s.pt
      have hfac := (h.map (B.flip.obj s.pt)).inr_desc
        (a.homEquiv.symm s.fst) (a.homEquiv.symm s.snd) (by
          dsimp only [Functor.flip_obj_map]
          rw [← a.homEquiv_symm_naturality_one f, ← a.homEquiv_symm_naturality_one g, s.condition])
      dsimp only [Functor.flip_obj_map] at hfac
      rw [hfac, a.homEquiv.apply_symm_apply])
    (fun s m hml hmr ↦ by
      apply a.homEquiv.symm.injective
      rw [a.homEquiv.symm_apply_apply]
      have := hB s.pt
      apply (h.map (B.flip.obj s.pt)).hom_ext
      · dsimp only [Functor.flip_obj_map]
        rw [← a.homEquiv_symm_naturality_one inl, hml]
        exact ((h.map (B.flip.obj s.pt)).inl_desc _ _ _).symm
      · dsimp only [Functor.flip_obj_map]
        rw [← a.homEquiv_symm_naturality_one inr, hmr]
        exact ((h.map (B.flip.obj s.pt)).inr_desc _ _ _).symm))

set_option backward.isDefEq.respectTransparency false in
/-- Equivalence between `R.op.MatchingIndex (op j)` and `(R.latchingObjects j).FullSubcategoryᵒᵖ`. -/
private def matchingIndexOpEquivLatchingObjects (R : ReedyCategory J) (j : J) :
    R.op.MatchingIndex (Opposite.op j) ≌ (R.latchingObjects j).FullSubcategoryᵒᵖ where
  functor :=
    { obj b := Opposite.op
        ⟨Over.mk
          (⟨b.obj.hom.unop, b.property.1⟩ :
            (WideSubcategory.mk b.obj.right.unop : WideSubcategory R.right) ⟶ WideSubcategory.mk j),
          fun h ↦ b.property.2 (by rw [← op_unop b.obj.right]; exact congrArg Opposite.op h)⟩
      map {b₁ b₂} h :=
        (ObjectProperty.homMk
          (Over.homMk (⟨h.hom.right.unop, R.op.matchingIndex_hom_left h⟩ :
              (WideSubcategory.mk b₂.obj.right.unop : WideSubcategory R.right) ⟶
                WideSubcategory.mk b₁.obj.right.unop)
            (WideSubcategory.hom_ext _ (congrArg Quiver.Hom.unop (Under.w h.hom))))).op
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj a := ⟨Under.mk a.unop.obj.hom.hom.op, a.unop.obj.hom.property,
        fun h ↦ a.unop.property (congrArg Opposite.unop h)⟩
      map {a₁ a₂} h := ObjectProperty.homMk (Under.homMk h.unop.hom.left.hom.op
        (congrArg Quiver.Hom.op (congrArg (fun k ↦ k.hom) (Over.w h.unop.hom))))
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- For `G_diag = coendRightAdjoint G`, the `R.op`-matching object of `G_diag(F, Y)` at `op j`
is naturally isomorphic to `G(L_j^R(F), Y)`. -/
private def matchingCoendRightIso
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) (F : J ⥤ A) (Y : C) (j : J) :
    R.op.matchingObject (((coendRightAdjoint (J := J) G).obj (op F)).obj Y) (op j) ≅
      (G.obj (op (colimit (rightSieveDiagram F (R.latchingObjects j))))).obj Y :=
  limit.isoLimitCone
    ⟨_, IsLimit.whiskerEquivalence
      (isLimit_mapCone_op_of_isColimit a
        (colimit.isColimit (rightSieveDiagram F (R.latchingObjects j)))
        (fun K ↦ by have := hB K; infer_instance) Y)
      (matchingIndexOpEquivLatchingObjects R j)⟩

private theorem matchingCoendRightIso_inv_π
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) (F : J ⥤ A) (Y : C) (j : J) (b : R.op.MatchingIndex (op j)) :
    (matchingCoendRightIso a hB R F Y j).inv ≫
        limit.π (R.op.matchingDiagram (((coendRightAdjoint (J := J) G).obj (op F)).obj Y) (op j)) b =
      (G.map (colimit.ι (rightSieveDiagram F (R.latchingObjects j))
        ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).app Y :=
  limit.isoLimitCone_inv_π _ b

set_option backward.isDefEq.respectTransparency false in
private theorem matchingMap_comp_matchingCoendRightIso
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) (F : J ⥤ A) (Y : C) (j : J) :
    R.op.matchingMap (((coendRightAdjoint (J := J) G).obj (op F)).obj Y) (op j) ≫
        (matchingCoendRightIso a hB R F Y j).hom =
      (G.map (latchingMap F R j).op).app Y := by
  apply (cancel_mono (matchingCoendRightIso a hB R F Y j).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro b
  rw [R.op.matchingMap_π, Category.assoc, matchingCoendRightIso_inv_π]
  dsimp only [coendRightAdjoint, Functor.comp_map, Functor.op_map, Functor.flip_obj_map]
  rw [← NatTrans.comp_app, ← G.map_comp, ← op_comp, latchingMap_ι]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem matchingLimitMap_comp_matchingCoendRightIso_left
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) {F₁ F₂ : J ⥤ A} (i : F₁ ⟶ F₂) (Y : C) (j : J) :
    matchingLimitMap R.op (((coendRightAdjoint (J := J) G).map i.op).app Y) (op j) ≫
        (matchingCoendRightIso a hB R F₁ Y j).hom =
      (matchingCoendRightIso a hB R F₂ Y j).hom ≫
        (G.map (rightSieveColimitMap i (R.latchingObjects j)).op).app Y := by
  apply (cancel_mono (matchingCoendRightIso a hB R F₁ Y j).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro b
  rw [matchingLimitMap_π, Category.assoc, Category.assoc, matchingCoendRightIso_inv_π]
  have h1 : (G.map (rightSieveColimitMap i (R.latchingObjects j)).op).app Y ≫
      (G.map (colimit.ι (rightSieveDiagram F₁ (R.latchingObjects j))
        ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).app Y =
      (G.map (colimit.ι (rightSieveDiagram F₂ (R.latchingObjects j))
        ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).app Y ≫
        (G.map (i.app b.obj.right.unop).op).app Y := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← G.map_comp, ← G.map_comp, ← op_comp,
      ← op_comp, rightSieveColimitMap_ι]
    rfl
  rw [h1, ← matchingCoendRightIso_inv_π a hB R F₂ Y j b, ← Category.assoc,
    Iso.hom_inv_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem matchingLimitMap_comp_matchingCoendRightIso_right
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) (F : J ⥤ A) {U V : C} (p : U ⟶ V) (j : J) :
    matchingLimitMap R.op (((coendRightAdjoint (J := J) G).obj (op F)).map p) (op j) ≫
        (matchingCoendRightIso a hB R F V j).hom =
      (matchingCoendRightIso a hB R F U j).hom ≫
        (G.obj (op (colimit (rightSieveDiagram F (R.latchingObjects j))))).map p := by
  apply (cancel_mono (matchingCoendRightIso a hB R F V j).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro b
  rw [matchingLimitMap_π, Category.assoc, Category.assoc, matchingCoendRightIso_inv_π]
  have hnat := (G.map (colimit.ι (rightSieveDiagram F (R.latchingObjects j))
    ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).naturality p
  rw [hnat, ← matchingCoendRightIso_inv_π a hB R F U j b, ← Category.assoc, Iso.hom_inv_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Modular pullback cone for the relative matching target of `P.π` at `op j`. -/
private def relativeMatchingPullbackCone
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) {F F' : J ⥤ A} (i : F ⟶ F') {U V : C} (p : U ⟶ V)
    (P : (coendRightAdjoint (J := J) G).PullbackObjObj i p) (j : J) :
    PullbackCone
      ((G.obj (op (pushout (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j))))).map p)
      ((G.map (relativeLatchingMap i R j).op).app V) := by
  let GD := coendRightAdjoint (J := J) G
  let LatPush := pushout (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j))
  have hPushU := isPullback_of_isPushout a hB
    (IsPushout.of_hasPushout (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j))) U
  have hPushV := isPullback_of_isPushout a hB
    (IsPushout.of_hasPushout (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j))) V
  let eF'U := matchingCoendRightIso a hB R F' U j
  let Trel := pullback (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j))
  have hcompat_fst :
      (pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
        P.fst.app (op j)) ≫ (G.map (latchingMap F R j).op).app U =
      (pullback.snd (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫ eF'U.hom) ≫
        (G.map (rightSieveColimitMap i (R.latchingObjects j)).op).app U := by
    calc (pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
            P.fst.app (op j)) ≫ (G.map (latchingMap F R j).op).app U
        = pullback.fst _ _ ≫ (P.fst.app (op j) ≫
            R.op.matchingMap ((GD.obj (op F)).obj U) (op j)) ≫
            (matchingCoendRightIso a hB R F U j).hom := by
          rw [Category.assoc, ← matchingMap_comp_matchingCoendRightIso a hB R F U j,
            ← Category.assoc (P.fst.app (op j))]
      _ = (pullback.fst _ _ ≫ R.op.matchingMap P.pt (op j)) ≫
            matchingLimitMap R.op P.fst (op j) ≫ (matchingCoendRightIso a hB R F U j).hom := by
          rw [matchingSquare R.op P.fst (op j), Category.assoc, ← Category.assoc (pullback.fst _ _)]
      _ = pullback.snd _ _ ≫ (matchingLimitMap R.op P.π (op j) ≫
            matchingLimitMap R.op P.fst (op j)) ≫ (matchingCoendRightIso a hB R F U j).hom := by
          rw [pullback.condition, Category.assoc, Category.assoc]
      _ = pullback.snd _ _ ≫
            matchingLimitMap R.op ((GD.map i.op).app U) (op j) ≫
            (matchingCoendRightIso a hB R F U j).hom := by
          have hm : matchingLimitMap R.op P.π (op j) ≫ matchingLimitMap R.op P.fst (op j) =
              matchingLimitMap R.op ((GD.map i.op).app U) (op j) :=
            (matchingLimitMap_comp (R := R.op) P.π P.fst (op j)).trans
              (congrArg (fun f ↦ matchingLimitMap R.op f (op j)) P.π_fst)
          exact congrArg (fun k ↦ pullback.snd _ _ ≫ k ≫ (matchingCoendRightIso a hB R F U j).hom) hm
      _ = (pullback.snd _ _ ≫ eF'U.hom) ≫
            (G.map (rightSieveColimitMap i (R.latchingObjects j)).op).app U := by
          rw [matchingLimitMap_comp_matchingCoendRightIso_left a hB R i U j, ← Category.assoc]
  let projFst : Trel ⟶ (G.obj (op LatPush)).obj U :=
    hPushU.lift
      (pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
        P.fst.app (op j))
      (pullback.snd (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫ eF'U.hom)
      hcompat_fst
  let projSnd : Trel ⟶ (G.obj (op (F'.obj j))).obj V :=
    pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫ P.snd.app (op j)
  refine PullbackCone.mk projFst projSnd ?_
  apply hPushV.hom_ext
  · rw [Category.assoc, Category.assoc, (G.map (pushout.inl _ _).op).naturality p,
      ← Category.assoc]
    dsimp only [projFst, LatPush]
    rw [hPushU.lift_fst, ← NatTrans.comp_app, ← G.map_comp, ← op_comp]
    have hinl : pushout.inl (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j)) ≫
        relativeLatchingMap i R j = i.app j := pushout.inl_desc _ _ _
    rw [hinl]
    dsimp only [projSnd]
    have hw := NatTrans.congr_app P.isPullback.w (op j)
    dsimp only [NatTrans.comp_app, GD, coendRightAdjoint] at hw
    rw [Category.assoc, Category.assoc, hw]
    rfl
  · rw [Category.assoc, Category.assoc, (G.map (pushout.inr _ _).op).naturality p,
      ← Category.assoc]
    dsimp only [projFst, LatPush]
    rw [hPushU.lift_snd, ← NatTrans.comp_app, ← G.map_comp, ← op_comp]
    have hinr : pushout.inr (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j)) ≫
        relativeLatchingMap i R j = latchingMap F' R j := pushout.inr_desc _ _ _
    rw [hinr]
    dsimp only [projSnd]
    calc (pullback.snd (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
            eF'U.hom) ≫ (G.obj (op (colimit (rightSieveDiagram F' (R.latchingObjects j))))).map p
        = pullback.snd _ _ ≫ matchingLimitMap R.op ((GD.obj (op F')).map p) (op j) ≫
            (matchingCoendRightIso a hB R F' V j).hom := by
          rw [Category.assoc, ← matchingLimitMap_comp_matchingCoendRightIso_right a hB R F' p j]
      _ = pullback.snd _ _ ≫ (matchingLimitMap R.op P.π (op j) ≫
            matchingLimitMap R.op P.snd (op j)) ≫ (matchingCoendRightIso a hB R F' V j).hom := by
          have hm : matchingLimitMap R.op P.π (op j) ≫ matchingLimitMap R.op P.snd (op j) =
              matchingLimitMap R.op ((GD.obj (op F')).map p) (op j) :=
            (matchingLimitMap_comp (R := R.op) P.π P.snd (op j)).trans
              (congrArg (fun f ↦ matchingLimitMap R.op f (op j)) P.π_snd)
          exact congrArg
            (fun k ↦ pullback.snd _ _ ≫ k ≫ (matchingCoendRightIso a hB R F' V j).hom) hm.symm
      _ = (pullback.fst _ _ ≫ R.op.matchingMap P.pt (op j)) ≫
            matchingLimitMap R.op P.snd (op j) ≫ (matchingCoendRightIso a hB R F' V j).hom := by
          have hcond : pullback.snd (R.op.matchingMap P.pt (op j))
                (matchingLimitMap R.op P.π (op j)) ≫ matchingLimitMap R.op P.π (op j) =
              pullback.fst (R.op.matchingMap P.pt (op j))
                (matchingLimitMap R.op P.π (op j)) ≫ R.op.matchingMap P.pt (op j) :=
            pullback.condition.symm
          calc pullback.snd _ _ ≫ (matchingLimitMap R.op P.π (op j) ≫
                  matchingLimitMap R.op P.snd (op j)) ≫ (matchingCoendRightIso a hB R F' V j).hom
              = (pullback.snd _ _ ≫ matchingLimitMap R.op P.π (op j)) ≫
                  matchingLimitMap R.op P.snd (op j) ≫ (matchingCoendRightIso a hB R F' V j).hom := by
                simp only [Category.assoc]
            _ = (pullback.fst _ _ ≫ R.op.matchingMap P.pt (op j)) ≫
                  matchingLimitMap R.op P.snd (op j) ≫ (matchingCoendRightIso a hB R F' V j).hom :=
                congrArg (· ≫ _ ≫ _) hcond
      _ = (pullback.fst _ _ ≫ P.snd.app (op j)) ≫ (G.map (latchingMap F' R j).op).app V := by
          rw [Category.assoc, ← Category.assoc (R.op.matchingMap _ _),
            ← matchingSquare R.op P.snd (op j), Category.assoc,
            matchingMap_comp_matchingCoendRightIso a hB R F' V j, ← Category.assoc]

private theorem relativeMatchingPullbackCone_fst_inl
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) {F F' : J ⥤ A} (i : F ⟶ F') {U V : C} (p : U ⟶ V)
    (P : (coendRightAdjoint (J := J) G).PullbackObjObj i p) (j : J) :
    (relativeMatchingPullbackCone a hB R i p P j).fst ≫
        (G.map (pushout.inl (latchingMap F R j)
          (rightSieveColimitMap i (R.latchingObjects j))).op).app U =
      pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
        P.fst.app (op j) :=
  (isPullback_of_isPushout a hB (IsPushout.of_hasPushout _ _) U).lift_fst _ _ _

private theorem relativeMatchingPullbackCone_fst_inr
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) {F F' : J ⥤ A} (i : F ⟶ F') {U V : C} (p : U ⟶ V)
    (P : (coendRightAdjoint (J := J) G).PullbackObjObj i p) (j : J) :
    (relativeMatchingPullbackCone a hB R i p P j).fst ≫
        (G.map (pushout.inr (latchingMap F R j)
          (rightSieveColimitMap i (R.latchingObjects j))).op).app U =
      pullback.snd (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
        (matchingCoendRightIso a hB R F' U j).hom :=
  (isPullback_of_isPushout a hB (IsPushout.of_hasPushout _ _) U).lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
private def relativeMatchingPullbackConeIsLimit
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) {F F' : J ⥤ A} (i : F ⟶ F') {U V : C} (p : U ⟶ V)
    (P : (coendRightAdjoint (J := J) G).PullbackObjObj i p) (j : J) :
    IsLimit (relativeMatchingPullbackCone a hB R i p P j) := by
  let GD := coendRightAdjoint (J := J) G
  have hPushU := isPullback_of_isPushout a hB
    (IsPushout.of_hasPushout (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j))) U
  let hP_eval : IsPullback (P.fst.app (op j)) (P.snd.app (op j))
      ((GD.obj (op F)).map p |>.app (op j)) (((GD.map i.op).app V).app (op j)) :=
    P.isPullback.map ((evaluation Jᵒᵖ E).obj (op j))
  let eF'U := matchingCoendRightIso a hB R F' U j
  have hfst_inl := relativeMatchingPullbackCone_fst_inl a hB R i p P j
  have hfst_inr := relativeMatchingPullbackCone_fst_inr a hB R i p P j
  refine PullbackCone.isLimitAux' (relativeMatchingPullbackCone a hB R i p P j) fun s ↦ ?_
  let toP : s.pt ⟶ P.pt.obj (op j) :=
    hP_eval.lift (s.fst ≫ (G.map (pushout.inl (latchingMap F R j)
      (rightSieveColimitMap i (R.latchingObjects j))).op).app U) s.snd (by
      dsimp only [GD, coendRightAdjoint]
      have hinl : pushout.inl (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j)) ≫
          relativeLatchingMap i R j = i.app j := pushout.inl_desc _ _ _
      rw [Category.assoc, ← (G.map (pushout.inl _ _).op).naturality p,
        ← Category.assoc, s.condition, Category.assoc, ← NatTrans.comp_app, ← G.map_comp,
        ← op_comp, hinl]
      rfl)
  let toM : s.pt ⟶ R.op.matchingObject ((GD.obj (op F')).obj U) (op j) :=
    s.fst ≫ (G.map (pushout.inr _ _).op).app U ≫ eF'U.inv
  have hlift_cond : toP ≫ R.op.matchingMap P.pt (op j) =
      toM ≫ matchingLimitMap R.op P.π (op j) := by
    apply limit.hom_ext
    intro b
    have hP_eval_b : IsPullback (P.fst.app b.obj.right) (P.snd.app b.obj.right)
        (((GD.obj (op F)).map p).app b.obj.right)
        (((GD.map i.op).app V).app b.obj.right) :=
      P.isPullback.map ((evaluation Jᵒᵖ E).obj b.obj.right)
    apply hP_eval_b.hom_ext
    · have hmp : R.op.matchingMap P.pt (op j) ≫ limit.π (R.op.matchingDiagram P.pt (op j)) b =
          P.pt.map b.obj.hom := R.op.matchingMap_π P.pt (op j) b
      have hmlm : matchingLimitMap R.op P.π (op j) ≫ limit.π (R.op.matchingDiagram P.pt (op j)) b =
          limit.π (R.op.matchingDiagram ((GD.obj (op F')).obj U) (op j)) b ≫ P.π.app b.obj.right :=
        matchingLimitMap_π R.op P.π (op j) b
      have hL : ((toP ≫ R.op.matchingMap P.pt (op j)) ≫
            limit.π (R.op.matchingDiagram P.pt (op j)) b) ≫ P.fst.app b.obj.right =
          (toP ≫ P.pt.map b.obj.hom) ≫ P.fst.app b.obj.right :=
        congrArg (· ≫ P.fst.app b.obj.right)
          ((Category.assoc toP _ _).trans (congrArg (toP ≫ ·) hmp))
      have hR : ((toM ≫ matchingLimitMap R.op P.π (op j)) ≫
            limit.π (R.op.matchingDiagram P.pt (op j)) b) ≫ P.fst.app b.obj.right =
          (toM ≫ limit.π (R.op.matchingDiagram ((GD.obj (op F')).obj U) (op j)) b ≫
            P.π.app b.obj.right) ≫ P.fst.app b.obj.right :=
        congrArg (· ≫ P.fst.app b.obj.right)
          ((Category.assoc toM _ _).trans (congrArg (toM ≫ ·) hmlm))
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [Category.assoc toP, P.fst.naturality b.obj.hom, ← Category.assoc toP, hP_eval.lift_fst]
      have hπf : (P.π.app b.obj.right) ≫ P.fst.app b.obj.right =
          ((GD.map i.op).app U).app b.obj.right := NatTrans.congr_app P.π_fst b.obj.right
      dsimp only [toM]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hπf,
        ← Category.assoc eF'U.inv, matchingCoendRightIso_inv_π]
      dsimp only [GD, coendRightAdjoint, Functor.comp_map, Functor.op_map,
        Functor.flip_obj_map]
      have hrel : (F.map b.obj.hom.unop ≫ pushout.inl (latchingMap F R j)
            (rightSieveColimitMap i (R.latchingObjects j))) =
          (i.app b.obj.right.unop ≫ colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
            ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop ≫
            pushout.inr (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j))) := by
        have h1 := latchingMap_ι F R j
          ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop
        have h2 := rightSieveColimitMap_ι i (R.latchingObjects j)
          ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop
        calc F.map b.obj.hom.unop ≫ pushout.inl _ _
            = (colimit.ι (rightSieveDiagram F (R.latchingObjects j))
                  ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop ≫
                latchingMap F R j) ≫ pushout.inl _ _ := by rw [h1]; rfl
          _ = colimit.ι (rightSieveDiagram F (R.latchingObjects j))
                  ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop ≫
                rightSieveColimitMap i (R.latchingObjects j) ≫ pushout.inr _ _ := by
              rw [Category.assoc, pushout.condition]
          _ = i.app b.obj.right.unop ≫ colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
                  ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop ≫
                pushout.inr _ _ := by rw [← Category.assoc, h2, Category.assoc]; rfl
      apply congrArg (s.fst ≫ ·)
      calc (G.map (pushout.inl (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U ≫
            (G.map (F.map b.obj.hom.unop).op).app U
          = (G.map (F.map b.obj.hom.unop ≫ pushout.inl (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U := by
            rw [op_comp, G.map_comp, NatTrans.comp_app]
        _ = (G.map (i.app b.obj.right.unop ≫
              colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
                ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop ≫
              pushout.inr (latchingMap F R j)
                (rightSieveColimitMap i (R.latchingObjects j))).op).app U := by
            rw [hrel]
        _ = (G.map (pushout.inr (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U ≫
            (G.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
              ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).app U ≫
            (G.map (i.app b.obj.right.unop).op).app U := by
            rw [op_comp, op_comp, G.map_comp, G.map_comp, NatTrans.comp_app, NatTrans.comp_app]
            exact Category.assoc _ _ _
    · have hmp : R.op.matchingMap P.pt (op j) ≫ limit.π (R.op.matchingDiagram P.pt (op j)) b =
          P.pt.map b.obj.hom := R.op.matchingMap_π P.pt (op j) b
      have hmlm : matchingLimitMap R.op P.π (op j) ≫ limit.π (R.op.matchingDiagram P.pt (op j)) b =
          limit.π (R.op.matchingDiagram ((GD.obj (op F')).obj U) (op j)) b ≫ P.π.app b.obj.right :=
        matchingLimitMap_π R.op P.π (op j) b
      have hL : ((toP ≫ R.op.matchingMap P.pt (op j)) ≫
            limit.π (R.op.matchingDiagram P.pt (op j)) b) ≫ P.snd.app b.obj.right =
          (toP ≫ P.pt.map b.obj.hom) ≫ P.snd.app b.obj.right :=
        congrArg (· ≫ P.snd.app b.obj.right)
          ((Category.assoc toP _ _).trans (congrArg (toP ≫ ·) hmp))
      have hR : ((toM ≫ matchingLimitMap R.op P.π (op j)) ≫
            limit.π (R.op.matchingDiagram P.pt (op j)) b) ≫ P.snd.app b.obj.right =
          (toM ≫ limit.π (R.op.matchingDiagram ((GD.obj (op F')).obj U) (op j)) b ≫
            P.π.app b.obj.right) ≫ P.snd.app b.obj.right :=
        congrArg (· ≫ P.snd.app b.obj.right)
          ((Category.assoc toM _ _).trans (congrArg (toM ≫ ·) hmlm))
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [Category.assoc toP, P.snd.naturality b.obj.hom, ← Category.assoc toP, hP_eval.lift_snd]
      have hπs : (P.π.app b.obj.right) ≫ P.snd.app b.obj.right =
          ((GD.obj (op F')).map p).app b.obj.right := NatTrans.congr_app P.π_snd b.obj.right
      dsimp only [toM]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hπs,
        ← Category.assoc eF'U.inv, matchingCoendRightIso_inv_π]
      dsimp only [GD, coendRightAdjoint, Functor.comp_map, Functor.op_map,
        Functor.flip_obj_map]
      have hinr : pushout.inr (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j)) ≫
          relativeLatchingMap i R j = latchingMap F' R j := pushout.inr_desc _ _ _
      have hnat_colim := (G.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
        ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).naturality p
      have hnat_inr := (G.map (pushout.inr (latchingMap F R j)
        (rightSieveColimitMap i (R.latchingObjects j))).op).naturality p
      have hcomp : colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
            ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop ≫
          pushout.inr (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j)) ≫
          relativeLatchingMap i R j = F'.map b.obj.hom.unop := by
        rw [hinr, latchingMap_ι]
        rfl
      have hmaps : (G.map (relativeLatchingMap i R j).op).app V ≫
          (G.map (pushout.inr (latchingMap F R j)
            (rightSieveColimitMap i (R.latchingObjects j))).op).app V ≫
          (G.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
            ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).app V =
          (G.map (F'.map b.obj.hom.unop).op).app V := by
        rw [← hcomp, op_comp, op_comp, G.map_comp, G.map_comp, NatTrans.comp_app, NatTrans.comp_app,
          Category.assoc]
      symm
      calc s.fst ≫
            (G.map (pushout.inr (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U ≫
            (G.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
              ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).app U ≫
            (G.obj (op (F'.obj b.obj.right.unop))).map p
          = s.fst ≫
            (G.map (pushout.inr (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U ≫
            (G.obj (op (colimit (rightSieveDiagram F' (R.latchingObjects j))))).map p ≫
            (G.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
              ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).app V :=
            congrArg (fun k ↦ s.fst ≫ _ ≫ k) hnat_colim.symm
        _ = (s.fst ≫ (G.obj (op (pushout (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))))).map p) ≫
            (G.map (pushout.inr (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app V ≫
            (G.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
              ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).app V := by
            rw [← Category.assoc ((G.map (pushout.inr _ _).op).app U), ← hnat_inr,
              Category.assoc, Category.assoc]
        _ = (s.snd ≫ (G.map (relativeLatchingMap i R j).op).app V) ≫
            (G.map (pushout.inr (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app V ≫
            (G.map (colimit.ι (rightSieveDiagram F' (R.latchingObjects j))
              ((matchingIndexOpEquivLatchingObjects R j).functor.obj b).unop).op).app V :=
            congrArg (· ≫ _ ≫ _) s.condition
        _ = s.snd ≫ (G.map (F'.map b.obj.hom.unop).op).app V :=
            (Category.assoc _ _ _).trans (congrArg (s.snd ≫ ·) hmaps)
  refine ⟨pullback.lift toP toM hlift_cond, ?_, ?_, fun {m} hml hmr ↦ ?_⟩
  · apply hPushU.hom_ext
    · calc (pullback.lift toP toM hlift_cond ≫ (relativeMatchingPullbackCone a hB R i p P j).fst) ≫
              (G.map (pushout.inl (latchingMap F R j)
                (rightSieveColimitMap i (R.latchingObjects j))).op).app U
          = pullback.lift toP toM hlift_cond ≫
              ((relativeMatchingPullbackCone a hB R i p P j).fst ≫
                (G.map (pushout.inl (latchingMap F R j)
                  (rightSieveColimitMap i (R.latchingObjects j))).op).app U) :=
            Category.assoc _ _ _
        _ = pullback.lift toP toM hlift_cond ≫
              (pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
                P.fst.app (op j)) :=
            congrArg (pullback.lift toP toM hlift_cond ≫ ·) hfst_inl
        _ = (pullback.lift toP toM hlift_cond ≫
              pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j))) ≫
              P.fst.app (op j) := (Category.assoc _ _ _).symm
        _ = toP ≫ P.fst.app (op j) := congrArg (· ≫ P.fst.app (op j)) (pullback.lift_fst _ _ _)
        _ = s.fst ≫ (G.map (pushout.inl (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U := hP_eval.lift_fst _ _ _
    · calc (pullback.lift toP toM hlift_cond ≫ (relativeMatchingPullbackCone a hB R i p P j).fst) ≫
              (G.map (pushout.inr (latchingMap F R j)
                (rightSieveColimitMap i (R.latchingObjects j))).op).app U
          = pullback.lift toP toM hlift_cond ≫
              ((relativeMatchingPullbackCone a hB R i p P j).fst ≫
                (G.map (pushout.inr (latchingMap F R j)
                  (rightSieveColimitMap i (R.latchingObjects j))).op).app U) :=
            Category.assoc _ _ _
        _ = pullback.lift toP toM hlift_cond ≫
              (pullback.snd (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
                eF'U.hom) :=
            congrArg (pullback.lift toP toM hlift_cond ≫ ·) hfst_inr
        _ = (pullback.lift toP toM hlift_cond ≫
              pullback.snd (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j))) ≫
              eF'U.hom := (Category.assoc _ _ _).symm
        _ = toM ≫ eF'U.hom := congrArg (· ≫ eF'U.hom) (pullback.lift_snd _ _ _)
        _ = s.fst ≫ (G.map (pushout.inr (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U := by
            dsimp only [toM]
            rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · calc pullback.lift toP toM hlift_cond ≫ (relativeMatchingPullbackCone a hB R i p P j).snd
        = (pullback.lift toP toM hlift_cond ≫
            pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j))) ≫
            P.snd.app (op j) := (Category.assoc _ _ _).symm
      _ = toP ≫ P.snd.app (op j) := congrArg (· ≫ P.snd.app (op j)) (pullback.lift_fst _ _ _)
      _ = s.snd := hP_eval.lift_snd _ _ _
  · let m' : s.pt ⟶ pullback (R.op.matchingMap P.pt (op j))
      (matchingLimitMap R.op P.π (op j)) := m
    show m' = pullback.lift toP toM hlift_cond
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hP_eval.hom_ext
      · rw [hP_eval.lift_fst]
        calc (m ≫ pullback.fst (R.op.matchingMap P.pt (op j))
                (matchingLimitMap R.op P.π (op j))) ≫ P.fst.app (op j)
            = m ≫ (pullback.fst (R.op.matchingMap P.pt (op j))
                (matchingLimitMap R.op P.π (op j)) ≫ P.fst.app (op j)) := Category.assoc _ _ _
          _ = m ≫ ((relativeMatchingPullbackCone a hB R i p P j).fst ≫
                (G.map (pushout.inl (latchingMap F R j)
                  (rightSieveColimitMap i (R.latchingObjects j))).op).app U) :=
              congrArg (m ≫ ·) hfst_inl.symm
          _ = (m ≫ (relativeMatchingPullbackCone a hB R i p P j).fst) ≫
                (G.map (pushout.inl (latchingMap F R j)
                  (rightSieveColimitMap i (R.latchingObjects j))).op).app U :=
              (Category.assoc _ _ _).symm
          _ = s.fst ≫ (G.map (pushout.inl (latchingMap F R j)
                (rightSieveColimitMap i (R.latchingObjects j))).op).app U :=
              congrArg (· ≫ _) hml
      · rw [hP_eval.lift_snd]
        exact (Category.assoc _ _ _).trans hmr
    · rw [pullback.lift_snd]
      apply (cancel_mono eF'U.hom).1
      calc (m ≫ pullback.snd (R.op.matchingMap P.pt (op j))
              (matchingLimitMap R.op P.π (op j))) ≫ eF'U.hom
          = m ≫ (pullback.snd (R.op.matchingMap P.pt (op j))
              (matchingLimitMap R.op P.π (op j)) ≫ eF'U.hom) := Category.assoc _ _ _
        _ = m ≫ ((relativeMatchingPullbackCone a hB R i p P j).fst ≫
              (G.map (pushout.inr (latchingMap F R j)
                (rightSieveColimitMap i (R.latchingObjects j))).op).app U) :=
            congrArg (m ≫ ·) hfst_inr.symm
        _ = (m ≫ (relativeMatchingPullbackCone a hB R i p P j).fst) ≫
              (G.map (pushout.inr (latchingMap F R j)
                (rightSieveColimitMap i (R.latchingObjects j))).op).app U :=
            (Category.assoc _ _ _).symm
        _ = s.fst ≫ (G.map (pushout.inr (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U :=
            congrArg (· ≫ _) hml
        _ = toM ≫ eF'U.hom := by
            dsimp only [toM]
            rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- **Key pullback–latching comparison (HTT Proposition A.2.9.26)**:
For `G_diag = coendRightAdjoint G`, the `R.op`-relative matching map at `op j` of the pullback
comparison `P.π` on `(i : F ⟶ F', p : U ⟶ V)` is isomorphic as an arrow in `E` to the pullback
comparison `Q.π` of `G` on `(relativeLatchingMap i R j, p)`. -/
private def relativeMatchingPullbackArrowIso
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} E]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} (a : B ⊣₂ G)
    (hB : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K))
    (R : ReedyCategory J) {F F' : J ⥤ A} (i : F ⟶ F') {U V : C} (p : U ⟶ V)
    (P : (coendRightAdjoint (J := J) G).PullbackObjObj i p) (j : J) :
    Arrow.mk (relativeMatchingMap R.op P.π (op j)) ≅
      Arrow.mk (Functor.PullbackObjObj.ofHasPullback G (relativeLatchingMap i R j) p).π := by
  let Q := Functor.PullbackObjObj.ofHasPullback G (relativeLatchingMap i R j) p
  let cRel := relativeMatchingPullbackCone a hB R i p P j
  let hcRel := relativeMatchingPullbackConeIsLimit a hB R i p P j
  let codIso : cRel.pt ≅ Q.pt := (limit.isoLimitCone ⟨cRel, hcRel⟩).symm
  have hPushU := isPullback_of_isPushout a hB
    (IsPushout.of_hasPushout (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j))) U
  refine Arrow.isoMk (Iso.refl _) codIso ?_
  apply Q.isPullback.hom_ext
  · change (𝟙 _ ≫ Q.π) ≫ Q.fst = (relativeMatchingMap R.op P.π (op j) ≫ codIso.hom) ≫ Q.fst
    have h1 : codIso.hom ≫ Q.fst = cRel.fst :=
      limit.isoLimitCone_inv_π ⟨cRel, hcRel⟩ WalkingCospan.left
    have hR : (relativeMatchingMap R.op P.π (op j) ≫ codIso.hom) ≫ Q.fst =
        relativeMatchingMap R.op P.π (op j) ≫ cRel.fst :=
      (Category.assoc _ _ _).trans (congrArg (relativeMatchingMap R.op P.π (op j) ≫ ·) h1)
    refine ((congrArg (· ≫ Q.fst) (Category.id_comp Q.π)).trans Q.π_fst).trans
      (Eq.trans ?_ hR.symm)
    apply hPushU.hom_ext
    · have hinl : pushout.inl (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j)) ≫
          relativeLatchingMap i R j = i.app j := pushout.inl_desc _ _ _
      have h0 : (G.map (relativeLatchingMap i R j).op).app U ≫
            (G.map (pushout.inl (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U =
          (G.map (i.app j).op).app U := by
        rw [← NatTrans.comp_app, ← G.map_comp, ← op_comp, hinl]
      have h1' : (G.map (i.app j).op).app U = P.π.app (op j) ≫ P.fst.app (op j) :=
        (NatTrans.congr_app P.π_fst (op j)).symm
      have h2' : P.π.app (op j) ≫ P.fst.app (op j) =
          (relativeMatchingMap R.op P.π (op j) ≫
            pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j))) ≫
            P.fst.app (op j) :=
        congrArg (· ≫ P.fst.app (op j)) (relativeMatchingMap_fst R.op P.π (op j)).symm
      have h3' : relativeMatchingMap R.op P.π (op j) ≫
            (pullback.fst (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
              P.fst.app (op j)) =
          relativeMatchingMap R.op P.π (op j) ≫ cRel.fst ≫
            (G.map (pushout.inl (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U :=
        congrArg (relativeMatchingMap R.op P.π (op j) ≫ ·)
          (relativeMatchingPullbackCone_fst_inl a hB R i p P j).symm
      exact h0.trans (h1'.trans (h2'.trans ((Category.assoc _ _ _).trans
        (h3'.trans (Category.assoc _ _ _).symm))))
    · have hinr : pushout.inr (latchingMap F R j) (rightSieveColimitMap i (R.latchingObjects j)) ≫
          relativeLatchingMap i R j = latchingMap F' R j := pushout.inr_desc _ _ _
      have h0 : (G.map (relativeLatchingMap i R j).op).app U ≫
            (G.map (pushout.inr (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U =
          (G.map (latchingMap F' R j).op).app U := by
        rw [← NatTrans.comp_app, ← G.map_comp, ← op_comp, hinr]
      have h1' : (G.map (latchingMap F' R j).op).app U =
          R.op.matchingMap (((coendRightAdjoint (J := J) G).obj (op F')).obj U) (op j) ≫
            (matchingCoendRightIso a hB R F' U j).hom :=
        (matchingMap_comp_matchingCoendRightIso a hB R F' U j).symm
      have h2' : R.op.matchingMap (((coendRightAdjoint (J := J) G).obj (op F')).obj U) (op j) ≫
            (matchingCoendRightIso a hB R F' U j).hom =
          (relativeMatchingMap R.op P.π (op j) ≫
            pullback.snd (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j))) ≫
            (matchingCoendRightIso a hB R F' U j).hom :=
        congrArg (· ≫ (matchingCoendRightIso a hB R F' U j).hom)
          (relativeMatchingMap_snd R.op P.π (op j)).symm
      have h3' : relativeMatchingMap R.op P.π (op j) ≫
            (pullback.snd (R.op.matchingMap P.pt (op j)) (matchingLimitMap R.op P.π (op j)) ≫
              (matchingCoendRightIso a hB R F' U j).hom) =
          relativeMatchingMap R.op P.π (op j) ≫ cRel.fst ≫
            (G.map (pushout.inr (latchingMap F R j)
              (rightSieveColimitMap i (R.latchingObjects j))).op).app U :=
        congrArg (relativeMatchingMap R.op P.π (op j) ≫ ·)
          (relativeMatchingPullbackCone_fst_inr a hB R i p P j).symm
      exact h0.trans (h1'.trans (h2'.trans ((Category.assoc _ _ _).trans
        (h3'.trans (Category.assoc _ _ _).symm))))
  · change (𝟙 _ ≫ Q.π) ≫ Q.snd = (relativeMatchingMap R.op P.π (op j) ≫ codIso.hom) ≫ Q.snd
    have h2 : codIso.hom ≫ Q.snd = cRel.snd :=
      limit.isoLimitCone_inv_π ⟨cRel, hcRel⟩ WalkingCospan.right
    have hR : (relativeMatchingMap R.op P.π (op j) ≫ codIso.hom) ≫ Q.snd =
        relativeMatchingMap R.op P.π (op j) ≫ cRel.snd :=
      (Category.assoc _ _ _).trans (congrArg (relativeMatchingMap R.op P.π (op j) ≫ ·) h2)
    refine ((congrArg (· ≫ Q.snd) (Category.id_comp Q.π)).trans Q.π_snd).trans
      (Eq.trans ?_ hR.symm)
    change _ = relativeMatchingMap R.op P.π (op j) ≫ pullback.fst _ _ ≫ P.snd.app (op j)
    rw [relativeMatchingMap_fst_assoc]
    exact (NatTrans.congr_app P.π_snd (op j)).symm

/-- **Reedy Coend Left Quillen Bifunctor Theorem** (HTT Proposition A.2.9.26 for `ℕ`-graded Reedy
categories): if `B : A ⥤ E ⥤ C` is a left Quillen bifunctor with both parametrized right adjoints
`a : B ⊣₂ G` and `b : B.flip ⊣₂ H`, then `coendBifunctor B : (J ⥤ A) ⥤ (Jᵒᵖ ⥤ E) ⥤ C` is a left
Quillen bifunctor for `reedyModelCategory N` and `reedyModelCategory N.op`. -/
theorem isLeftQuillenBifunctor_coendBifunctor (N : NatReedy J R)
    [ModelCategory A] [ModelCategory E] [ModelCategory C]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    [HasLimitsOfSize.{0, 0} E] [HasColimitsOfSize.{0, 0} E]
    [HasColimitsOfSize.{0, 0} C]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} {H : Eᵒᵖ ⥤ C ⥤ A}
    (a : B ⊣₂ G) (b : B.flip ⊣₂ H) (hB : IsLeftQuillenBifunctor B) :
    letI := reedyModelCategory N (A := A)
    letI := reedyModelCategory N.op (A := E)
    IsLeftQuillenBifunctor (coendBifunctor (J := J) B) := by
  let : ModelCategory (J ⥤ A) := reedyModelCategory N (A := A)
  let : ModelCategory (Jᵒᵖ ⥤ E) := reedyModelCategory N.op (A := E)
  rw [(leftQuillenBifunctor_iff_pullbackComparisons
    (coendParametrizedAdjunction (J := J) a)
    (coendFlipParametrizedAdjunction (J := J) b)).1]
  have hG : PullbackComparisonModelAxiom G :=
    (pushoutProductModelAxiom_iff_pullbackComparison a).1 hB.2.2
  intro F F' U V i p P hi hp
  have hQ (j : J) :=
    hG (relativeLatchingMap i R j) p
      (Functor.PullbackObjObj.ofHasPullback G (relativeLatchingMap i R j) p)
      (((cofibration_iff i).1 hi) j) hp
  have hB0 : ∀ K : E, PreservesColimitsOfSize.{0, 0} (B.flip.obj K) :=
    fun K ↦ (b.adj K).leftAdjoint_preservesColimits
  have hfib : Fibration P.π := (fibration_iff P.π).2 fun j ↦ by
    have e := relativeMatchingPullbackArrowIso a hB0 R i p P j.unop
    exact (fibration_iff _).2 (((fibrations E).arrow_mk_iso_iff e).2 ((fibration_iff _).1 (hQ j.unop).1))
  refine ⟨hfib, fun hw ↦ ?_⟩
  have htriv : ∀ j : Jᵒᵖ, trivialFibrations E (relativeMatchingMap R.op P.π j) := fun j ↦ by
    have e := relativeMatchingPullbackArrowIso a hB0 R i p P j.unop
    refine ((trivialFibrations E).arrow_mk_iso_iff e).2 ((hQ j.unop).2 ?_)
    rcases hw with hiw | hpw
    · have ht := (reedyTrivialCofibration_iff N i).1
        ⟨(cofibration_iff i).1 hi, (weakEquivalence_iff i).1 hiw⟩ j.unop
      exact Or.inl ((mem_trivialCofibrations_iff _).1 ht).2
    · exact Or.inr hpw
  have ⟨hf', hw'⟩ := (reedyTrivialFibration_iff N.op P.π).2 htriv
  exact ⟨hf', hw'⟩

/-- Uncurried (HTT Definition A.3.1.1) form of `isLeftQuillenBifunctor_coendBifunctor`. -/
theorem isLeftQuillenProductBifunctor_coendBifunctor (N : NatReedy J R)
    [ModelCategory A] [ModelCategory E] [ModelCategory C]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    [HasLimitsOfSize.{0, 0} E] [HasColimitsOfSize.{0, 0} E]
    [HasColimitsOfSize.{0, 0} C]
    {B : A ⥤ E ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ E} {H : Eᵒᵖ ⥤ C ⥤ A}
    (a : B ⊣₂ G) (b : B.flip ⊣₂ H) (hB : IsLeftQuillenBifunctor B) :
    letI := reedyModelCategory N (A := A)
    letI := reedyModelCategory N.op (A := E)
    IsLeftQuillenProductBifunctor.{v₃} (Functor.uncurry.obj (coendBifunctor (J := J) B)) := by
  let := reedyModelCategory N (A := A)
  let := reedyModelCategory N.op (A := E)
  exact (isLeftQuillenBifunctor_iff_uncurry _).1
    (isLeftQuillenBifunctor_coendBifunctor N a b hB)

end CoendBifunctor

/-! ## Section 4: HTT Example A.2.9.28

Let `A` be a simplicial model category (with small limits and colimits). The coend
`∫_Δ : Fun(Δ, A) × Fun(Δᵒᵖ, Set_Δ) → A` is a left Quillen bifunctor with respect to the Reedy
model structures. In particular, fixing a Reedy cofibrant cosimplicial object `X• ∈ Fun(Δ, A)`
determines a left Quillen functor from bisimplicial sets (with the Reedy = injective model
structure of HTT Example A.2.9.21) to `A`.
-/

section ExampleA2928

open SSet

universe s

variable {A : Type u₁} [Category.{v₁} A] [EnrichedOrdinaryCategory SSet.{s} A]

/-- The cosimplicial × bisimplicial coend bifunctor
`∫_Δ : (SimplexCategory ⥤ A) ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ⥤ A`
associated to enriched tensors `T : EnrichedTensors SSet.{s} A`. -/
def cosimplicialCoendBifunctor [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A) :
    (SimplexCategory ⥤ A) ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ⥤ A :=
  coendBifunctor (J := SimplexCategory) T.tensorBifunctor

/-- The right adjoint `Y ↦ (op [n] ↦ Map_A(Xⁿ, Y))` to `K ↦ ∫_Δ (X•, K)`. -/
def cosimplicialSingular (X : SimplexCategory ⥤ A) :
    A ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
  (coendRightAdjoint (J := SimplexCategory) (eHomFunctor SSet.{s} A)).obj (op X)

/-- The adjunction `∫_Δ (X•, -) ⊣ (Y ↦ Map_A(X•, Y))` for any cosimplicial object `X•`. -/
def cosimplicialCoendAdjunction [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A)
    (X : SimplexCategory ⥤ A) :
    (cosimplicialCoendBifunctor T).obj X ⊣ cosimplicialSingular X :=
  (coendParametrizedAdjunction (J := SimplexCategory) T.tensorHomAdjunction).adj X

/-- **Comparison with HTT Example A.2.9.21**: on bisimplicial sets `SimplexCategoryᵒᵖ ⥤ SSet.{s}`,
the Reedy model structure `reedyModelCategory simplexOpNatReedy` (for Kan–Quillen on `SSet.{s}`)
coincides with the injective model structure (same cofibrations, fibrations, and weak
equivalences). -/
theorem bisimplicialReedyModelCategory_eq_injective :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexOpNatReedy (A := SSet.{s})
    cofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
        injectiveCofibrations SimplexCategoryᵒᵖ SSet.{s} ∧
      fibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
        injectiveFibrations SimplexCategoryᵒᵖ SSet.{s} ∧
      weakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
        diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{s} := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyModelCategory simplexOpNatReedy (A := SSet.{s})
  have hc : cofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
      injectiveCofibrations SimplexCategoryᵒᵖ SSet.{s} := by
    ext X Y f
    change reedyCofibrations simplexReedyCategory.op SSet.{s} f ↔ _
    rw [BisimplicialReedy.injectiveCofibrations_iff_mono,
      BisimplicialReedy.mono_iff_literalRelativeLatching_mono]
    constructor
    · intro h n
      exact (SSet.modelCategoryQuillen.cofibration_iff _).1 (h (op ⦋n⦌))
    · intro h j
      exact (SSet.modelCategoryQuillen.cofibration_iff _).2 (h j.unop.len)
  have hw : weakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
      diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{s} := rfl
  have hf : fibrations (SimplexCategoryᵒᵖ ⥤ SSet.{s}) =
      injectiveFibrations SimplexCategoryᵒᵖ SSet.{s} := by
    let M₀ : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
      reedyModelCategory simplexOpNatReedy (A := SSet.{s})
    have hrlp1 : (@trivialCofibrations _ _ M₀.categoryWithCofibrations
          M₀.categoryWithWeakEquivalences).rlp =
        @fibrations _ _ M₀.categoryWithFibrations := by
      let := M₀
      exact trivialCofibrations_rlp (SimplexCategoryᵒᵖ ⥤ SSet.{s})
    obtain ⟨M, hcM, hfM, hwM, _, _⟩ := BisimplicialReedy.exists_bisimplicialReedyInjectiveModel.{s}
    have htc : @trivialCofibrations _ _ M₀.categoryWithCofibrations
          M₀.categoryWithWeakEquivalences =
        @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences := by
      ext X Y f
      have hcf := congrArg (fun P : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ↦ P f) hc
      have hwf := congrArg (fun P : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ↦ P f) hw
      have hcMf := congrArg (fun P : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ↦ P f) hcM
      have hwMf := congrArg (fun P : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ↦ P f) hwM
      exact and_congr (iff_of_eq (hcf.trans hcMf.symm)) (iff_of_eq (hwf.trans hwMf.symm))
    have hrlp2 : (@trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences).rlp =
        @fibrations _ _ M.categoryWithFibrations := by
      let := M
      exact trivialCofibrations_rlp (SimplicialObject SSet.{s})
    exact hrlp1.symm.trans ((congrArg MorphismProperty.rlp htc).trans (hrlp2.trans hfM))
  exact ⟨hc, hf, hw⟩

/-- **HTT Example A.2.9.28 (Part 1)**: For any simplicial model category `A` (formulated via
`IsEnrichedModelCategory SSet.{s} A`, equivalent to `IsSimplicialModelCategory.{s} A`), the coend
bifunctor `∫_Δ : (SimplexCategory ⥤ A) ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ⥤ A` is a left Quillen
bifunctor for the Reedy model structures. -/
theorem isLeftQuillenBifunctor_cosimplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexNatReedy (A := A)
    letI := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
    IsLeftQuillenBifunctor (cosimplicialCoendBifunctor T) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  obtain ⟨R⟩ := hA.cotensored
  exact isLeftQuillenBifunctor_coendBifunctor simplexNatReedy
    T.tensorHomAdjunction (R.tensorCotensorBifunctorAdjunction T) (hA.tensor T)

/-- Uncurried (product-bifunctor) form of HTT Example A.2.9.28. -/
theorem isLeftQuillenProductBifunctor_cosimplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexNatReedy (A := A)
    letI := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
    IsLeftQuillenProductBifunctor.{v₁} (Functor.uncurry.obj (cosimplicialCoendBifunctor T)) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let := reedyModelCategory simplexNatReedy (A := A)
  let := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
  exact (isLeftQuillenBifunctor_iff_uncurry _).1
    (isLeftQuillenBifunctor_cosimplicialCoend hA T)

/-- Variant of HTT Example A.2.9.28 taking `IsSimplicialModelCategory.{s} A` directly. -/
theorem isLeftQuillenBifunctor_cosimplicialCoend_of_isSimplicialModelCategory [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : IsSimplicialModelCategory.{s} A) (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexNatReedy (A := A)
    letI := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
    IsLeftQuillenBifunctor (cosimplicialCoendBifunctor T) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}
  exact isLeftQuillenBifunctor_cosimplicialCoend
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA) T

/-- **HTT Example A.2.9.28 (Part 2)**: Fixing a Reedy cofibrant cosimplicial object
`X• : SimplexCategory ⥤ A` determines a Quillen adjunction
`∫_Δ (X•, -) ⊣ (Y ↦ Map_A(X•, Y))` from bisimplicial sets (with the Reedy = injective model
structure) to `A`. -/
theorem isQuillenAdjunction_cosimplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A)
    (X : SimplexCategory ⥤ A)
    (hX : letI := reedyModelCategory simplexNatReedy (A := A); IsCofibrant X) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
    IsQuillenAdjunction (cosimplicialCoendAdjunction T X) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : ModelCategory (SimplexCategory ⥤ A) := reedyModelCategory simplexNatReedy (A := A)
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyModelCategory simplexOpNatReedy (A := SSet.{s})
  have : IsCofibrant X := hX
  have hB := isLeftQuillenBifunctor_cosimplicialCoend hA T
  refine ⟨fun K L g hg ↦ ?_, fun K L g hg ↦ ?_⟩
  · exact (cofibration_iff _).1 (hB.map_cofibration X g ((cofibration_iff g).2 hg)).1
  · obtain ⟨hgc, hgw⟩ := (mem_trivialCofibrations_iff g).1 hg
    exact (hB.map_cofibration X g hgc).2 hgw

end ExampleA2928

/-! ## Section 5: HTT Example A.2.9.29

For any simplicial model category `A`:
1. The coend `∫_{Δᵒᵖ} : Fun(Δᵒᵖ, A) × Fun(Δ, Set_Δ) → A` is a left Quillen bifunctor for the
   Reedy model structures.
2. The standard cosimplicial simplex `Δ• : Δ ⥤ Set_Δ` is Reedy cofibrant and
   `Δ• → 1` is a weak equivalence (so `Δ•` is a Reedy cofibrant replacement of `1`).
3. `X• ↦ ∫_{Δᵒᵖ}(X•, 1)` is naturally isomorphic to `colim X•`, which is left Quillen for the
   projective model structure on `Fun(Δᵒᵖ, A)` but NOT for the Reedy model structure (witnessed
   explicitly on `A = Set_Δ`).
4. Geometric realization `|X•| = ∫_{Δᵒᵖ}(X•, Δ•)` is a left Quillen functor for the Reedy model
   structure on `Fun(Δᵒᵖ, A)`.
-/

section ExampleA2929

open SSet MonoidalCategory
open scoped MonoidalClosed

universe s

variable {A : Type u₁} [Category.{v₁} A] [EnrichedOrdinaryCategory SSet.{s} A]

/-- The simplicial × cosimplicial coend bifunctor
`∫_{Δᵒᵖ} : (SimplexCategoryᵒᵖ ⥤ A) ⥤ (SimplexCategory ⥤ SSet.{s}) ⥤ A`,
sending `(X•, K•)` to `∫^{[n]} X_n ⊗ K^n`. -/
def simplicialCoendBifunctor [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A) :
    (SimplexCategoryᵒᵖ ⥤ A) ⥤ (SimplexCategory ⥤ SSet.{s}) ⥤ A :=
  (coendBifunctor (J := SimplexCategory) T.tensorBifunctor.flip).flip

/-- The right adjoint `Y ↦ (op [n] ↦ Y^{K^n})` to `X• ↦ ∫_{Δᵒᵖ}(X•, K•)`. -/
def simplicialCotensorDiagram (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (K : SimplexCategory ⥤ SSet.{s}) :
    A ⥤ (SimplexCategoryᵒᵖ ⥤ A) :=
  (coendRightAdjoint (J := SimplexCategory) (R.cotensorBifunctor T)).obj (op K)

/-- The adjunction `∫_{Δᵒᵖ}(-, K•) ⊣ (Y ↦ Y^{K•})` for any cosimplicial simplicial set `K•`. -/
def simplicialCoendAdjunction [HasColimitsOfSize.{0, 0} A]
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (K : SimplexCategory ⥤ SSet.{s}) :
    (simplicialCoendBifunctor T).flip.obj K ⊣ simplicialCotensorDiagram T R K :=
  (coendParametrizedAdjunction (J := SimplexCategory) (R.tensorCotensorBifunctorAdjunction T)).adj K

/-- **Geometric realization** `|X•| = ∫_{Δᵒᵖ}(X•, Δ•)` of a simplicial object in `A`. -/
def geometricRealization [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A) :
    (SimplexCategoryᵒᵖ ⥤ A) ⥤ A :=
  (simplicialCoendBifunctor T).flip.obj SSet.stdSimplex.{s}

/-- The adjunction `|·| ⊣ (Y ↦ Y^{Δ•})` for geometric realization. -/
def geometricRealizationAdjunction [HasColimitsOfSize.{0, 0} A]
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A) :
    geometricRealization T ⊣ simplicialCotensorDiagram T R SSet.stdSimplex.{s} :=
  simplicialCoendAdjunction T R SSet.stdSimplex.{s}

/-- **HTT Example A.2.9.29 (Part 1)**: The coend bifunctor
`∫_{Δᵒᵖ} : (SimplexCategoryᵒᵖ ⥤ A) ⥤ (SimplexCategory ⥤ SSet.{s}) ⥤ A` is a left Quillen
bifunctor for the Reedy model structures. -/
theorem isLeftQuillenBifunctor_simplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexOpNatReedy (A := A)
    letI := reedyModelCategory simplexNatReedy (A := SSet.{s})
    IsLeftQuillenBifunctor (simplicialCoendBifunctor T) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let := reedyModelCategory simplexOpNatReedy (A := A)
  let := reedyModelCategory simplexNatReedy (A := SSet.{s})
  obtain ⟨R⟩ := hA.cotensored
  exact isLeftQuillenBifunctor_flip.2 <|
    isLeftQuillenBifunctor_coendBifunctor simplexNatReedy
      (R.tensorCotensorBifunctorAdjunction T) T.tensorHomAdjunction
      (isLeftQuillenBifunctor_flip.2 (hA.tensor T))

/-- Uncurried (product-bifunctor) form of `isLeftQuillenBifunctor_simplicialCoend`. -/
theorem isLeftQuillenProductBifunctor_simplicialCoend [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexOpNatReedy (A := A)
    letI := reedyModelCategory simplexNatReedy (A := SSet.{s})
    IsLeftQuillenProductBifunctor.{v₁} (Functor.uncurry.obj (simplicialCoendBifunctor T)) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let := reedyModelCategory simplexOpNatReedy (A := A)
  let := reedyModelCategory simplexNatReedy (A := SSet.{s})
  exact (isLeftQuillenBifunctor_iff_uncurry _).1
    (isLeftQuillenBifunctor_simplicialCoend hA T)

/-- **HTT Example A.2.9.29 (Part 2a)**: `Δ• : SimplexCategory ⥤ SSet.{s}` is Reedy cofibrant
in `reedyModelCategory simplexNatReedy`. -/
theorem isCofibrant_stdSimplex_reedy :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexNatReedy (A := SSet.{s})
    IsCofibrant SSet.stdSimplex.{s} := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
    reedyModelCategory simplexNatReedy (A := SSet.{s})
  exact ⟨fun n ↦ stdSimplex_relativeLatching_cofibration.{s} n.len⟩

/-- **HTT Example A.2.9.29 (Part 2b)**: The canonical augmentation `Δ• ⟶ 1` is a weak equivalence
in `reedyModelCategory simplexNatReedy`, so `Δ•` is a Reedy cofibrant replacement of `1`. -/
theorem weakEquivalence_simplexTerminalAugmentation_reedy :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexNatReedy (A := SSet.{s})
    WeakEquivalence simplexTerminalAugmentation.{s} := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
    reedyModelCategory simplexNatReedy (A := SSet.{s})
  exact (weakEquivalence_iff _).2 stdSimplex_terminalAugmentation_weakEquivalence.{s}

private theorem eHomEquiv_comp_eq_whiskerLeft {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{s} (f ≫ g) = eHomEquiv SSet.{s} f ≫ eHomWhiskerLeft SSet.{s} X g := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc,
    ← tensorHom_def_assoc, unitors_inv_equal]

private theorem eId_comp_eHomWhiskerLeft {X Y : A} (g : X ⟶ Y) :
    eId SSet.{s} X ≫ eHomWhiskerLeft SSet.{s} X g = eHomEquiv SSet.{s} g := by
  rw [← eHomEquiv_id, ← eHomEquiv_comp_eq_whiskerLeft, Category.id_comp]

/-- Tensoring with the terminal simplicial set `Δ[0]` is naturally isomorphic to the identity
functor on `A`. -/
def tensorTerminalIso (T : EnrichedTensors SSet.{s} A) :
    T.tensorBifunctor.flip.obj Δ[0] ≅ 𝟭 A := by
  let e₀ : Δ[0] ≅ 𝟙_ SSet.{s} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let hX (X : A) : T.tensor X Δ[0] ⟶ X :=
    (T.homEquiv X Δ[0] X).symm (e₀.hom ≫ eId SSet.{s} X)
  let iX (X : A) : X ⟶ T.tensor X Δ[0] :=
    (eHomEquiv SSet.{s}).symm (e₀.inv ≫ T.unit X Δ[0])
  refine NatIso.ofComponents (fun X ↦
    { hom := hX X
      inv := iX X
      hom_inv_id := by
        apply (T.homEquiv X Δ[0] (T.tensor X Δ[0])).injective
        change T.homEquiv X Δ[0] (T.tensor X Δ[0]) (hX X ≫ iX X) =
          T.homEquiv X Δ[0] (T.tensor X Δ[0]) (𝟙 (T.tensor X Δ[0]))
        rw [T.homEquiv_apply, T.homEquiv_apply, eHomWhiskerLeft_id, Category.comp_id,
          eHomWhiskerLeft_comp SSet.{s} X (hX X) (iX X), ← Category.assoc, ← T.homEquiv_apply,
          show T.homEquiv X Δ[0] X (hX X) = e₀.hom ≫ eId SSet.{s} X from Equiv.apply_symm_apply _ _,
          Category.assoc, eId_comp_eHomWhiskerLeft,
          show eHomEquiv SSet.{s} (iX X) = e₀.inv ≫ T.unit X Δ[0] from Equiv.apply_symm_apply _ _,
          Iso.hom_inv_id_assoc]
      inv_hom_id := by
        apply (eHomEquiv SSet.{s}).injective
        change eHomEquiv SSet.{s} (iX X ≫ hX X) = eHomEquiv SSet.{s} (𝟙 X)
        rw [eHomEquiv_id, eHomEquiv_comp_eq_whiskerLeft (iX X) (hX X),
          show eHomEquiv SSet.{s} (iX X) = e₀.inv ≫ T.unit X Δ[0] from Equiv.apply_symm_apply _ _,
          Category.assoc, ← T.homEquiv_apply,
          show T.homEquiv X Δ[0] X (hX X) = e₀.hom ≫ eId SSet.{s} X from Equiv.apply_symm_apply _ _,
          Iso.inv_hom_id_assoc] })
    (fun {X Y} f ↦ by
      apply (T.homEquiv X Δ[0] Y).injective
      change T.homEquiv X Δ[0] Y (T.coefficientMap f Δ[0] ≫ hX Y) =
        T.homEquiv X Δ[0] Y (hX X ≫ f)
      rw [T.homEquiv_coefficientMap_comp,
        show T.homEquiv Y Δ[0] Y (hX Y) = e₀.hom ≫ eId SSet.{s} Y from Equiv.apply_symm_apply _ _,
        T.homEquiv_naturality,
        show T.homEquiv X Δ[0] X (hX X) = e₀.hom ≫ eId SSet.{s} X from Equiv.apply_symm_apply _ _]
      change e₀.hom ≫ eId SSet.{s} Y ≫ eHomWhiskerRight SSet.{s} f Y =
        e₀.hom ≫ eId SSet.{s} X ≫ eHomWhiskerLeft SSet.{s} X f
      rw [eId_comp_eHomWhiskerLeft]
      congr 1
      rw [← eHomEquiv_id, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
        ← tensorHom_def'_assoc, ← eHomEquiv_comp, Category.comp_id])

/-- **HTT Example A.2.9.29 (Part 3a)**: The functor `X• ↦ ∫_{Δᵒᵖ}(X•, 1)` is naturally
isomorphic to `colim : (SimplexCategoryᵒᵖ ⥤ A) ⥤ A`. -/
def simplicialCoendTerminalIso [HasColimitsOfSize.{0, 0} A] (T : EnrichedTensors SSet.{s} A) :
    (simplicialCoendBifunctor T).flip.obj simplexTerminalDiagram.{s} ≅ colim :=
  NatIso.ofComponents
    (fun X ↦
      { hom := coend.desc
          (fun n ↦ (tensorTerminalIso T).hom.app (X.obj (op n)) ≫ colimit.ι X (op n))
          (fun m n f ↦ by
            dsimp only [coendIntegrand, Functor.comp_obj, Functor.comp_map, Functor.flip_obj_obj,
              Functor.flip_obj_map]
            have h1 : simplexTerminalDiagram.{s}.map f = 𝟙 Δ[0] :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            have hmid : (T.tensorBifunctor.flip.map (simplexTerminalDiagram.{s}.map f)).app
                (X.obj (op n)) = 𝟙 _ := by
              rw [h1]
              exact congrArg (fun α ↦ α.app (X.obj (op n))) (T.tensorBifunctor.flip.map_id Δ[0])
            rw [hmid]
            dsimp only [simplexTerminalDiagram, Functor.const_obj_obj]
            erw [Category.id_comp]
            rw [← Category.assoc]
            have hnat := (tensorTerminalIso T).hom.naturality (X.map f.op)
            dsimp only [Functor.id_map, Functor.flip_obj_map] at hnat
            rw [hnat, Category.assoc, colimit.w])
        inv := colimit.desc X
          { pt := coend (coendIntegrand T.tensorBifunctor.flip simplexTerminalDiagram.{s} X)
            ι :=
              { app n := (tensorTerminalIso T).inv.app (X.obj n) ≫
                  coend.ι (coendIntegrand T.tensorBifunctor.flip simplexTerminalDiagram.{s} X) n.unop
                naturality {m n} f := by
                  dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
                  rw [Category.comp_id, ← Category.assoc]
                  have hnat := (tensorTerminalIso T).inv.naturality (X.map f)
                  dsimp only [Functor.id_map] at hnat
                  rw [hnat, Category.assoc]
                  have hcond := coend.condition
                    (coendIntegrand T.tensorBifunctor.flip simplexTerminalDiagram.{s} X) f.unop
                  have h1 : simplexTerminalDiagram.{s}.map f.unop = 𝟙 Δ[0] :=
                    stdSimplex.isTerminalObj₀.hom_ext _ _
                  have hmid : (T.tensorBifunctor.flip.map
                      (simplexTerminalDiagram.{s}.map f.unop)).app (X.obj m) = 𝟙 _ := by
                    rw [h1]
                    exact congrArg (fun α ↦ α.app (X.obj m)) (T.tensorBifunctor.flip.map_id Δ[0])
                  have hcond' : (T.tensorBifunctor.flip.obj Δ[0]).map (X.map f) ≫
                        coend.ι (coendIntegrand T.tensorBifunctor.flip
                          simplexTerminalDiagram.{s} X) n.unop =
                      coend.ι (coendIntegrand T.tensorBifunctor.flip
                          simplexTerminalDiagram.{s} X) m.unop := by
                    have hc : (T.tensorBifunctor.flip.obj Δ[0]).map (X.map f) ≫
                          coend.ι (coendIntegrand T.tensorBifunctor.flip
                            simplexTerminalDiagram.{s} X) n.unop =
                        (T.tensorBifunctor.flip.map (simplexTerminalDiagram.{s}.map f.unop)).app
                            (X.obj m) ≫
                          coend.ι (coendIntegrand T.tensorBifunctor.flip
                            simplexTerminalDiagram.{s} X) m.unop := hcond
                    rw [hmid, Category.id_comp] at hc
                    exact hc
                  exact congrArg ((tensorTerminalIso T).inv.app (X.obj m) ≫ ·) hcond' } }
        hom_inv_id := by
          refine coend.hom_ext
            (F := coendIntegrand T.tensorBifunctor.flip simplexTerminalDiagram.{s} X) fun n ↦ ?_
          erw [coend.ι_desc_assoc, Category.assoc, colimit.ι_desc, Category.comp_id]
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ coend.ι (coendIntegrand T.tensorBifunctor.flip
                simplexTerminalDiagram.{s} X) n)
              (Iso.hom_inv_id_app (tensorTerminalIso T) (X.obj (op n)))).trans
              (Category.id_comp _))
        inv_hom_id := by
          apply colimit.hom_ext
          intro n
          erw [colimit.ι_desc_assoc, Category.comp_id]
          dsimp only
          rw [Category.assoc, coend.ι_desc, ← Category.assoc, Iso.inv_hom_id_app]
          exact Category.id_comp _ })
    (fun {X Y} f ↦ by
      refine coend.hom_ext
        (F := coendIntegrand T.tensorBifunctor.flip simplexTerminalDiagram.{s} X) fun n ↦ ?_
      dsimp only [simplicialCoendBifunctor, coendBifunctor, Functor.flip_obj_map,
        Functor.flip_map_app]
      rw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc, Category.assoc,
        colimit.ι_map]
      dsimp only [coendIntegrandMapRight, simplexTerminalDiagram, Functor.const_obj_obj,
        Functor.flip_obj_map]
      have hnat := (tensorTerminalIso T).hom.naturality (f.app (op n))
      dsimp only [Functor.id_map, Functor.flip_obj_map] at hnat
      rw [← Category.assoc, hnat, Category.assoc])

omit [EnrichedOrdinaryCategory SSet.{s} A] in
/-- **HTT Example A.2.9.29 (Part 3b)**: For any projective model structure on
`SimplexCategoryᵒᵖ ⥤ A` (where fibrations and weak equivalences are objectwise),
`colim ⊣ Functor.const SimplexCategoryᵒᵖ` is a Quillen adjunction. -/
theorem isQuillenAdjunction_colim_projective [ModelCategory A] [HasColimitsOfSize.{0, 0} A]
    (M : ModelCategory (SimplexCategoryᵒᵖ ⥤ A))
    (hf : @fibrations _ _ M.categoryWithFibrations = projectiveFibrations SimplexCategoryᵒᵖ A)
    (hw : @weakEquivalences _ _ M.categoryWithWeakEquivalences =
      diagramWeakEquivalences SimplexCategoryᵒᵖ A) :
    letI := M
    IsQuillenAdjunction (colimConstAdj (J := SimplexCategoryᵒᵖ) (C := A)) := by
  let := M
  have hconst_fib : ∀ ⦃U V : A⦄ (p : U ⟶ V), fibrations A p →
      fibrations (SimplexCategoryᵒᵖ ⥤ A) ((Functor.const SimplexCategoryᵒᵖ).map p) := by
    intro U V p hp
    rw [hf]
    exact fun _ ↦ hp
  have hconst_tfib : ∀ ⦃U V : A⦄ (p : U ⟶ V), trivialFibrations A p →
      trivialFibrations (SimplexCategoryᵒᵖ ⥤ A) ((Functor.const SimplexCategoryᵒᵖ).map p) := by
    intro U V p hp
    refine ⟨hconst_fib p hp.1, ?_⟩
    rw [hw]
    exact fun _ ↦ hp.2
  refine ⟨fun X Y f hfc ↦ ?_, fun X Y f hft ↦ ?_⟩
  · rw [← trivialFibrations_llp]
    intro U V p hp
    exact ((colimConstAdj (J := SimplexCategoryᵒᵖ) (C := A)).hasLiftingProperty_iff f p).2
      (hasLiftingProperty_of_wfs f ((Functor.const SimplexCategoryᵒᵖ).map p) hfc (hconst_tfib p hp))
  · rw [← fibrations_llp]
    intro U V p hp
    exact ((colimConstAdj (J := SimplexCategoryᵒᵖ) (C := A)).hasLiftingProperty_iff f p).2
      (hasLiftingProperty_of_wfs f ((Functor.const SimplexCategoryᵒᵖ).map p) hft (hconst_fib p hp))

/-- Corollary of `isQuillenAdjunction_colim_projective`: `∫_{Δᵒᵖ}(-, 1)` is also left Quillen
for any projective model structure on `SimplexCategoryᵒᵖ ⥤ A`. -/
theorem isQuillenAdjunction_coendTerminal_projective [ModelCategory A] [HasColimitsOfSize.{0, 0} A]
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (M : ModelCategory (SimplexCategoryᵒᵖ ⥤ A))
    (hf : @fibrations _ _ M.categoryWithFibrations = projectiveFibrations SimplexCategoryᵒᵖ A)
    (hw : @weakEquivalences _ _ M.categoryWithWeakEquivalences =
      diagramWeakEquivalences SimplexCategoryᵒᵖ A) :
    letI := M
    IsQuillenAdjunction (simplicialCoendAdjunction T R simplexTerminalDiagram.{s}) := by
  let := M
  have hcolim := isQuillenAdjunction_colim_projective M hf hw
  let e := simplicialCoendTerminalIso T
  refine ⟨fun X Y f hfc ↦ ?_, fun X Y f hft ↦ ?_⟩
  · exact ((cofibrations A).arrow_mk_iso_iff (Arrow.isoMk (e.app X) (e.app Y)
      (e.hom.naturality f).symm)).2 (hcolim.map_cofibration f hfc)
  · exact ((trivialCofibrations A).arrow_mk_iso_iff (Arrow.isoMk (e.app X) (e.app Y)
      (e.hom.naturality f).symm)).2 (hcolim.map_trivialCofibration f hft)

/-! ### Explicit counterexample: `colim` is NOT left Quillen for the Reedy model structure -/

/-- Source of the counterexample map in `SimplexCategoryᵒᵖ ⥤ SSet.{u}`: the constant-column
bisimplicial set `∂Δ[1] ⋙ const`. -/
def reedyColimCounterexampleSource : SimplexCategoryᵒᵖ ⥤ SSet.{s} :=
  (SSet.boundary.{s} 1).toSSet ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Target of the counterexample map in `SimplexCategoryᵒᵖ ⥤ SSet.{u}`: the constant-column
bisimplicial set `Δ[1] ⋙ const`. -/
def reedyColimCounterexampleTarget : SimplexCategoryᵒᵖ ⥤ SSet.{s} :=
  Δ[1] ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The bisimplicial map `∂Δ[1] ⋙ const ⟶ Δ[1] ⋙ const`, which is a Reedy cofibration whose
colimit collapses two distinct vertices to a single point (hence is not a monomorphism). -/
def reedyColimCounterexampleMap :
    reedyColimCounterexampleSource.{s} ⟶ reedyColimCounterexampleTarget.{s} :=
  Functor.whiskerRight (SSet.boundary.{s} 1).ι (Functor.const SimplexCategoryᵒᵖ)

/-- `reedyColimCounterexampleMap` is a Reedy cofibration in
`reedyModelCategory simplexOpNatReedy (A := SSet.{s})`. -/
theorem reedyColimCounterexampleMap_reedyCofibration :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
    Cofibration reedyColimCounterexampleMap.{s} := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{s}) :=
    reedyModelCategory simplexOpNatReedy (A := SSet.{s})
  have hmono : Mono reedyColimCounterexampleMap.{s} := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [NatTrans.mono_iff_mono_app]
    intro _
    exact (NatTrans.mono_iff_mono_app (SSet.boundary.{s} 1).ι).1 inferInstance m
  rw [cofibration_iff, bisimplicialReedyModelCategory_eq_injective.1,
    BisimplicialReedy.injectiveCofibrations_iff_mono]
  exact hmono

/-- The colimit of `reedyColimCounterexampleMap` is NOT a monomorphism in `SSet.{s}`, hence NOT
a Kan–Quillen cofibration. -/
theorem not_cofibration_colim_reedyColimCounterexampleMap :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    ¬ Cofibration (colim.map reedyColimCounterexampleMap.{s}) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  intro hc
  have hmono : Mono (colim.map reedyColimCounterexampleMap.{s}) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).1 hc
  have hinj : Function.Injective ((colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hmono (op ⦋0⦌))
  -- Two distinct 0-simplices of `∂Δ[1]`: vertex 0 (`δ 1`) and vertex 1 (`δ 0`).
  have hnotSurj1 : ¬ Function.Surjective (SimplexCategory.δ (n := 0) (1 : Fin 2)).toOrderHom := by
    intro h
    obtain ⟨i, hi⟩ := h 1
    fin_cases i
    exact absurd hi (by decide)
  have hnotSurj0 : ¬ Function.Surjective (SimplexCategory.δ (n := 0) (0 : Fin 2)).toOrderHom := by
    intro h
    obtain ⟨i, hi⟩ := h 0
    fin_cases i
    exact absurd hi (by decide)
  let v₀ : (reedyColimCounterexampleSource.{s}.obj (op ⦋0⦌)).obj (op ⦋0⦌) :=
    ⟨stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2)), by
      change ¬ Function.Surjective (stdSimplex.objEquiv.{s}
        (stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2)))).toOrderHom
      rw [Equiv.apply_symm_apply]
      exact hnotSurj1⟩
  let v₁ : (reedyColimCounterexampleSource.{s}.obj (op ⦋0⦌)).obj (op ⦋0⦌) :=
    ⟨stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2)), by
      change ¬ Function.Surjective (stdSimplex.objEquiv.{s}
        (stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2)))).toOrderHom
      rw [Equiv.apply_symm_apply]
      exact hnotSurj0⟩
  -- In `colimit (Δ[1] ⋙ const)`, the 1-simplex `𝟙 ⦋1⦌` identifies `v₀` and `v₁`.
  have heq_target :
      (colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)
          ((colimit.ι reedyColimCounterexampleSource.{s} (op ⦋0⦌)).app (op ⦋0⦌) v₀) =
      (colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)
          ((colimit.ι reedyColimCounterexampleSource.{s} (op ⦋0⦌)).app (op ⦋0⦌) v₁) := by
    change ((colimit.ι reedyColimCounterexampleSource.{s} (op ⦋0⦌) ≫
        colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)) v₀ =
      ((colimit.ι reedyColimCounterexampleSource.{s} (op ⦋0⦌) ≫
        colim.map reedyColimCounterexampleMap.{s}).app (op ⦋0⦌)) v₁
    rw [colimit.ι_map]
    let e1 : (reedyColimCounterexampleTarget.{s}.obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
      stdSimplex.objEquiv.{s}.symm (𝟙 ⦋1⦌)
    have hw1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.w reedyColimCounterexampleTarget.{s}
        (SimplexCategory.δ (n := 0) (1 : Fin 2)).op) (op ⦋0⦌)) e1
    have hw0 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.w reedyColimCounterexampleTarget.{s}
        (SimplexCategory.δ (n := 0) (0 : Fin 2)).op) (op ⦋0⦌)) e1
    have hv0 : (reedyColimCounterexampleMap.{s}.app (op ⦋0⦌)).app (op ⦋0⦌) v₀ =
        (reedyColimCounterexampleTarget.{s}.map (SimplexCategory.δ (n := 0) (1 : Fin 2)).op).app (op ⦋0⦌) e1 := by
      change stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2)) =
        stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2) ≫ 𝟙 ⦋1⦌)
      rw [Category.comp_id]
    have hv1 : (reedyColimCounterexampleMap.{s}.app (op ⦋0⦌)).app (op ⦋0⦌) v₁ =
        (reedyColimCounterexampleTarget.{s}.map (SimplexCategory.δ (n := 0) (0 : Fin 2)).op).app (op ⦋0⦌) e1 := by
      change stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2)) =
        stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2) ≫ 𝟙 ⦋1⦌)
      rw [Category.comp_id]
    change (colimit.ι reedyColimCounterexampleTarget.{s} (op ⦋0⦌)).app (op ⦋0⦌)
        ((reedyColimCounterexampleMap.{s}.app (op ⦋0⦌)).app (op ⦋0⦌) v₀) =
      (colimit.ι reedyColimCounterexampleTarget.{s} (op ⦋0⦌)).app (op ⦋0⦌)
        ((reedyColimCounterexampleMap.{s}.app (op ⦋0⦌)).app (op ⦋0⦌) v₁)
    rw [hv0, hv1]
    exact hw1.trans hw0.symm
  have heq_source := hinj heq_target
  -- Separate `v₀` and `v₁` in `colimit (∂Δ[1] ⋙ const)` using a cocone to `const (ULift Bool)`.
  let twoPts : SSet.{s} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{s} Bool)
  let c : Cocone reedyColimCounterexampleSource.{s} :=
    { pt := twoPts
      ι :=
        { app m :=
            { app _ := ↾fun x ↦
                ULift.up (decide ((stdSimplex.objEquiv.{s} x.val).toOrderHom 0 = 0))
              naturality {_ _} _ := by ext; rfl }
          naturality {m₁ m₂} u := by
            ext _ x
            dsimp only [reedyColimCounterexampleSource, Functor.comp_obj, Functor.comp_map,
              Functor.const_obj_obj, Functor.const_obj_map, NatTrans.comp_app]
            change ULift.up (decide ((stdSimplex.objEquiv.{s}
                (((SSet.boundary.{s} 1).toSSet.map u) x).val).toOrderHom 0 = 0)) =
              ULift.up (decide ((stdSimplex.objEquiv.{s} x.val).toOrderHom 0 = 0))
            let α := (stdSimplex.objEquiv.{s} x.val).toOrderHom
            have hns : ¬ Function.Surjective α := x.property
            have hconst : ∀ i j : Fin (m₁.unop.len + 1), α i = α j := by
              intro i j
              by_contra hne
              apply hns
              intro b
              have hfin (y : Fin (⦋1⦌.len + 1)) : y = 0 ∨ y = 1 := by
                fin_cases y <;> simp
              rcases hfin (α i) with hi | hi <;> rcases hfin (α j) with hj | hj
              · exact False.elim (hne (hi.trans hj.symm))
              · rcases hfin b with rfl | rfl
                · exact ⟨i, hi⟩
                · exact ⟨j, hj⟩
              · rcases hfin b with rfl | rfl
                · exact ⟨j, hj⟩
                · exact ⟨i, hi⟩
              · exact False.elim (hne (hi.trans hj.symm))
            have hval : (stdSimplex.objEquiv.{s}
                (((SSet.boundary.{s} 1).toSSet.map u) x).val).toOrderHom 0 =
                (stdSimplex.objEquiv.{s} x.val).toOrderHom 0 := hconst (u.unop.toOrderHom 0) 0
            simp only [hval] } }
  have hsep := congrArg (fun z ↦ (colimit.desc reedyColimCounterexampleSource.{s} c).app (op ⦋0⦌) z)
    heq_source
  have hfac0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.ι_desc c (op ⦋0⦌)) (op ⦋0⦌)) v₀
  have hfac1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.ι_desc c (op ⦋0⦌)) (op ⦋0⦌)) v₁
  have hbool : (c.ι.app (op ⦋0⦌)).app (op ⦋0⦌) v₀ = (c.ι.app (op ⦋0⦌)).app (op ⦋0⦌) v₁ := by
    exact hfac0.symm.trans (hsep.trans hfac1)
  have htrue : (c.ι.app (op ⦋0⦌)).app (op ⦋0⦌) v₀ = ULift.up true := by
    change ULift.up (decide ((stdSimplex.objEquiv.{s}
      (stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (1 : Fin 2)))).toOrderHom 0 = 0)) =
      ULift.up true
    rw [Equiv.apply_symm_apply]
    rfl
  have hfalse : (c.ι.app (op ⦋0⦌)).app (op ⦋0⦌) v₁ = ULift.up false := by
    change ULift.up (decide ((stdSimplex.objEquiv.{s}
      (stdSimplex.objEquiv.{s}.symm (SimplexCategory.δ (n := 0) (0 : Fin 2)))).toOrderHom 0 = 0)) =
      ULift.up false
    rw [Equiv.apply_symm_apply]
    rfl
  rw [htrue, hfalse] at hbool
  exact Bool.noConfusion (congrArg ULift.down hbool)

/-- **HTT Example A.2.9.29 (Part 3c)**: `colim : (SimplexCategoryᵒᵖ ⥤ SSet.{s}) ⥤ SSet.{s}` is
NOT a left Quillen functor for the Reedy model structure `reedyModelCategory simplexOpNatReedy`. -/
theorem not_isQuillenAdjunction_colim_reedy :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
    ¬ IsQuillenAdjunction (colimConstAdj (J := SimplexCategoryᵒᵖ) (C := SSet.{s})) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
  intro hq
  exact not_cofibration_colim_reedyColimCounterexampleMap.{s}
    ((cofibration_iff _).2 (hq.map_cofibration reedyColimCounterexampleMap.{s}
      ((cofibration_iff _).1 reedyColimCounterexampleMap_reedyCofibration.{s})))

/-- Equivalently, `X• ↦ ∫_{Δᵒᵖ}(X•, 1)` on `SSet.{s}` is NOT a left Quillen functor for the
Reedy model structure. -/
theorem not_isQuillenAdjunction_coendTerminal_reedy
    (T : EnrichedTensors SSet.{s} SSet.{s}) (R : EnrichedCotensors SSet.{s} SSet.{s}) :
    letI : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
    haveI : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    letI := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
    ¬ IsQuillenAdjunction (simplicialCoendAdjunction T R simplexTerminalDiagram.{s}) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let := reedyModelCategory simplexOpNatReedy (A := SSet.{s})
  intro hq
  let e := simplicialCoendTerminalIso T
  have hc := hq.map_cofibration reedyColimCounterexampleMap.{s}
    ((cofibration_iff _).1 reedyColimCounterexampleMap_reedyCofibration.{s})
  have hc' : cofibrations SSet.{s} (colim.map reedyColimCounterexampleMap.{s}) :=
    ((cofibrations SSet.{s}).arrow_mk_iso_iff
      (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality _).symm)).1 hc
  exact not_cofibration_colim_reedyColimCounterexampleMap.{s} ((cofibration_iff _).2 hc')

/-- **HTT Example A.2.9.29 (Part 4)**: Geometric realization `|X•| = ∫_{Δᵒᵖ}(X•, Δ•)` is a left
Quillen functor for the Reedy model structure `reedyModelCategory simplexOpNatReedy` on
`SimplexCategoryᵒᵖ ⥤ A`. -/
theorem isQuillenAdjunction_geometricRealization_reedy [ModelCategory A]
    [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : letI := kanQuillenModelCategory.{s}; haveI := kanQuillen_isMonoidalModelCategory.{s};
      IsEnrichedModelCategory SSet.{s} A)
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A) :
    letI := reedyModelCategory simplexOpNatReedy (A := A)
    IsQuillenAdjunction (geometricRealizationAdjunction T R) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : HasLimitsOfSize.{0, 0} SSet.{s} := hasLimitsOfSizeShrink.{0, 0, s, s} _
  have : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) := reedyModelCategory simplexOpNatReedy (A := A)
  let : ModelCategory (SimplexCategory ⥤ SSet.{s}) :=
    reedyModelCategory simplexNatReedy (A := SSet.{s})
  have : IsCofibrant SSet.stdSimplex.{s} := isCofibrant_stdSimplex_reedy.{s}
  have hB : IsLeftQuillenBifunctor (simplicialCoendBifunctor T).flip :=
    isLeftQuillenBifunctor_flip.2 (isLeftQuillenBifunctor_simplicialCoend hA T)
  refine ⟨fun X Y f hf ↦ ?_, fun X Y f hf ↦ ?_⟩
  · exact (cofibration_iff _).1
      (hB.map_cofibration SSet.stdSimplex.{s} f ((cofibration_iff f).2 hf)).1
  · obtain ⟨hfc, hfw⟩ := (mem_trivialCofibrations_iff f).1 hf
    exact (hB.map_cofibration SSet.stdSimplex.{s} f hfc).2 hfw

/-- Variant of `isQuillenAdjunction_geometricRealization_reedy` taking
`IsSimplicialModelCategory.{s} A` directly. -/
theorem isQuillenAdjunction_geometricRealization_reedy_of_isSimplicialModelCategory
    [ModelCategory A] [HasLimitsOfSize.{0, 0} A] [HasColimitsOfSize.{0, 0} A]
    (hA : IsSimplicialModelCategory.{s} A)
    (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A) :
    letI := reedyModelCategory simplexOpNatReedy (A := A)
    IsQuillenAdjunction (geometricRealizationAdjunction T R) := by
  let : ModelCategory SSet.{s} := kanQuillenModelCategory.{s}
  have : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}
  exact isQuillenAdjunction_geometricRealization_reedy
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA) T R

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with HTT Example A.2.9.31 (`BisimplicialDiagonal.realization`): for
`A = SSet.{s}` with its self-enrichment tensors, `geometricRealization` is canonically
isomorphic to `BisimplicialDiagonal.realization` (and hence to `BisimplicialDiagonal.diagonal`). -/
def geometricRealizationSelfIso (X : SimplexCategoryᵒᵖ ⥤ SSet.{s}) :
    haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
    (geometricRealization (selfEnrichedTensors SSet.{s})).obj X ≅
      BisimplicialDiagonal.realization X := by
  haveI : HasColimitsOfSize.{0, 0} SSet.{s} := hasColimitsOfSizeShrink.{0, 0, s, s} _
  let e := selfEnrichedTensorsIso SSet.{s}
  refine
    { hom := coend.desc (fun n ↦ ((e.hom.app (X.obj (op n))).app (SSet.stdSimplex.obj n)) ≫
        coend.ι (BisimplicialDiagonal.realizationWeight X) n) (fun m n f ↦ by
        dsimp only [coendIntegrand, Functor.comp_obj, Functor.comp_map, Functor.flip_obj_obj,
          Functor.flip_obj_map]
        have hnat1 := NatTrans.congr_app (e.hom.naturality (X.map f.op)) (SSet.stdSimplex.obj m)
        have hnat2 := (e.hom.app (X.obj (op n))).naturality (SSet.stdSimplex.map f)
        dsimp only [NatTrans.comp_app] at hnat1
        have hcond := coend.condition (BisimplicialDiagonal.realizationWeight X) f
        dsimp only [BisimplicialDiagonal.realizationWeight, Functor.comp_obj, Functor.comp_map,
          Functor.whiskeringLeft_obj_obj, Functor.whiskeringLeft_obj_map] at hcond
        calc ((selfEnrichedTensors SSet.{s}).tensorBifunctor.map (X.map f.op)).app
                (SSet.stdSimplex.obj m) ≫
              ((e.hom.app (X.obj (op m))).app (SSet.stdSimplex.obj m) ≫
                coend.ι (BisimplicialDiagonal.realizationWeight X) m)
            = (((selfEnrichedTensors SSet.{s}).tensorBifunctor.map (X.map f.op)).app
                (SSet.stdSimplex.obj m) ≫
                (e.hom.app (X.obj (op m))).app (SSet.stdSimplex.obj m)) ≫
              coend.ι (BisimplicialDiagonal.realizationWeight X) m := (Category.assoc _ _ _).symm
          _ = ((e.hom.app (X.obj (op n))).app (SSet.stdSimplex.obj m) ≫
                ((curriedTensor SSet.{s}).map (X.map f.op)).app (SSet.stdSimplex.obj m)) ≫
              coend.ι (BisimplicialDiagonal.realizationWeight X) m := by rw [hnat1]
          _ = (e.hom.app (X.obj (op n))).app (SSet.stdSimplex.obj m) ≫
                ((curriedTensor SSet.{s}).obj (X.obj (op n))).map (SSet.stdSimplex.map f) ≫
                coend.ι (BisimplicialDiagonal.realizationWeight X) n := by
              rw [Category.assoc]; exact congrArg (_ ≫ ·) hcond
          _ = (((selfEnrichedTensors SSet.{s}).tensorBifunctor.obj (X.obj (op n))).map
                (SSet.stdSimplex.map f) ≫
                (e.hom.app (X.obj (op n))).app (SSet.stdSimplex.obj n)) ≫
              coend.ι (BisimplicialDiagonal.realizationWeight X) n := by
              rw [← Category.assoc, ← hnat2]
          _ = _ := Category.assoc _ _ _)
      inv := coend.desc (fun n ↦ ((e.inv.app (X.obj (op n))).app (SSet.stdSimplex.obj n)) ≫
        coend.ι (coendIntegrand (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
          SSet.stdSimplex.{s} X) n) (fun m n f ↦ by
        let W := coendIntegrand (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
          SSet.stdSimplex.{s} X
        have hnat1 := NatTrans.congr_app (e.inv.naturality (X.map f.op)) (SSet.stdSimplex.obj m)
        have hnat2 := (e.inv.app (X.obj (op n))).naturality (SSet.stdSimplex.map f)
        dsimp only [NatTrans.comp_app] at hnat1
        have hcond : ((selfEnrichedTensors SSet.{s}).tensorBifunctor.map (X.map f.op)).app
              (SSet.stdSimplex.obj m) ≫ coend.ι W m =
            ((selfEnrichedTensors SSet.{s}).tensorBifunctor.obj (X.obj (op n))).map
              (SSet.stdSimplex.map f) ≫ coend.ι W n := coend.condition W f
        calc ((curriedTensor SSet.{s}).map (X.map f.op)).app (SSet.stdSimplex.obj m) ≫
              ((e.inv.app (X.obj (op m))).app (SSet.stdSimplex.obj m) ≫ coend.ι W m)
            = (((curriedTensor SSet.{s}).map (X.map f.op)).app (SSet.stdSimplex.obj m) ≫
                (e.inv.app (X.obj (op m))).app (SSet.stdSimplex.obj m)) ≫
              coend.ι W m := (Category.assoc _ _ _).symm
          _ = ((e.inv.app (X.obj (op n))).app (SSet.stdSimplex.obj m) ≫
                ((selfEnrichedTensors SSet.{s}).tensorBifunctor.map (X.map f.op)).app
                  (SSet.stdSimplex.obj m)) ≫ coend.ι W m := by rw [hnat1]
          _ = (e.inv.app (X.obj (op n))).app (SSet.stdSimplex.obj m) ≫
                ((selfEnrichedTensors SSet.{s}).tensorBifunctor.obj (X.obj (op n))).map
                  (SSet.stdSimplex.map f) ≫ coend.ι W n := by
              rw [Category.assoc]; exact congrArg (_ ≫ ·) hcond
          _ = (((curriedTensor SSet.{s}).obj (X.obj (op n))).map (SSet.stdSimplex.map f) ≫
                (e.inv.app (X.obj (op n))).app (SSet.stdSimplex.obj n)) ≫ coend.ι W n := by
              rw [← Category.assoc, ← hnat2]
          _ = _ := Category.assoc _ _ _)
      hom_inv_id := by
        refine coend.hom_ext
          (F := coendIntegrand (selfEnrichedTensors SSet.{s}).tensorBifunctor.flip
            SSet.stdSimplex.{s} X) fun n ↦ ?_
        erw [coend.ι_desc_assoc, Category.assoc, coend.ι_desc, Category.comp_id, ← Category.assoc]
        have h := NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id (X.obj (op n)))
          (SSet.stdSimplex.obj n)
        dsimp only [NatTrans.comp_app, NatTrans.id_app] at h
        rw [h]
        exact Category.id_comp _
      inv_hom_id := by
        refine coend.hom_ext (F := BisimplicialDiagonal.realizationWeight X) fun n ↦ ?_
        rw [coend.ι_desc_assoc, Category.assoc, coend.ι_desc, Category.comp_id, ← Category.assoc]
        have h := NatTrans.congr_app (NatTrans.congr_app e.inv_hom_id (X.obj (op n)))
          (SSet.stdSimplex.obj n)
        dsimp only [NatTrans.comp_app, NatTrans.id_app] at h
        rw [h]
        exact Category.id_comp _ }

end ExampleA2929

end

end HigherToposTheory.ReedyCoendExamples
