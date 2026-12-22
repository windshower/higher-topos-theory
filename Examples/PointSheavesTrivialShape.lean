module

import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter7.PointSheavesTrivialShape
import LeanFormalizations.Quasicategories.NerveJoin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.DiscreteQuotient

/-!
# Examples for point sheaves, trivial shape, and irreducible spaces

Positive witnesses and a negative control for `HigherToposTheory.Chapter7.PointSheavesTrivialShape`
(**HTT Remark 7.1.6.10**, **Definition 7.1.6.11**, **Remark 7.1.6.12**, and **Lemma 7.3.6.11**):

1. **Point (`PUnit`)**: direct witness of `Shv(*) ≃ spaces` and `HasTrivialShape (Shv(*))`.
2. **Cofinite topology on `ℕ` (`CofiniteNat`)**: an infinite `T₁` non-indiscrete irreducible
   topological space whose ∞-topos of space-valued sheaves has trivial shape.
3. **Negative control (discrete `Bool`)**: `Bool` with the discrete topology is reducible
   (`¬ IrreducibleSpace Bool`), and pulling back a point sheaf along `piStarUpperPresheaves`
   fails the sheaf condition `IsSpaceSheaf` on the covering sieve of proper open subsets of `⊤`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.PointSheavesTrivialShape
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.PointSheavesTrivialShapeExamples

/-- A small 2-object category with one terminal object `pt` and one non-terminal object `obj`
having endomorphism monoid `(Bool, &&, true)`. -/
inductive BoolEndObj : Type 0 where
  | obj
  | pt

/-- Hom-sets of `BoolEndObj`. -/
def BoolEndHom (a b : BoolEndObj) : Type 0 :=
  BoolEndObj.casesOn a
    (BoolEndObj.casesOn b Bool PUnit)
    (BoolEndObj.casesOn b Empty PUnit)

noncomputable section

/-! ### 1. Positive witness: the one-point space `PUnit` -/

/-- `Shv(*)` is categorically equivalent to `spaces` and has trivial shape. -/
theorem point_sheaves_equiv_and_trivial_shape :
    SimplicialMap.IsCategoricalEquivalence (pointSheavesEvalTop.{0, 1} spaces.{0}) ∧
      HasTrivialShape (spaceSheaves.{0, 1} PUnit.{1} spaces.{0}) := by
  let : IrreducibleSpace PUnit.{1} :=
    { isPreirreducible_univ := fun _ _ _ _ ⟨x, _, hx⟩ ⟨y, _, hy⟩ ↦
        ⟨x, trivial, hx, Subsingleton.elim y x ▸ hy⟩
      toNonempty := ⟨PUnit.unit⟩ }
  exact ⟨isCategoricalEquivalence_pointSheavesEvalTop.{0},
    hasTrivialShape_spaceSheaves_of_irreducibleSpace.{0} PUnit.{1}⟩

/-! ### 2. Positive witness: infinite `T₁` cofinite space on `ℕ` -/

/-- `ℕ` equipped with the cofinite topology: a set is open iff it is empty or has finite
complement. -/
def CofiniteNat : Type 0 := ℕ

instance : TopologicalSpace CofiniteNat where
  IsOpen s := s = ∅ ∨ sᶜ.Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    · rcases ht with rfl | ht
      · exact Or.inl (Set.inter_empty s)
      · exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)
  isOpen_sUnion S hS := by
    by_cases hEmpty : ⋃₀ S = ∅
    · exact Or.inl hEmpty
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hEmpty
      obtain ⟨U, hUS, hxU⟩ := Set.mem_sUnion.1 hx
      have hUne : U ≠ ∅ := Set.nonempty_iff_ne_empty.1 ⟨x, hxU⟩
      have hUfin : Uᶜ.Finite := (hS U hUS).resolve_left hUne
      refine Or.inr (hUfin.subset ?_)
      exact Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hUS)

/-- `CofiniteNat` is a `T₁` space (every singleton is closed). -/
instance : T1Space CofiniteNat where
  t1 x := by
    rw [← isOpen_compl_iff]
    exact Or.inr (by rw [compl_compl]; exact Set.finite_singleton x)

/-- `CofiniteNat` is an irreducible topological space. -/
instance : IrreducibleSpace CofiniteNat where
  isPreirreducible_univ U V hU hV hUne hVne := by
    rw [Set.univ_inter] at hUne hVne
    have hUfin : Uᶜ.Finite := hU.resolve_left (Set.nonempty_iff_ne_empty.1 hUne)
    have hVfin : Vᶜ.Finite := hV.resolve_left (Set.nonempty_iff_ne_empty.1 hVne)
    have hUnionFin : (Uᶜ ∪ Vᶜ).Finite := hUfin.union hVfin
    have hInf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
    obtain ⟨n, hn⟩ := (hInf.sdiff hUnionFin).nonempty
    refine ⟨n, trivial, ?_, ?_⟩
    · by_contra h
      exact hn.2 (Or.inl h)
    · by_contra h
      exact hn.2 (Or.inr h)
  toNonempty := ⟨(0 : ℕ)⟩

/-- `Shv(CofiniteNat)` has trivial shape, with left exact, fully faithful constant-sheaf functor
`spaces ⟶ Shv(CofiniteNat)` left adjoint to global sections. -/
theorem cofiniteNat_hasTrivialShape :
    HasTrivialShape (spaceSheaves.{0, 1} CofiniteNat spaces.{0}) ∧
      IsQuasicategoryLeftAdjoint (constSpaceSheaf.{0} CofiniteNat)
        (globalSections.{0} CofiniteNat) ∧
      IsLeftExact (constSpaceSheaf.{0} CofiniteNat) ∧
      SimplicialMap.IsFullyFaithful (constSpaceSheaf.{0} CofiniteNat) :=
  ⟨hasTrivialShape_spaceSheaves_of_irreducibleSpace.{0} CofiniteNat,
    isQuasicategoryLeftAdjoint_constSpaceSheaf_globalSections.{0} CofiniteNat,
    isLeftExact_constSpaceSheaf.{0} CofiniteNat,
    isFullyFaithful_constSpaceSheaf.{0} CofiniteNat⟩

/-! ### 3. Negative control: discrete `Bool` is reducible and fails `IsSpaceSheaf` -/

/-- Discrete `Bool` is not an irreducible topological space. -/
theorem not_irreducibleSpace_bool : ¬ IrreducibleSpace Bool := by
  intro h
  have hInter := h.isPreirreducible_univ ({true} : Set Bool) ({false} : Set Bool)
    (isOpen_discrete _) (isOpen_discrete _)
    ⟨true, trivial, rfl⟩ ⟨false, trivial, rfl⟩
  obtain ⟨b, _, hb1, hb2⟩ := hInter
  exact Bool.noConfusion (hb1.symm.trans hb2)

instance : SmallCategory BoolEndObj where
  Hom := BoolEndHom
  id a := BoolEndObj.casesOn a (true : Bool) PUnit.unit
  comp {a b c} f g := by
    cases a <;> cases b <;> cases c
    · exact f && g
    · exact PUnit.unit
    · exact Empty.elim g
    · exact PUnit.unit
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · exact PUnit.unit
  id_comp {a b} f := by
    cases a <;> cases b
    · exact Bool.true_and f
    · cases f; rfl
    · exact Empty.elim f
    · cases f; rfl
  comp_id {a b} f := by
    cases a <;> cases b
    · exact Bool.and_true f
    · cases f; rfl
    · exact Empty.elim f
    · cases f; rfl
  assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d
    · exact Bool.and_assoc f g h
    · rfl
    · exact Empty.elim h
    · rfl
    · exact Empty.elim g
    · exact Empty.elim g
    · exact Empty.elim h
    · rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · exact Empty.elim g
    · exact Empty.elim h
    · rfl

private def boolEndOf (b : Bool) : BoolEndObj.obj ⟶ BoolEndObj.obj := b

private def boolEndToPt (a : BoolEndObj) : a ⟶ BoolEndObj.pt :=
  BoolEndObj.casesOn a PUnit.unit PUnit.unit

private theorem hom_to_pt_eq {a : BoolEndObj} (f g : a ⟶ BoolEndObj.pt) : f = g := by
  cases a <;> rfl

private theorem hom_to_eq_pt {a b : BoolEndObj} (hb : b = BoolEndObj.pt) (f g : a ⟶ b) : f = g := by
  subst hb
  exact hom_to_pt_eq f g

private def isTerminal_boolEndPt : IsTerminal BoolEndObj.pt :=
  IsTerminal.ofUniqueHom
    (fun a ↦ BoolEndObj.casesOn a (PUnit.unit : BoolEndObj.obj ⟶ BoolEndObj.pt)
      (PUnit.unit : BoolEndObj.pt ⟶ BoolEndObj.pt))
    (fun _ _ ↦ hom_to_pt_eq _ _)

private theorem isFinal_nerve_boolEndPt :
    IsFinal (nerve BoolEndObj) (ComposableArrows.mk₀ BoolEndObj.pt) :=
  (isFinal_nerve_iff_nonempty_isTerminal BoolEndObj.pt).2 ⟨isTerminal_boolEndPt⟩

section
open Classical

/-- Point sheaf on `PUnit` valued in `nerve BoolEndObj` sending `⊤ ↦ obj` and `⊥ ↦ pt`. -/
private def pointFunctorBoolEnd : LiftedOpensOp.{0, 0} PUnit.{1} ⥤ BoolEndObj where
  obj a := if a.down.unop = ⊥ then BoolEndObj.pt else BoolEndObj.obj
  map {a b} f :=
    if hb : b.down.unop = ⊥ then
      (BoolEndObj.casesOn (if a.down.unop = ⊥ then BoolEndObj.pt else BoolEndObj.obj)
        (PUnit.unit : BoolEndObj.obj ⟶ BoolEndObj.pt)
        (PUnit.unit : BoolEndObj.pt ⟶ BoolEndObj.pt)) ≫
        eqToHom (ite_eq_left hb).symm
    else
      have ha : a.down.unop ≠ ⊥ := fun h ↦ hb (le_bot_iff.1 (h ▸ leOfHom f))
      eqToHom (ite_eq_right ha) ≫ (𝟙 BoolEndObj.obj) ≫ eqToHom (ite_eq_right hb).symm
  map_id a := by
    by_cases ha : a.down.unop = ⊥
    · exact hom_to_eq_pt (ite_eq_left ha) _ _
    · simp only [ha, ↓reduceDIte, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {a b c} f g := by
    by_cases hc : c.down.unop = ⊥
    · exact hom_to_eq_pt (ite_eq_left hc) _ _
    · have hb : b.down.unop ≠ ⊥ := fun h ↦ hc (le_bot_iff.1 (h ▸ leOfHom g))
      simp only [hb, hc, ↓reduceDIte, Category.id_comp, eqToHom_trans]

end

/-- The presheaf on `PUnit` induced by `pointFunctorBoolEnd`. -/
def pointSheafBoolEnd :
    (SSet.uliftFunctor.{0, 0}).obj (nerve (Opens PUnit.{1})).op ⟶ nerve BoolEndObj :=
  (uliftNerveOpensOpIso.{0, 0} PUnit.{1}).inv ≫ nerveMap pointFunctorBoolEnd

/-- `pointSheafBoolEnd` is a sheaf on `PUnit`. -/
theorem isSpaceSheaf_pointSheafBoolEnd : IsSpaceSheaf pointSheafBoolEnd := by
  rw [isSpaceSheaf_punit_iff_isFinal_bot]
  have hEval : presheafEval pointSheafBoolEnd (⊥ : Opens PUnit.{1}) =
      ComposableArrows.mk₀ BoolEndObj.pt := by
    dsimp only [presheafEval, pointSheafBoolEnd]
    have hInv := ConcreteCategory.congr_hom
      (NatTrans.congr_app (uliftNerveOpensOpIso.{0, 0} PUnit.{1}).hom_inv_id (op ⦋0⦌))
      (liftedOpensVertex.{0, 0} (⊥ : Opens PUnit.{1}))
    change (nerveMap pointFunctorBoolEnd).app (op ⦋0⦌)
      (((uliftNerveOpensOpIso.{0, 0} PUnit.{1}).hom ≫
        (uliftNerveOpensOpIso.{0, 0} PUnit.{1}).inv).app (op ⦋0⦌)
        (liftedOpensVertex.{0, 0} (⊥ : Opens PUnit.{1}))) = _
    rw [hInv]
    exact ComposableArrows.ext₀ (by
      classical
      change (if (⊥ : Opens PUnit.{1}) = ⊥ then BoolEndObj.pt else BoolEndObj.obj) = BoolEndObj.pt
      exact ite_eq_left rfl)
  rw [hEval]
  exact isFinal_nerve_boolEndPt

/-- The covering sieve of all proper open subsets of `⊤ : Opens Bool`. -/
private def properOpenSieveBool : OpenSieve Bool (⊤ : Opens Bool) where
  carrier := Set.ofPred (fun V : Opens Bool ↦ V ≠ ⊤)
  le_top _ _ := le_top
  downward _ _ hV hWV hW := hV (top_unique (hW ▸ hWV))

private theorem properOpenSieveBool_isCovering : properOpenSieveBool.IsCovering := by
  intro b _
  let U : Opens Bool := ⟨{b}, isOpen_discrete _⟩
  refine ⟨U, ?_, rfl⟩
  rw [properOpenSieveBool, Set.mem_ofPred_eq]
  intro hTop
  have hMem : (!b) ∈ U := hTop.symm ▸ trivial
  exact Bool.not_ne_self b hMem

private theorem opens_bool_eq_of_le {V W : Opens Bool} (hV : V ≠ ⊤) (hW : W ≠ ⊥) (hWV : W ≤ V) :
    V = W := by
  ext b
  constructor
  · intro hbV
    by_contra hbW
    have hOther : (!b) ∈ W := by
      obtain ⟨c, hcW⟩ : (W : Set Bool).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        exact hW (Opens.ext hne)
      cases b <;> cases c
      · exact False.elim (hbW hcW)
      · exact hcW
      · exact hcW
      · exact False.elim (hbW hcW)
    have hTop : V = ⊤ := by
      ext c
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      by_cases hcb : c = b
      · exact hcb ▸ hbV
      · have hcn : c = !b := by cases b <;> cases c <;> simp_all
        exact hcn ▸ hWV hOther
    exact hV hTop
  · exact fun hbW ↦ hWV hbW

section
open Classical

private abbrev competingConeObj
    (a : Join (ULift.{0} (Fin (0 + 1))) (properOpenSieveBool.LiftedOpPoset.{0, 0})) : BoolEndObj :=
  match a with
  | Join.left _ => BoolEndObj.obj
  | Join.right V => if V.val.down.unop = ⊥ then BoolEndObj.pt else BoolEndObj.obj

/-- A competing cone over `properOpenSieveBool` with apex `obj`, sending `{true}` by `true`
and `{false}` by `false`. -/
private def competingConeFunctorBool :
    Join (ULift.{0} (Fin (0 + 1))) (properOpenSieveBool.LiftedOpPoset.{0, 0}) ⥤ BoolEndObj where
  obj := competingConeObj
  map {a b} f :=
    match a, b, f with
    | Join.left _, Join.left _, _ => 𝟙 BoolEndObj.obj
    | Join.left _, Join.right V, _ =>
        if hV : V.val.down.unop = ⊥ then
          boolEndToPt _ ≫ eqToHom (ite_eq_left hV).symm
        else
          boolEndOf (decide (true ∈ V.val.down.unop)) ≫ eqToHom (ite_eq_right hV).symm
    | Join.right V, Join.right W, g =>
        if hW : W.val.down.unop = ⊥ then
          boolEndToPt _ ≫ eqToHom (ite_eq_left hW).symm
        else
          have hV : V.val.down.unop ≠ ⊥ := fun h ↦
            hW (le_bot_iff.1 (h ▸ leOfHom (g.down : V ⟶ W)))
          eqToHom (ite_eq_right hV) ≫ (𝟙 BoolEndObj.obj) ≫ eqToHom (ite_eq_right hW).symm
  map_id a := by
    cases a with
    | left _ => rfl
    | right V =>
      by_cases hV : V.val.down.unop = ⊥
      · exact hom_to_eq_pt (ite_eq_left hV) _ _
      · simp only [hV, ↓reduceDIte, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {a b c} f g := by
    cases a with
    | left _ =>
      cases b with
      | left _ =>
        cases c with
        | left _ => exact (Category.id_comp _).symm
        | right W =>
          by_cases hW : W.val.down.unop = ⊥
          · exact hom_to_eq_pt (ite_eq_left hW) _ _
          · simp only [hW, ↓reduceDIte, Category.id_comp]
      | right V =>
        cases c with
        | left _ => exact PEmpty.elim g
        | right W =>
          by_cases hW : W.val.down.unop = ⊥
          · exact hom_to_eq_pt (ite_eq_left hW) _ _
          · have hVneTop : V.val.down.unop ≠ ⊤ := V.property
            have hVW : V.val.down.unop = W.val.down.unop :=
              opens_bool_eq_of_le hVneTop hW (leOfHom (g.down : V ⟶ W))
            have hV : V.val.down.unop ≠ ⊥ := hVW.symm ▸ hW
            simp only [hV, hW, ↓reduceDIte, Category.id_comp]
            rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hVW]
    | right U =>
      cases b with
      | left _ => exact PEmpty.elim f
      | right V =>
        cases c with
        | left _ => exact PEmpty.elim g
        | right W =>
          by_cases hW : W.val.down.unop = ⊥
          · exact hom_to_eq_pt (ite_eq_left hW) _ _
          · have hV : V.val.down.unop ≠ ⊥ := fun h ↦
              hW (le_bot_iff.1 (h ▸ leOfHom (g.down : V ⟶ W)))
            simp only [hV, hW, ↓reduceDIte, Category.id_comp, eqToHom_trans]

end

private theorem yonedaEquiv_δ {X : SSet.{0}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{0}) ⟶ X) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  exact (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (SSet.yonedaEquiv (𝟙 (Δ[n + 1] : SSet.{0})))).symm

private theorem composableArrows_map_eq_of_eq {C : Type*} [Category* C] {n : ℕ}
    {a b : ComposableArrows C n} (h : a = b) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    a.map' i j hij hj =
      eqToHom (congrArg (fun c : ComposableArrows C n ↦ c.obj ⟨i, by omega⟩) h) ≫
      b.map' i j hij hj ≫
      eqToHom (congrArg (fun c : ComposableArrows C n ↦ c.obj ⟨j, by omega⟩) h).symm := by
  subst h
  simp

/-- **Negative control.** Pulling back the point sheaf `pointSheafBoolEnd` to discrete `Bool`
along `piStarUpperPresheaves` fails `IsSpaceSheaf`, demonstrating that the irreducibility
hypothesis of HTT Lemma 7.3.6.11 is strictly necessary. -/
theorem not_isSpaceSheaf_piStarUpperPresheaves_bool :
    ¬ IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _
      ((piStarUpperPresheaves.{0, 0} Bool (nerve BoolEndObj)).app (op ⦋0⦌)
        ((functorSimplicialSetVertexEquiv _ _).symm pointSheafBoolEnd))) := by
  classical
  intro hSheaf
  let S := properOpenSieveBool
  let F0 : (presheavesWith.{0, 0} (nerve BoolEndObj) (nerve (Opens PUnit.{1}))) _⦋0⦌ :=
    (functorSimplicialSetVertexEquiv _ _).symm pointSheafBoolEnd
  let G := functorSimplicialSetVertexEquiv _ _
    ((piStarUpperPresheaves.{0, 0} Bool (nerve BoolEndObj)).app (op ⦋0⦌) F0)
  have hGeq : G = (uliftNerveOpensOpIso.{0, 0} Bool).inv ≫
      nerveMap (irreducibleMapOp.{0, 0} Bool) ≫ nerveMap pointFunctorBoolEnd := by
    dsimp only [G]
    rw [vertexEquiv_piStarUpperPresheaves, irreducibleMapSSet_eq]
    have hF0 : functorSimplicialSetVertexEquiv _ (nerve BoolEndObj) F0 = pointSheafBoolEnd :=
      (functorSimplicialSetVertexEquiv _ _).apply_symm_apply pointSheafBoolEnd
    rw [hF0]
    dsimp only [pointSheafBoolEnd]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  -- Extract the limit cone condition on `S`.
  have hLim : IsLimitDiagram (sieveCone S G) := hSheaf ⊤ S properOpenSieveBool_isCovering
  let p : nerve S.LiftedOpPoset.{0, 0} ⟶ nerve BoolEndObj :=
    simplicialJoinInr (Δ[0] : SSet.{0}) (nerve S.LiftedOpPoset.{0, 0}) ≫ sieveCone S G
  let q' : simplicialJoin (Δ[0] : SSet.{0}) (nerve S.LiftedOpPoset.{0, 0}) ⟶ nerve BoolEndObj :=
    simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) ≫
      (nerveJoinIso (ULift.{0} (Fin (0 + 1))) S.LiftedOpPoset.{0, 0}).inv ≫
      nerveMap competingConeFunctorBool
  have hTopPUnit : (⊤ : Opens PUnit.{1}) ≠ ⊥ := fun h ↦ by
    have : PUnit.unit ∈ (⊥ : Opens PUnit.{1}) := h ▸ trivial
    exact this
  have hq'Ext : simplicialJoinInr (Δ[0] : SSet.{0}) (nerve S.LiftedOpPoset.{0, 0}) ≫ q' = p := by
    dsimp only [p, q', sieveCone]
    rw [hGeq]
    simp only [Iso.hom_inv_id_assoc]
    have hInr := reassoc_of% (nerveJoinIso_inr (ULift.{0} (Fin (0 + 1))) S.LiftedOpPoset.{0, 0})
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{0}) _), sieveLeftCone_inr]
    erw [hInr]
    change nerveMap (Join.inclRight (ULift.{0} (Fin (0 + 1))) S.LiftedOpPoset.{0, 0} ⋙
        competingConeFunctorBool) =
      nerveMap ((Subtype.mono_coe _).functor ⋙ irreducibleMapOp.{0, 0} Bool ⋙ pointFunctorBoolEnd)
    congr 1
    refine CategoryTheory.Functor.ext (fun V ↦ ?_) (fun V W f ↦ ?_)
    · change (if V.val.down.unop = ⊥ then BoolEndObj.pt else BoolEndObj.obj) =
        (if irreducibleMap Bool V.val.down.unop = ⊥ then BoolEndObj.pt else BoolEndObj.obj)
      by_cases hBot : V.val.down.unop = ⊥
      · change (if V.val.down.unop = ⊥ then BoolEndObj.pt else BoolEndObj.obj) =
          (if (if V.val.down.unop = ⊥ then (⊥ : Opens PUnit.{1}) else ⊤) = ⊥
            then BoolEndObj.pt else BoolEndObj.obj)
        simp [hBot]
      · change (if V.val.down.unop = ⊥ then BoolEndObj.pt else BoolEndObj.obj) =
          (if (if V.val.down.unop = ⊥ then (⊥ : Opens PUnit.{1}) else ⊤) = ⊥
            then BoolEndObj.pt else BoolEndObj.obj)
        simp [hBot, hTopPUnit]
    · by_cases hBot : W.val.down.unop = ⊥
      · exact hom_to_eq_pt (ite_eq_left hBot) _ _
      · have hIrrW : irreducibleMap Bool W.val.down.unop ≠ ⊥ := by
          change (if W.val.down.unop = ⊥ then (⊥ : Opens PUnit.{1}) else ⊤) ≠ ⊥
          rw [ite_eq_right hBot]
          exact hTopPUnit
        dsimp only [Functor.comp_map, Join.inclRight, competingConeFunctorBool,
          pointFunctorBoolEnd, irreducibleMapOp]
        change (if h : W.val.down.unop = ⊥ then _ else _) =
          eqToHom _ ≫ (if h : irreducibleMap Bool W.val.down.unop = ⊥ then _ else _) ≫ eqToHom _
        simp only [hBot, hIrrW, ↓reduceDIte, Category.id_comp, eqToHom_trans]
        erw [eqToHom_trans, eqToHom_trans]
  -- Since `sieveCone S G` is final in `simplicialOvercategory p`, there is an edge from `q'` to it.
  let v : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨sieveCone S G, rfl⟩
  let v' : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨q', hq'Ext⟩
  have hFin : IsFinal (simplicialOvercategory p) v := hLim
  obtain ⟨eEdge, hSrcEdge, hTgtEdge⟩ := hFin.exists_hom v'
  let H : simplicialJoin (Δ[1] : SSet.{0}) (nerve S.LiftedOpPoset.{0, 0}) ⟶ nerve BoolEndObj :=
    (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm eEdge)).val
  let uTrue : Opens Bool := ⟨{true}, isOpen_discrete _⟩
  let uFalse : Opens Bool := ⟨{false}, isOpen_discrete _⟩
  have huTrueMem : uTrue ∈ S.carrier := by
    rw [show S = properOpenSieveBool from rfl, properOpenSieveBool, Set.mem_ofPred_eq]
    intro h
    have : false ∈ uTrue := h.symm ▸ trivial
    exact Bool.noConfusion this
  have huFalseMem : uFalse ∈ S.carrier := by
    rw [show S = properOpenSieveBool from rfl, properOpenSieveBool, Set.mem_ofPred_eq]
    intro h
    have : true ∈ uFalse := h.symm ▸ trivial
    exact Bool.noConfusion this
  let vTrue : S.LiftedOpPoset.{0, 0} := ⟨ULift.up (op uTrue), huTrueMem⟩
  let vFalse : S.LiftedOpPoset.{0, 0} := ⟨ULift.up (op uFalse), huFalseMem⟩
  have hConeArrow (V : S.LiftedOpPoset.{0, 0}) :
      let vV : (nerve S.LiftedOpPoset.{0, 0}) _⦋0⦌ := ComposableArrows.mk₀ V
      let τ : (Δ[2] : SSet.{0}) ⟶ nerve BoolEndObj :=
        (simplicialJoinStdIso.{0} 1 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{0}) ×ₘ SSet.const vV) ≫ H
      let c2 : ComposableArrows BoolEndObj 2 := SSet.yonedaEquiv τ
      let e01 : ComposableArrows BoolEndObj 1 :=
        SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{0}) (nerve S.LiftedOpPoset.{0, 0}) ≫ H)
      let e02 : ComposableArrows BoolEndObj 1 :=
        SSet.yonedaEquiv ((simplicialJoinStdIso.{0} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.const vV) ≫ q')
      let e12 : ComposableArrows BoolEndObj 1 :=
        SSet.yonedaEquiv ((simplicialJoinStdIso.{0} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.const vV) ≫ sieveCone S G)
      (nerve BoolEndObj).δ 2 c2 = e01 ∧
        (nerve BoolEndObj).δ 1 c2 = e02 ∧
        (nerve BoolEndObj).δ 0 c2 = e12 := by
    intro vV τ c2 e01 e02 e12
    have hSrc : simplicialJoinBifunctor.map
          (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (nerve S.LiftedOpPoset.{0, 0})) ≫ H = q' := by
      have h1 := simplicialOvercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2))
        (SSet.yonedaEquiv.symm eEdge)
      have h2 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eEdge =
          SSet.yonedaEquiv.symm v' := by
        apply SSet.yonedaEquiv.injective
        rw [← yonedaEquiv_δ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hSrcEdge
      rw [← h1, h2, ← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
    have hTgt : simplicialJoinBifunctor.map
          (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (nerve S.LiftedOpPoset.{0, 0})) ≫ H = sieveCone S G := by
      have h1 := simplicialOvercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2))
        (SSet.yonedaEquiv.symm eEdge)
      have h2 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eEdge =
          SSet.yonedaEquiv.symm v := by
        apply SSet.yonedaEquiv.injective
        rw [← yonedaEquiv_δ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hTgtEdge
      rw [← h1, h2, ← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
    refine ⟨?_, ?_, ?_⟩
    · have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{0} 1 0).inv =
          simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        apply congrArg stdSimplex.map
        ext i
        fin_cases i <;> rfl
      rw [yonedaEquiv_δ]
      dsimp only [τ, e01]
      rw [← Category.assoc, hδ2, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    · have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{0} 1 0).inv =
          (simplicialJoinStdIso.{0} 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{0})) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        have hnat := simplicialJoinStdIso_naturality.{0} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
        rw [CategoryTheory.Functor.map_id] at hnat
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
          (simplicialJoinStdIso.{0} 0 0).inv ≫
            simplicialJoinBifunctor.map
              (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
            (simplicialJoinStdIso.{0} (0 + 1) 0).hom
        rw [hnat, Iso.inv_hom_id_assoc]
        apply congrArg stdSimplex.map
        ext i
        fin_cases i <;> rfl
      rw [yonedaEquiv_δ]
      dsimp only [τ, e02]
      rw [← Category.assoc, hδ1, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
        ← CategoryTheory.Functor.map_comp]
      have hFac : simplicialJoinBifunctor.map
            ((stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
              (𝟙 (Δ[1] : SSet.{0}) ×ₘ SSet.const vV)) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.const vV) ≫
            simplicialJoinBifunctor.map
              (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (nerve S.LiftedOpPoset.{0, 0})) := by
        rw [← CategoryTheory.Functor.map_comp]
        congr 1
      rw [hFac, Category.assoc, hSrc]
    · have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{0} 1 0).inv =
          (simplicialJoinStdIso.{0} 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{0})) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        have hnat := simplicialJoinStdIso_naturality.{0} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
        rw [CategoryTheory.Functor.map_id] at hnat
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
          (simplicialJoinStdIso.{0} 0 0).inv ≫
            simplicialJoinBifunctor.map
              (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
            (simplicialJoinStdIso.{0} (0 + 1) 0).hom
        rw [hnat, Iso.inv_hom_id_assoc]
        apply congrArg stdSimplex.map
        ext i
        fin_cases i <;> rfl
      rw [yonedaEquiv_δ]
      dsimp only [τ, e12]
      rw [← Category.assoc, hδ0, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
        ← CategoryTheory.Functor.map_comp]
      have hFac : simplicialJoinBifunctor.map
            ((stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
              (𝟙 (Δ[1] : SSet.{0}) ×ₘ SSet.const vV)) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.const vV) ≫
            simplicialJoinBifunctor.map
              (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (nerve S.LiftedOpPoset.{0, 0})) := by
        rw [← CategoryTheory.Functor.map_comp]
        congr 1
      rw [hFac, Category.assoc, hTgt]
  have huTrueNe : uTrue ≠ ⊥ := fun h ↦ by
    have : true ∈ (⊥ : Opens Bool) := h ▸ rfl
    exact this
  have huFalseNe : uFalse ≠ ⊥ := fun h ↦ by
    have : false ∈ (⊥ : Opens Bool) := h ▸ rfl
    exact this
  have hJoinEdge : SSet.yonedaEquiv
      ((simplicialJoinStdIso.{0} 0 0).inv ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ (stdSimplex.isoNerve 0).hom) ≫
        (nerveJoinIso (ULift.{0} (Fin 1)) (ULift.{0} (Fin 1))).inv) =
      ComposableArrows.mk₁
        (X₀ := (Join.left (ULift.up (0 : Fin 1)) : Join (ULift.{0} (Fin 1)) (ULift.{0} (Fin 1))))
        (X₁ := Join.right (ULift.up (0 : Fin 1))) PUnit.unit := by
    let α : ComposableArrows (Join (ULift.{0} (Fin 1)) (ULift.{0} (Fin 1))) 1 := SSet.yonedaEquiv
      ((simplicialJoinStdIso.{0} 0 0).inv ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ (stdSimplex.isoNerve 0).hom) ≫
        (nerveJoinIso (ULift.{0} (Fin 1)) (ULift.{0} (Fin 1))).inv)
    have hSrc : (nerve (Join (ULift.{0} (Fin 1)) (ULift.{0} (Fin 1)))).δ 1 α =
        ComposableArrows.mk₀ (Join.left (ULift.up (0 : Fin 1))) := by
      rw [yonedaEquiv_δ]
      have hInl0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{0} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        apply congrArg stdSimplex.map
        ext i
        fin_cases i
        rfl
      rw [← Category.assoc, hInl0, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      have hNInl := nerveJoinIso_inl (ULift.{0} (Fin 1)) (ULift.{0} (Fin 1))
      erw [hNInl]
      exact ComposableArrows.ext₀ rfl
    have hTgt : (nerve (Join (ULift.{0} (Fin 1)) (ULift.{0} (Fin 1)))).δ 0 α =
        ComposableArrows.mk₀ (Join.right (ULift.up (0 : Fin 1))) := by
      rw [yonedaEquiv_δ]
      have hInr0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{0} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply congrArg stdSimplex.map
        ext i
        fin_cases i
        rfl
      rw [← Category.assoc, hInr0, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      have hNInr := nerveJoinIso_inr (ULift.{0} (Fin 1)) (ULift.{0} (Fin 1))
      erw [hNInr]
      exact ComposableArrows.ext₀ rfl
    have hObj0 : α.obj 0 = Join.left (ULift.up (0 : Fin 1)) :=
      congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hSrc
    have hObj1 : α.obj 1 = Join.right (ULift.up (0 : Fin 1)) :=
      congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hTgt
    refine ComposableArrows.ext (fun i ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases i
      · exact hObj0
      · exact hObj1
    · have hj0 : j = 0 := by change j < 1 at hj; omega
      subst hj0
      have hSub : Subsingleton (α.obj 0 ⟶ α.obj 1) := by
        rw [hObj0, hObj1]
        exact inferInstanceAs (Subsingleton PUnit)
      exact @Subsingleton.elim _ hSub _ _
  have hEdgeEq (V : S.LiftedOpPoset.{0, 0}) (hV : V.val.down.unop ≠ ⊥) :
      let e01 : ComposableArrows BoolEndObj 1 :=
        SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{0}) (nerve S.LiftedOpPoset.{0, 0}) ≫ H)
      e01 = ComposableArrows.mk₁ (X₀ := BoolEndObj.obj) (X₁ := BoolEndObj.obj)
        (boolEndOf (decide (true ∈ V.val.down.unop))) := by
    intro e01
    let vV : (nerve S.LiftedOpPoset.{0, 0}) _⦋0⦌ := ComposableArrows.mk₀ V
    obtain ⟨h01, h02, h12⟩ := hConeArrow V
    set τ : (Δ[2] : SSet.{0}) ⟶ nerve BoolEndObj :=
      (simplicialJoinStdIso.{0} 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{0}) ×ₘ SSet.const vV) ≫ H
    set c2 : ComposableArrows BoolEndObj 2 := SSet.yonedaEquiv τ
    have hConstV : SSet.const vV =
        (stdSimplex.isoNerve 0).hom ≫
          nerveMap ((Functor.const (ULift.{0} (Fin 1))).obj V) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    have hMapV : simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{0}) ×ₘ
            ((stdSimplex.isoNerve 0).hom ≫
              nerveMap ((Functor.const (ULift.{0} (Fin 1))).obj V))) ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) =
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ (stdSimplex.isoNerve 0).hom) ≫
          simplicialJoinBifunctor.map
            (𝟙 _ ×ₘ nerveMap ((Functor.const (ULift.{0} (Fin 1))).obj V)) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1
    have hJoinV : simplicialJoinBifunctor.map
          (𝟙 _ ×ₘ nerveMap ((Functor.const (ULift.{0} (Fin 1))).obj V)) ≫
        (nerveJoinIso (ULift.{0} (Fin 1)) S.LiftedOpPoset.{0, 0}).inv =
        (nerveJoinIso (ULift.{0} (Fin 1)) (ULift.{0} (Fin 1))).inv ≫
          nerveMap (Join.mapPair (𝟭 _) ((Functor.const (ULift.{0} (Fin 1))).obj V)) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (nerveJoinIso_naturality (𝟭 _) ((Functor.const (ULift.{0} (Fin 1))).obj V)).symm
    have hPullCone (FJoin : Join (ULift.{0} (Fin 1)) S.LiftedOpPoset.{0, 0} ⥤ BoolEndObj) :
        SSet.yonedaEquiv ((simplicialJoinStdIso.{0} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.const vV) ≫
          simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) ≫
          (nerveJoinIso (ULift.{0} (Fin 1)) S.LiftedOpPoset.{0, 0}).inv ≫
          nerveMap FJoin) =
        ComposableArrows.mk₁
          (FJoin.map (X := Join.left (ULift.up (0 : Fin 1))) (Y := Join.right V) PUnit.unit) := by
      rw [hConstV, ← Category.assoc (simplicialJoinBifunctor.map _), hMapV, Category.assoc,
        ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ _)), hJoinV, Category.assoc,
        ← Category.assoc (simplicialJoinStdIso.{0} 0 0).inv,
        ← Category.assoc _ (nerveJoinIso _ _).inv, SSet.yonedaEquiv_comp, Category.assoc,
        hJoinEdge]
      refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun j hj ↦ ?_)
      have hj0 : j = 0 := by change j < 1 at hj; omega
      subst hj0
      change FJoin.map (X := Join.left (ULift.up (0 : Fin 1))) (Y := Join.right V) PUnit.unit =
        eqToHom rfl ≫
          FJoin.map (X := Join.left (ULift.up (0 : Fin 1))) (Y := Join.right V) PUnit.unit ≫
          eqToHom rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have he02_val : (nerve BoolEndObj).δ 1 c2 =
        ComposableArrows.mk₁ (X₀ := BoolEndObj.obj) (X₁ := BoolEndObj.obj)
          (boolEndOf (decide (true ∈ V.val.down.unop))) := by
      rw [h02]
      dsimp only [q']
      rw [hPullCone competingConeFunctorBool]
      refine ComposableArrows.ext (fun i ↦ ?_) (fun j hj ↦ ?_)
      · fin_cases i
        · rfl
        · exact ite_eq_right hV
      · have hj0 : j = 0 := by change j < 1 at hj; omega
        subst hj0
        change competingConeFunctorBool.map
            (X := Join.left (ULift.up (0 : Fin 1))) (Y := Join.right V) PUnit.unit =
          eqToHom rfl ≫ boolEndOf (decide (true ∈ V.val.down.unop)) ≫ eqToHom (ite_eq_right hV).symm
        dsimp only [competingConeFunctorBool]
        simp only [hV, ↓reduceDIte, eqToHom_refl, Category.id_comp]
    have he12_val : (nerve BoolEndObj).δ 0 c2 =
        ComposableArrows.mk₁ (X₀ := BoolEndObj.obj) (X₁ := BoolEndObj.obj)
          (boolEndOf true) := by
      rw [h12]
      dsimp only [sieveCone]
      rw [hGeq]
      simp only [Iso.hom_inv_id_assoc]
      rw [← Category.assoc (simplicialJoinStdIso.{0} 0 0).inv,
        ← Category.assoc _ (sieveLeftCone S), SSet.yonedaEquiv_comp, Category.assoc,
        sieveLeftCone_edge S V]
      have hTopBool : (⊤ : Opens Bool) ≠ ⊥ := fun h ↦ by
        have : true ∈ (⊥ : Opens Bool) := h ▸ trivial
        exact this
      have hIrrTop : irreducibleMap Bool (⊤ : Opens Bool) = ⊤ := by
        change (if (⊤ : Opens Bool) = ⊥ then (⊥ : Opens PUnit.{1}) else ⊤) = ⊤
        exact ite_eq_right hTopBool
      have hIrrV : irreducibleMap Bool V.val.down.unop = ⊤ := by
        change (if V.val.down.unop = ⊥ then (⊥ : Opens PUnit.{1}) else ⊤) = ⊤
        exact ite_eq_right hV
      have hObjTop : pointFunctorBoolEnd.obj ((irreducibleMapOp.{0, 0} Bool).obj (ULift.up (op ⊤))) =
          BoolEndObj.obj := by
        change (if irreducibleMap Bool (⊤ : Opens Bool) = ⊥ then BoolEndObj.pt else BoolEndObj.obj) =
          BoolEndObj.obj
        rw [hIrrTop]
        exact ite_eq_right hTopPUnit
      have hObjV : pointFunctorBoolEnd.obj ((irreducibleMapOp.{0, 0} Bool).obj V.val) =
          BoolEndObj.obj := by
        change (if irreducibleMap Bool V.val.down.unop = ⊥ then BoolEndObj.pt else BoolEndObj.obj) =
          BoolEndObj.obj
        rw [hIrrV]
        exact ite_eq_right hTopPUnit
      refine ComposableArrows.ext (fun i ↦ ?_) (fun j hj ↦ ?_)
      · fin_cases i
        · exact hObjTop
        · exact hObjV
      · have hj0 : j = 0 := by change j < 1 at hj; omega
        subst hj0
        change pointFunctorBoolEnd.map ((irreducibleMapOp.{0, 0} Bool).map
            (homOfLE (show LiftedOpensOp.of.{0, 0} (⊤ : Opens Bool) ≤ V.val from
              S.le_top _ V.property))) =
          eqToHom hObjTop ≫ boolEndOf true ≫ eqToHom hObjV.symm
        dsimp only [pointFunctorBoolEnd, irreducibleMapOp, LiftedOpensOp.of]
        have hIrrVNe : irreducibleMap Bool V.val.down.unop ≠ ⊥ := hIrrV.symm ▸ hTopPUnit
        simp only [hIrrVNe, ↓reduceDIte]
        rfl
    have hObj0 : c2.obj 0 = BoolEndObj.obj :=
      congrArg (fun a : ComposableArrows BoolEndObj 1 ↦ a.obj 0) he02_val
    have hObj1 : c2.obj 1 = BoolEndObj.obj :=
      congrArg (fun a : ComposableArrows BoolEndObj 1 ↦ a.obj 0) he12_val
    have hObj2 : c2.obj 2 = BoolEndObj.obj :=
      congrArg (fun a : ComposableArrows BoolEndObj 1 ↦ a.obj 1) he12_val
    have hComp : c2.map' 0 2 = c2.map' 0 1 ≫ c2.map' 1 2 :=
      c2.map_comp (homOfLE (by decide : (⟨0, by omega⟩ : Fin 3) ≤ ⟨1, by omega⟩))
        (homOfLE (by decide : (⟨1, by omega⟩ : Fin 3) ≤ ⟨2, by omega⟩))
    have hHom12 : c2.map' 1 2 = eqToHom hObj1 ≫ eqToHom hObj2.symm := by
      have h := composableArrows_map_eq_of_eq he12_val 0 1 (Nat.zero_le 1) le_rfl
      change c2.map' 1 2 = eqToHom hObj1 ≫ 𝟙 BoolEndObj.obj ≫ eqToHom hObj2.symm at h
      simpa only [Category.id_comp] using h
    have hHom02 : c2.map' 0 2 = eqToHom hObj0 ≫
        boolEndOf (decide (true ∈ V.val.down.unop)) ≫ eqToHom hObj2.symm :=
      composableArrows_map_eq_of_eq he02_val 0 1 (Nat.zero_le 1) le_rfl
    have hMapEq : (nerve BoolEndObj).δ 2 c2 =
        ComposableArrows.mk₁ (X₀ := BoolEndObj.obj) (X₁ := BoolEndObj.obj)
          (boolEndOf (decide (true ∈ V.val.down.unop))) := by
      refine ComposableArrows.ext (fun i ↦ by fin_cases i; exact hObj0; exact hObj1) (fun j hj ↦ ?_)
      have hj0 : j = 0 := by change j < 1 at hj; omega
      subst hj0
      change c2.map' 0 1 = eqToHom hObj0 ≫
        boolEndOf (decide (true ∈ V.val.down.unop)) ≫ eqToHom hObj1.symm
      have hCancel := hHom02.symm.trans (hComp.trans (by rw [hHom12]))
      have hRight : c2.map' 0 1 ≫ eqToHom hObj1 =
          eqToHom hObj0 ≫ boolEndOf (decide (true ∈ V.val.down.unop)) := by
        apply (cancel_mono (eqToHom hObj2.symm)).1
        simpa only [Category.assoc] using hCancel.symm
      rw [← Category.assoc, ← hRight, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    exact h01.symm.trans hMapEq
  have hT := hEdgeEq vTrue huTrueNe
  have hF := hEdgeEq vFalse huFalseNe
  have hEq := hT.symm.trans hF
  have hMap := composableArrows_map_eq_of_eq hEq 0 1 (Nat.zero_le 1) le_rfl
  simp only [ComposableArrows.map', eqToHom_refl, Category.id_comp, Category.comp_id] at hMap
  have hTrueMem : true ∈ vTrue.val.down.unop := rfl
  have hFalseMem : true ∉ vFalse.val.down.unop := fun h ↦ Bool.noConfusion h
  change decide (true ∈ vTrue.val.down.unop) = decide (true ∈ vFalse.val.down.unop) at hMap
  rw [decide_eq_true hTrueMem, decide_eq_false hFalseMem] at hMap
  exact Bool.noConfusion hMap

end

end HigherToposTheory.PointSheavesTrivialShapeExamples
