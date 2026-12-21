module

import HigherToposTheory.Chapter5.DerivedQuillenAdjunction
import HigherToposTheory.Chapter5.DerivedQuillenReplacementComparison
import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.Data.Fintype.Order

/-!
The constant-bottom and constant-top adjoints between two walking arrows
require both replacements. The source has all arrows fibrations and only
isomorphisms cofibrations. The target has the dual model structure.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet HigherToposTheory.DerivedQuillenAdjunction
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Disc (P : Type) [Preorder P] := discreteSimplicialCategory (Cat.of P)
private abbrev Underlying (P : Type) [Preorder P] := ForgetEnrichment SSet.{0} (Disc P)

private def original (P : Type) [Preorder P] : Underlying P ⥤ P where
  obj x := ForgetEnrichment.to (C := Disc P) SSet.{0} x
  map {x y} f := SSet.unitHomEquiv
    (ForgetEnrichment.to SSet.{0} x ⟶[SSet.{0}] ForgetEnrichment.to SSet.{0} y)
    (ForgetEnrichment.homTo SSet.{0} f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance originalHomSubsingleton (P : Type) [Preorder P] (x y : Underlying P) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  apply (SSet.unitHomEquiv (ForgetEnrichment.to SSet.{0} x ⟶[SSet.{0}]
    ForgetEnrichment.to SSet.{0} y)).injective
  change (original P).map f = (original P).map g
  exact Subsingleton.elim _ _

private def originalInverse (P : Type) [Preorder P] : P ⥤ Underlying P where
  obj x := ForgetEnrichment.of (C := Disc P) SSet.{0} x
  map f := ForgetEnrichment.homOf SSet.{0} ((SSet.unitHomEquiv _).symm f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def originalEquivalence (P : Type) [Preorder P] : Underlying P ≌ P where
  functor := original P
  inverse := originalInverse P
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)

private instance (P : Type) [CompleteLattice P] : HasFiniteLimits (Underlying P) where
  out _ _ _ := by
    let e := originalEquivalence P
    let := e.isEquivalence_functor
    exact Adjunction.hasLimitsOfShape_of_equivalence e.functor

private instance (P : Type) [CompleteLattice P] : HasFiniteColimits (Underlying P) where
  out _ _ _ := by
    let e := originalEquivalence P
    let := e.isEquivalence_functor
    exact Adjunction.hasColimitsOfShape_of_equivalence e.functor

@[instance_reducible] private def allFibrant (T : Type) [Category T] [HasFiniteLimits T] [HasFiniteColimits T] :
    ModelCategory T := by
  letI : CategoryWithCofibrations T := ⟨MorphismProperty.isomorphisms T⟩
  letI : CategoryWithFibrations T := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences T := ⟨⊤⟩
  exact {
    cm2 := by change (⊤ : MorphismProperty T).HasTwoOutOfThreeProperty; infer_instance
    cm3a := ⟨by intros; trivial⟩
    cm3b := ⟨by intros; trivial⟩
    cm3c := by change (MorphismProperty.isomorphisms T).IsStableUnderRetracts; infer_instance
    cm4a i _ hi _ _ := by
      let : IsIso i := hi.mem
      infer_instance
    cm4b i _ hi _ _ := by
      let : IsIso i := hi.mem
      infer_instance
    cm5a := ⟨fun {X _} f ↦ ⟨{
      Z := X
      i := 𝟙 X
      p := f
      hi := ⟨by change IsIso (𝟙 X); infer_instance, by trivial⟩
      hp := by trivial }⟩⟩
    cm5b := ⟨fun {X _} f ↦ ⟨{
      Z := X
      i := 𝟙 X
      p := f
      hi := by change IsIso (𝟙 X); infer_instance
      hp := ⟨by trivial, by trivial⟩ }⟩⟩ }

@[instance_reducible] private def allCofibrant (T : Type) [Category T] [HasFiniteLimits T] [HasFiniteColimits T] :
    ModelCategory T := by
  letI : CategoryWithCofibrations T := ⟨⊤⟩
  letI : CategoryWithFibrations T := ⟨MorphismProperty.isomorphisms T⟩
  letI : CategoryWithWeakEquivalences T := ⟨⊤⟩
  exact {
    cm2 := by change (⊤ : MorphismProperty T).HasTwoOutOfThreeProperty; infer_instance
    cm3a := ⟨by intros; trivial⟩
    cm3b := by change (MorphismProperty.isomorphisms T).IsStableUnderRetracts; infer_instance
    cm3c := ⟨by intros; trivial⟩
    cm4a _ p _ _ hp := by
      let : IsIso p := hp.mem
      infer_instance
    cm4b _ p _ hp _ := by
      let : IsIso p := hp.mem
      infer_instance
    cm5a := ⟨fun {_ Y} f ↦ ⟨{
      Z := Y
      i := f
      p := 𝟙 Y
      hi := ⟨by trivial, by trivial⟩
      hp := by change IsIso (𝟙 Y); infer_instance }⟩⟩
    cm5b := ⟨fun {_ Y} f ↦ ⟨{
      Z := Y
      i := f
      p := 𝟙 Y
      hi := by trivial
      hp := ⟨by change IsIso (𝟙 Y); infer_instance, by trivial⟩ }⟩⟩ }

private local instance : ModelCategory (Underlying (Fin 2)) := allFibrant _
private local instance : ModelCategory (Underlying Bool) := allCofibrant _

private def left : Disc (Fin 2) ⟶ Disc Bool :=
  discreteSimplicialMap (Cat.Hom.ofFunctor
    (@Monotone.functor (Fin 2) Bool _ _ (fun _ ↦ false) (fun _ _ _ ↦ le_rfl)))

private def right : Disc Bool ⟶ Disc (Fin 2) :=
  discreteSimplicialMap (Cat.Hom.ofFunctor
    (@Monotone.functor Bool (Fin 2) _ _ (fun _ ↦ 1) (fun _ _ _ ↦ le_rfl)))

private def homTerminal {P : Type} [Preorder P] (x y : Disc P)
    (h : (show P from x) ≤ (show P from y)) : IsTerminal (x ⟶[SSet.{0}] y) :=
  IsTerminal.ofUniqueHom (fun _ ↦ SSet.const (Y := x ⟶[SSet.{0}] y) (@homOfLE P _ _ _ h))
    (fun _ _ ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro a
      exact Subsingleton.elim (α := (show P from x) ⟶ (show P from y)) _ _)

private def enrichedAdj : SimplicialEnrichedAdjunction left right :=
  SimplicialEnrichedAdjunction.ofHomIso
    (fun x y ↦ (homTerminal x (right.obj y) (Fin.le_last (show Fin 2 from x))).uniqueUpToIso
      (homTerminal (left.obj x) y (show false ≤ (show Bool from y) from bot_le)))
    (fun x _ y ↦ (homTerminal (left.obj x) y (show false ≤ (show Bool from y) from bot_le)).hom_ext _ _)
    (fun x _ y ↦ (homTerminal (left.obj x) y (show false ≤ (show Bool from y) from bot_le)).hom_ext _ _)

private def ordinaryAdj : left.forget ⊣ right.forget :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x y ↦
        { toFun := fun _ ↦ (originalInverse (Fin 2)).map (@homOfLE (Fin 2) _ _ _ (Fin.le_last ((original (Fin 2)).obj x)))
          invFun := fun _ ↦ (originalInverse Bool).map (@homOfLE Bool _ _ _ (bot_le : false ≤ (original Bool).obj y))
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

private theorem quillen : IsQuillenAdjunction ordinaryAdj :=
  ⟨fun _ _ _ _ ↦ by trivial, fun _ _ _ _ ↦ ⟨by trivial, by trivial⟩⟩

private def homAxiom {P : Type} [CompleteLattice P] [ModelCategory (Underlying P)]
    (hi : ∀ ⦃a b x y : Underlying P⦄ (i : a ⟶ b) (p : x ⟶ y) [Cofibration i] [Fibration p],
      IsIso i ∨ IsIso p) : SimplicialModelHomAxiom (Disc P) where
  homTerminal x := homTerminal (P := P) (ForgetEnrichment.to SSet.{0} x) (ForgetEnrichment.to SSet.{0} (⊤_ (Underlying P)))
    (leOfHom ((original P).map (terminal.from x)))
  initialHom y := homTerminal (P := P) (ForgetEnrichment.to SSet.{0} (⊥_ (Underlying P))) (ForgetEnrichment.to SSet.{0} y)
    (leOfHom ((original P).map (initial.to y)))
  homGap {a b x y} i p ci fp := by
    have hg : IsIso (simplicialModelHomGap i p) := by
      rcases hi i p with hi | hp
      · let : IsIso (eHomWhiskerRight SSet.{0} i y) :=
          inferInstanceAs (IsIso (((eHomFunctor SSet.{0} (Underlying P)).flip.obj y).map i.op))
        let : IsIso (eHomWhiskerRight SSet.{0} i x) :=
          inferInstanceAs (IsIso (((eHomFunctor SSet.{0} (Underlying P)).flip.obj x).map i.op))
        apply (isIso_comp_right_iff _ (pullback.fst (eHomWhiskerLeft _ a p) (eHomWhiskerRight _ i y))).1
        rw [simplicialModelHomGap, pullback.lift_fst]
        infer_instance
      · let : IsIso (eHomWhiskerLeft SSet.{0} a p) :=
          inferInstanceAs (IsIso (((eHomFunctor SSet.{0} (Underlying P)).obj (op a)).map p))
        let : IsIso (eHomWhiskerLeft SSet.{0} b p) :=
          inferInstanceAs (IsIso (((eHomFunctor SSet.{0} (Underlying P)).obj (op b)).map p))
        apply (isIso_comp_right_iff _ (pullback.snd (eHomWhiskerLeft _ a p) (eHomWhiskerRight _ i y))).1
        rw [simplicialModelHomGap, pullback.lift_snd]
        infer_instance
    exact ⟨inferInstance, fun _ _ _ _ _ ↦ inferInstance⟩

private def sourceAxiom : SimplicialModelHomAxiom (Disc (Fin 2)) :=
  homAxiom fun {_ _ _ _} i _ hi _ ↦ .inl (show IsIso i from hi.mem)

private def targetAxiom : SimplicialModelHomAxiom (Disc Bool) :=
  homAxiom fun {_ _ _ _} _ p _ hp ↦ .inr (show IsIso p from hp.mem)

private def x : bifibrant (Disc (Fin 2)) := by
  let a : Underlying (Fin 2) := ForgetEnrichment.of SSet.{0} (show Fin 2 from 0)
  let E := originalEquivalence (Fin 2)
  let : E.functor.IsEquivalence := E.isEquivalence_functor
  have : IsIso (E.functor.map (initial.to a)) :=
    isIso_of_isInitial (IsInitial.isInitialObj E.functor _ initialIsInitial) (Fin.isInitialZero 2) _
  exact ⟨ForgetEnrichment.to SSet.{0} a,
    ⟨⟨isIso_of_reflects_iso (initial.to a) E.functor⟩, ⟨by trivial⟩⟩⟩

private def y : bifibrant (Disc Bool) := by
  let b : Underlying Bool := ForgetEnrichment.of SSet.{0} (show Bool from true)
  let E := originalEquivalence Bool
  let : E.functor.IsEquivalence := E.isEquivalence_functor
  have : IsIso (E.functor.map (terminal.from b)) :=
    isIso_of_isTerminal (show IsTerminal (E.functor.obj b) from Preorder.isTerminalTop Bool)
      (IsTerminal.isTerminalObj E.functor _ terminalIsTerminal) _
  exact ⟨ForgetEnrichment.to SSet.{0} b,
    ⟨⟨by trivial⟩, ⟨isIso_of_reflects_iso (terminal.from b) E.functor⟩⟩⟩

example : ¬ IsIso (leftReplacement quillen x) := by
  intro hi
  let f := (original Bool).map (leftReplacement quillen x)
  let : IsIso f := (original Bool).map_isIso _
  let b : Underlying Bool := ForgetEnrichment.of SSet.{0} (leftObj quillen x).val
  let : IsIso (terminal.from b) := (show Fibration (terminal.from b) from
    (leftObj quillen x).property.2).mem
  have ht : IsTerminal b :=
    IsTerminal.ofIso terminalIsTerminal (asIso (terminal.from b)).symm
  have h : (show Bool from (leftObj quillen x).val) = true :=
    le_antisymm le_top (leOfHom ((original Bool).map (ht.from (ForgetEnrichment.of SSet.{0} (show Bool from true)))))
  have hb := leOfHom (inv f)
  change (show Bool from (leftObj quillen x).val) ≤ false at hb
  rw [h] at hb
  exact (by decide : ¬ true ≤ false) hb

example : ¬ IsIso (rightReplacement quillen y) := by
  intro hi
  let f := (original (Fin 2)).map (rightReplacement quillen y)
  let : IsIso f := (original (Fin 2)).map_isIso _
  let a : Underlying (Fin 2) := ForgetEnrichment.of SSet.{0} (rightObj quillen y).val
  let : IsIso (initial.to a) := (show Cofibration (initial.to a) from
    (rightObj quillen y).property.1).mem
  have ht : IsInitial a := IsInitial.ofIso initialIsInitial (asIso (initial.to a))
  have h : (show Fin 2 from (rightObj quillen y).val) = 0 :=
    le_antisymm (leOfHom ((original (Fin 2)).map (ht.to (ForgetEnrichment.of SSet.{0} (show Fin 2 from 0)))))
      (Fin.zero_le _)
  have hb := leOfHom (inv f)
  change (1 : Fin 2) ≤ (show Fin 2 from (rightObj quillen y).val) at hb
  rw [h] at hb
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hb

example :
    IsCocartesianEdge (nerveProjection left) (coherentNerveEdgeOfPoint (leftPoint quillen x)).val ∧
    IsCartesianEdge (nerveProjection left) (coherentNerveEdgeOfPoint (rightPoint quillen enrichedAdj y)).val :=
  ⟨leftEdge_isCocartesian quillen sourceAxiom targetAxiom x,
    rightEdge_isCartesian quillen sourceAxiom targetAxiom enrichedAdj y⟩

local notation "Q[" T "]" => MorphismProperty.Q (weakEquivalences T)

private def cofibrantInput : CofibrantObject (Underlying (Fin 2)) :=
  ⟨ForgetEnrichment.of SSet.{0} x.val, x.property.1⟩

private def fibrantInput : FibrantObject (Underlying Bool) :=
  ⟨ForgetEnrichment.of SSet.{0} y.val, y.property.2⟩

-- The ordinary comparison uses the very arrow whose enriched point gives the
-- cocartesian transition. This arrow goes from false to true before localization.
example :
    quillen.leftReplacementIso.hom.app cofibrantInput =
      quillen.leftComparison.app cofibrantInput.obj ≫
        (Q[Underlying Bool]).map (leftReplacement quillen x) :=
  quillen.leftReplacementIso_hom_app cofibrantInput

-- The right-hand comparison uses the noninvertible 0-to-1 replacement arrow.
example :
    quillen.rightReplacementIso.inv.app fibrantInput =
      (Q[Underlying (Fin 2)]).map (rightReplacement quillen y) ≫
        quillen.rightComparison.app fibrantInput.obj :=
  quillen.rightReplacementIso_inv_app fibrantInput

-- The derived Hom bijection applies to the image of this specific mixed edge,
-- with moving endpoints given by the original source and the left replacement.
example :
    quillen.derivedAdjunction.homEquiv
        ((Q[Underlying (Fin 2)]).obj cofibrantInput.obj)
        ((Q[Underlying Bool]).obj (ForgetEnrichment.of SSet.{0} (leftObj quillen x).val))
        (quillen.leftReplacementIso.hom.app cofibrantInput) =
      (Q[Underlying (Fin 2)]).map
        (ordinaryAdj.homEquiv _ _ (leftReplacement quillen x)) ≫
        quillen.rightComparison.app (ForgetEnrichment.of SSet.{0} (leftObj quillen x).val) := by
  rw [quillen.leftReplacementIso_hom_app]
  exact quillen.derived_homEquiv (leftReplacement quillen x)

example :
    let leftTarget : FibrantObject (Underlying Bool) :=
      ⟨ForgetEnrichment.of SSet.{0} (leftObj quillen x).val, (leftObj quillen x).property.2⟩
    quillen.derivedAdjunction.unit.app ((Q[Underlying (Fin 2)]).obj cofibrantInput.obj) ≫
        quillen.rightDerived.map (quillen.leftReplacementIso.hom.app cofibrantInput) ≫
        quillen.rightReplacementIso.hom.app leftTarget =
      (Q[Underlying (Fin 2)]).map
          (ordinaryAdj.unit.app cofibrantInput.obj ≫ right.forget.map (leftReplacement quillen x)) ≫
        (IsQuillenAdjunction.localizedWeakEquivalenceIso
          (rightReplacement quillen (leftObj quillen x))).inv :=
  quillen.transportedReplacementUnit cofibrantInput

-- Keep the ordinary and enriched counits of this fixture aligned on the
-- original target, so the localized formula uses the same right mixed point.
example :
    simplicialCounitMate left right (rightObj quillen y).val (enrichedAdj.counit.app y.val) =
      simplicialCounitMate left right (rightObj quillen y).val
        (ForgetEnrichment.homTo SSet.{0} (ordinaryAdj.counit.app fibrantInput.obj)) := by
  congr 1

example :
    let rightSource : CofibrantObject (Underlying (Fin 2)) :=
      ⟨ForgetEnrichment.of SSet.{0} (rightObj quillen y).val, (rightObj quillen y).property.1⟩
    quillen.leftReplacementIso.inv.app rightSource ≫
        quillen.leftDerived.map (quillen.rightReplacementIso.inv.app fibrantInput) ≫
        quillen.derivedAdjunction.counit.app ((Q[Underlying Bool]).obj fibrantInput.obj) =
      (IsQuillenAdjunction.localizedWeakEquivalenceIso
          (leftReplacement quillen (rightObj quillen y))).inv ≫
        (Q[Underlying Bool]).map
          (left.forget.map (rightReplacement quillen y) ≫ ordinaryAdj.counit.app fibrantInput.obj) :=
  quillen.transportedReplacementCounit fibrantInput

-- The all-cofibrant side also tests naturality on the walking arrow itself.
private def walkingCofibrant (b : Bool) : CofibrantObject (Underlying Bool) :=
  ⟨ForgetEnrichment.of SSet.{0} (b : Disc Bool), ⟨by trivial⟩⟩

private def walkingArrow : walkingCofibrant false ⟶ walkingCofibrant true :=
  ⟨(originalInverse Bool).map (homOfLE (show false ≤ true from bot_le))⟩

example :
    (IsQuillenAdjunction.localizedLeftReplacement (𝟭 (Underlying Bool))).map walkingArrow =
      (Q[Underlying Bool]).map (FibrantObject.HoCat.resolutionMap walkingArrow.hom) :=
  IsQuillenAdjunction.localizedLeftReplacement_map _ _ (FibrantObject.HoCat.resolutionMap_fac _)

example : ¬ IsIso walkingArrow.hom := by
  intro h
  let f := (original Bool).map walkingArrow.hom
  let : IsIso f := (original Bool).map_isIso _
  exact (by decide : ¬ true ≤ false) (leOfHom (inv f))
