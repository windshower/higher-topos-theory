module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.HomotopyPushout
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.SimplicialSetInduction
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Generation of simplicial sets by projective poset colimits

[HTT Lemma A.3.6.9, pp. 899–900](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=917).
The criterion is used in Proposition A.3.6.10 for the class of parameters for
which the product comparison exhibits a homotopy product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

/-- Closure under the actual colimits of projectively cofibrant diagrams of
simplicial sets indexed by small posets. -/
def IsClosedUnderProjectivePosetColimits (P : SSet.{u} → Prop) : Prop :=
  ∀ (J : Type u) [PartialOrder J] (F : J ⥤ SSet.{u}),
    (letI := projectiveKanQuillenModelCategory J; IsCofibrant F) →
      (∀ j, P (F.obj j)) → P (colimit F)

/-- Membership is invariant in both directions along geometric weak equivalences. -/
def IsStableUnderSimplicialWeakEquivalences (P : SSet.{u} → Prop) : Prop :=
  ∀ ⦃X Y : SSet.{u}⦄ (f : X ⟶ Y), simplicialGeometricWeakEquivalences f → (P X ↔ P Y)

noncomputable section

local instance projectivePosetColimitsKanModel : ModelCategory SSet.{u} :=
  kanQuillenModelCategory

private theorem IsStableUnderSimplicialWeakEquivalences.iso {P : SSet.{u} → Prop}
    (hP : IsStableUnderSimplicialWeakEquivalences P) {X Y : SSet.{u}} (e : X ≅ Y) :
    P X ↔ P Y :=
  hP e.hom (by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    exact MorphismProperty.of_isIso _ _)

-- The lifting test also works on small categories whose object universe differs
-- from that of the simplicial sets.
private abbrev HasProjectiveLifts {J : Type v} [SmallCategory J] (F : J ⥤ SSet.{u}) :=
  ∀ ⦃A B : J ⥤ SSet.{u}⦄ (p : A ⟶ B),
    (∀ j, trivialFibrations SSet (p.app j)) →
    ∀ b : F ⟶ B, ∃ l : F ⟶ A, l ≫ p = b

private theorem projectiveCofibrant_of_lifts {J : Type u} [SmallCategory J]
    {F : J ⥤ SSet.{u}} (hF : HasProjectiveLifts F) :
    letI := projectiveKanQuillenModelCategory J
    IsCofibrant F := by
  let := projectiveKanQuillenModelCategory J
  rw [isCofibrant_iff, cofibration_iff, projectiveKanQuillenModelCategory_cofibrations]
  refine (projectiveCofibrations_iff _).2 fun {_ _} p hp hw ↦ ⟨fun {_ b} _ ↦ ?_⟩
  obtain ⟨l, hl⟩ := hF p (fun j ↦ (mem_trivialFibrations_iff _).2
    ⟨(projectiveFibrations_iff p).1 hp j, (diagramWeakEquivalences_iff p).1 hw j⟩) b
  exact ⟨⟨{ l := l, fac_left := initialIsInitial.hom_ext _ _, fac_right := hl }⟩⟩

-- Regard a thin skeletal indexing category as a poset, lifting its object
-- universe to the universe of the simplicial sets.
@[instance_reducible] private def homPartialOrder (J : Type v) [SmallCategory J]
    (h : ∀ ⦃i j : J⦄, (i ⟶ j) → (j ⟶ i) → i = j) :
    PartialOrder (ULift.{u} J) where
  le i j := Nonempty (i.down ⟶ j.down)
  le_refl i := ⟨𝟙 i.down⟩
  le_trans _ _ _ f g := ⟨f.some ≫ g.some⟩
  le_antisymm i j f g := ULift.ext (h f.some g.some)

@[reducible] private def homOrderEquivalence (J : Type v) [SmallCategory J] [Quiver.IsThin J]
    (h : ∀ ⦃i j : J⦄, (i ⟶ j) → (j ⟶ i) → i = j) :
    letI := homPartialOrder.{u} J h
    ULift.{u} J ≌ J := by
  letI := homPartialOrder.{u} J h
  exact
    { functor := { obj := ULift.down, map := fun f ↦ (leOfHom f : Nonempty _).some,
                   map_id := fun _ ↦ Subsingleton.elim _ _,
                   map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      inverse := { obj := ULift.up, map := fun f ↦ homOfLE ⟨f⟩ }
      unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (fun _ ↦ Subsingleton.elim _ _) }

private theorem mem_of_thin_colimit {J : Type v} [SmallCategory J] [Quiver.IsThin J]
    {P : SSet.{max u v} → Prop} (hW : IsStableUnderSimplicialWeakEquivalences P)
    (hcol : IsClosedUnderProjectivePosetColimits P)
    (h : ∀ ⦃i j : J⦄, (i ⟶ j) → (j ⟶ i) → i = j)
    {F : J ⥤ SSet.{max u v}} (hF : HasProjectiveLifts F)
    (hobj : ∀ j, P (F.obj j)) {c : Cocone F} (hc : IsColimit c) : P c.pt := by
  let := homPartialOrder.{u} J h
  let e := homOrderEquivalence.{u} J h
  have hLift : HasProjectiveLifts (e.functor ⋙ F) := by
    intro A B p hp b
    let b' : F ⟶ e.inverse ⋙ B :=
      { app := fun j ↦ b.app ⟨j⟩
        naturality := fun i j f ↦ by
          simpa only [Functor.comp_map, show e.functor.map (e.inverse.map f) = f from
            Subsingleton.elim _ _] using b.naturality (e.inverse.map f) }
    obtain ⟨l, hl⟩ := hF (whiskerLeft e.inverse p) (fun _ ↦ hp _) b'
    refine ⟨whiskerLeft e.functor l, ?_⟩
    exact NatTrans.ext (funext fun j ↦ NatTrans.congr_app hl j.down)
  exact (hW.iso ((colimit.isColimit _).coconePointUniqueUpToIso
    (hc.whiskerEquivalence e))).1
    (hcol _ _ (projectiveCofibrant_of_lifts hLift) fun j ↦ hobj j.down)

private theorem initialLift {X A B : SSet.{u}} (p : A ⟶ B)
    (hp : trivialFibrations SSet p) (b : X ⟶ B) :
    ∃ l : X ⟶ A, l ≫ p = b := by
  let : Cofibration (initial.to X) := (modelCategoryQuillen.cofibration_iff _).2 inferInstance
  obtain ⟨h₁, h₂⟩ := (mem_trivialFibrations_iff _).1 hp
  let sq : CommSq (initial.to A) (initial.to X) p b := ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

private theorem mem_coproduct {P : SSet.{u} → Prop} (hW : IsStableUnderSimplicialWeakEquivalences P)
    (hcol : IsClosedUnderProjectivePosetColimits P)
    {I : Type u} (X : I → SSet.{u}) (hX : ∀ i, P (X i)) : P (∐ X) := by
  refine mem_of_thin_colimit.{u,u} hW hcol (fun {_ _} f _ ↦ Discrete.ext (Discrete.eq_of_hom f))
    (F := Discrete.functor X) ?_ (fun i ↦ hX i.as) (coproductIsCoproduct X)
  intro A B p hp b
  choose l hl using fun j ↦ initialLift (p.app j) (hp j) (b.app j)
  exact ⟨Discrete.natTrans l, NatTrans.ext (funext hl)⟩

private theorem extendLift {X Y A B A' B' : SSet.{u}} {i : X ⟶ Y}
    (hi : Cofibration i) {p : A ⟶ B} {q : A' ⟶ B'}
    (hq : trivialFibrations SSet q) {a : A ⟶ A'} {b : B ⟶ B'}
    (hpq : a ≫ q = p ≫ b) {s : X ⟶ B} {t : Y ⟶ B'}
    (hst : i ≫ t = s ≫ b) {l : X ⟶ A} (hl : l ≫ p = s) :
    ∃ l' : Y ⟶ A', i ≫ l' = l ≫ a ∧ l' ≫ q = t := by
  obtain ⟨h₁, h₂⟩ := (mem_trivialFibrations_iff _).1 hq
  let sq : CommSq (l ≫ a) i q t :=
    ⟨by rw [Category.assoc, hpq, ← Category.assoc, hl, hst]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private theorem span_hasProjectiveLifts {X Y Z : SSet.{u}} {i : X ⟶ Y} {j : X ⟶ Z}
    (hi : Cofibration i) (hj : Cofibration j) : HasProjectiveLifts (span i j) := by
  intro A B p hp b
  obtain ⟨l, hl⟩ := initialLift (p.app WalkingSpan.zero) (hp _) (b.app _)
  obtain ⟨l₀, hn₀, hl₀⟩ := extendLift hi (hp WalkingSpan.left)
    (p.naturality WalkingSpan.Hom.fst) (b.naturality WalkingSpan.Hom.fst) hl
  obtain ⟨l₁, hn₁, hl₁⟩ := extendLift hj (hp WalkingSpan.right)
    (p.naturality WalkingSpan.Hom.snd) (b.naturality WalkingSpan.Hom.snd) hl
  refine ⟨spanHomMk l l₀ l₁ hn₀ hn₁, ?_⟩
  apply NatTrans.ext
  funext j
  cases j with
  | none => exact hl
  | some j => cases j <;> assumption

/-- Actual pushouts of members along a monomorphism stay in the class. The
cofibrant replacement resolves both legs of the original span. -/
theorem IsClosedUnderProjectivePosetColimits.mem_of_isPushout {P : SSet.{u} → Prop}
    (hcol : IsClosedUnderProjectivePosetColimits P) (hW : IsStableUnderSimplicialWeakEquivalences P)
    {X Y Z W : SSet.{u}} {i : X ⟶ Y} {j : X ⟶ Z} {g : Y ⟶ W} {f : Z ⟶ W}
    (sq : IsPushout i j g f) (hj : Mono j) (hX : P X) (hY : P Y) (hZ : P Z) : P W := by
  let R := CofibrantSpanResolution.ofSpan i j
  let : Cofibration j := (modelCategoryQuillen.cofibration_iff _).2 hj
  have hcof (T : SSet.{u}) : IsCofibrant T :=
    (modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have hc := (isHomotopyPushout_iff sq.toCommSq R).1
    (isHomotopyPushout_of_isPushout sq (Or.inl ⟨hcof X, hcof Y⟩))
  have hR : P (pushout R.i R.j) := by
    refine mem_of_thin_colimit.{u,0} hW hcol ?_
      (span_hasProjectiveLifts R.cofibration_i R.cofibration_j) ?_
      (colimit.isColimit (span R.i R.j))
    · intro a b f g
      change WidePushoutShape.Hom a b at f
      change WidePushoutShape.Hom b a at g
      cases f <;> cases g
      rfl
    · rintro (_ | _ | _)
      · exact (hW R.π ((weakEquivalence_iff _).1 R.weakEquivalence_π)).2 hX
      · exact (hW R.π₀ ((weakEquivalence_iff _).1 R.weakEquivalence_π₀)).2 hY
      · exact (hW R.π₁ ((weakEquivalence_iff _).1 R.weakEquivalence_π₁)).2 hZ
  exact (hW (R.comparison sq.toCommSq) ((weakEquivalence_iff _).1 hc)).1 hR

private theorem sequential_hasProjectiveLifts (F : ℕ ⥤ SSet.{u})
    (hF : ∀ (n : ℕ), Cofibration (F.map (homOfLE (Nat.le_succ n)))) :
    HasProjectiveLifts F := by
  intro A B p hp b
  let stage (n : ℕ) := {l : F.obj n ⟶ A.obj n // l ≫ p.app n = b.app n}
  have start : Nonempty (stage 0) := by
    obtain ⟨l, hl⟩ := initialLift (p.app 0) (hp 0) (b.app 0)
    exact ⟨⟨l, hl⟩⟩
  have step (n : ℕ) (l : stage n) :
      ∃ l' : stage (n + 1), F.map (homOfLE (Nat.le_succ n)) ≫ l'.val =
        l.val ≫ A.map (homOfLE (Nat.le_succ n)) := by
    let a := homOfLE (Nat.le_succ n)
    obtain ⟨l', hn, hl⟩ := extendLift (hF n) (hp (n + 1))
      (p.naturality a) (b.naturality a) l.prop
    exact ⟨⟨l', hl⟩, hn⟩
  let l : ∀ n, stage n := Nat.rec start.some fun n ln ↦ (step n ln).choose
  refine ⟨NatTrans.ofSequence (fun n ↦ (l n).val)
    (fun n ↦ (step n (l n)).choose_spec), ?_⟩
  exact NatTrans.ext (funext fun n ↦ (l n).prop)

/-- **HTT Lemma A.3.6.9.** Every simplicial set is in a class containing
`Δ[0]), invariant under weak homotopy equivalence, and closed under actual
colimits of projectively cofibrant small poset diagrams. -/
theorem simplicialSet_mem_of_projectivePosetColimits (P : SSet.{u} → Prop)
    (hpoint : P Δ[0]) (hW : IsStableUnderSimplicialWeakEquivalences P)
    (hcol : IsClosedUnderProjectivePosetColimits P) (X : SSet.{u}) : P X := by
  refine simplicialSet_induction P (fun e ↦ (hW.iso e).1)
    (fun _ ↦ mem_coproduct hW hcol) ?_ (hcol.mem_of_isPushout hW) ?_ X
  · intro n
    let f : (Δ[n] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    exact (hW f (simplicialGeometricWeakEquivalences_stdSimplex f)).2 hpoint
  · intro F hF hobj
    exact mem_of_thin_colimit.{u,0} hW hcol
      (fun {_ _} f g ↦ le_antisymm (leOfHom f) (leOfHom g))
      (sequential_hasProjectiveLifts F fun n ↦
        (modelCategoryQuillen.cofibration_iff _).2 (hF (homOfLE (Nat.le_succ n))))
      hobj (colimit.isColimit F)

end

end HigherToposTheory
