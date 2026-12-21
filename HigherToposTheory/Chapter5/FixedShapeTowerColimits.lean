module

public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.RelativeColimitEquivalence
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Fixed-shape colimits in strict inverse limits

This is the fixed-shape form of the construction in
[HTT Lemma 5.3.4.12(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=416). We use the actual
strict inverse limit of the given tower, with its original projections. The
shape of the colimits may be any simplicial set. The compactness assertion
in part (2) is separate.
-/

public section

open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

private abbrev towerStep (n : ℕ) : (op (n + 1) : ℕᵒᵖ) ⟶ op n :=
  (homOfLE (Nat.le_add_right n 1)).op

private theorem lift_to_tower_limit {A B : SSet.{u}} (i : A ⟶ B)
    (F : ℕᵒᵖ ⥤ SSet.{u}) (a : A ⟶ limit F)
    (h₀ : HasLiftingProperty i (terminal.from (F.obj (op 0))))
    (hs : ∀ n, HasLiftingProperty i (F.map (towerStep n))) :
    ∃ b : B ⟶ limit F, i ≫ b = a := by
  let stage (n : ℕ) := {b : B ⟶ F.obj (op n) // i ≫ b = a ≫ limit.π F (op n)}
  let base : CommSq (a ≫ limit.π F (op 0)) i (terminal.from (F.obj (op 0)))
      (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  let first : stage 0 := ⟨base.lift, base.fac_left⟩
  let step (n : ℕ) (b : stage n) : {v : stage (n + 1) // v.val ≫ F.map (towerStep n) = b.val} := by
    letI := hs n
    let square : CommSq (a ≫ limit.π F (op (n + 1))) i (F.map (towerStep n)) b.val :=
      ⟨by rw [Category.assoc, limit.w, b.property]⟩
    exact ⟨⟨square.lift, square.fac_left⟩, square.fac_right⟩
  let choices : ∀ n, stage n := Nat.rec first (fun n b ↦ (step n b).val)
  let legs : (Functor.const ℕᵒᵖ).obj B ⟶ F :=
    NatTrans.ofOpSequence (fun n ↦ (choices n).val) (fun n ↦ by
      change 𝟙 B ≫ _ = _
      rw [Category.id_comp]
      exact (step n (choices n)).property.symm)
  refine ⟨limit.lift F ⟨B, legs⟩, limit.hom_ext fun n ↦ ?_⟩
  rw [Category.assoc, limit.lift_π]
  exact (choices n.unop).property

private theorem quasicategory_limit_tower (F : ℕᵒᵖ ⥤ SSet.{u})
    [Quasicategory (F.obj (op 0))]
    (hs : ∀ n, categoricalFibrations (F.map (towerStep n))) : Quasicategory (limit F) := by
  apply (quasicategory_iff_categoricalFibrations_terminal_from _).2
  intro A B i hi
  refine ⟨fun {a b} square ↦ ?_⟩
  obtain ⟨l, hl⟩ := lift_to_tower_limit i F a
    ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance _ hi)
    (fun n ↦ hs n _ hi)
  exact ⟨⟨l, hl, terminal.hom_ext _ _⟩⟩

private abbrev coneInclusion (K : SSet.{u}) := simplicialJoinInl K (Δ[0] : SSet.{u})

private abbrev coneRestriction {K C : SSet.{u}}
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialUndercategoryChange (r := coneInclusion K ≫ c) c (coneInclusion K) (𝟙 C) (by simp)

private theorem relativeConeRestriction_isTrivial {K C D : SSet.{u}} {f : C ⟶ D}
    [InnerFibration f] (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hc : IsColimitDiagram c) (hd : IsColimitDiagram (c ≫ f)) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (coneInclusion K) c f) := by
  let : Mono (coneInclusion K) := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  apply (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_categoricalEquivalences
    (coneInclusion K) c f).2
  have hC : trivialKanFibrations (coneRestriction c) :=
    (isColimitDiagram_iff_trivialKanFibrations_coneRestriction c).1 hc
  have hD : trivialKanFibrations (coneRestriction (c ≫ f)) :=
    (isColimitDiagram_iff_trivialKanFibrations_coneRestriction (c ≫ f)).1 hd
  let p : relativeSimplicialUndercategory (coneInclusion K) c f ⟶ _ := pullback.fst _ _
  have hp : trivialKanFibrations p := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hD ⊢
    exact (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _).flip hD
  have weaker {X Y : SSet.{u}} {p : X ⟶ Y} (h : trivialKanFibrations p) :
      categoricalEquivalences p := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences] at h
    exact h.2
  apply categoricalEquivalences.of_postcomp _ p (weaker hp)
  rw [simplicialUndercategoryRelativeComparison_fst]
  exact weaker hC

private theorem isColimitDiagram_iff_joinLift {K C : SSet.{u}}
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram c ↔ ∀ {A B : SSet.{u}} (j : A ⟶ B), Mono j →
      ∀ (a : simplicialJoin (simplicialJoin K Δ[0]) A ⟶ C) (b : simplicialJoin K B ⟶ C),
        simplicialJoinInl _ _ ≫ a = c → simplicialJoinInl _ _ ≫ b = coneInclusion K ≫ c →
        simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 A) ≫ a =
          simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b →
        ∃ l : simplicialJoin (simplicialJoin K Δ[0]) B ⟶ C,
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ l = a ∧
          simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 B) ≫ l = b := by
  rw [isColimitDiagram_iff_trivialKanFibrations_coneRestriction, trivialKanFibrations_eq_rlp_monomorphisms]
  constructor
  · intro h A B j hj a b ha hb hab
    let a' := (simplicialUndercategoryHomEquiv c A).symm ⟨a, ha⟩
    let b' := (simplicialUndercategoryHomEquiv (coneInclusion K ≫ c) B).symm ⟨b, hb⟩
    have hw₀ : a' ≫ coneRestriction c = j ≫ b' := by
      apply (simplicialUndercategoryHomEquiv (coneInclusion K ≫ c) A).injective
      apply Subtype.ext
      rw [coneRestriction, simplicialUndercategoryHomEquiv_change,
        simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
      simpa only [a', b', Equiv.apply_symm_apply] using hab
    let sq : CommSq a' j (coneRestriction c) b' := ⟨hw₀⟩
    let := h j hj
    let l := (simplicialUndercategoryHomEquiv c B sq.lift).val
    refine ⟨l, ?_, ?_⟩
    · have eqn := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv c A z).val) sq.fac_left
      simpa only [l, a', simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply] using eqn
    · have eqn := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (coneInclusion K ≫ c) B z).val)
        sq.fac_right
      simpa only [l, b', coneRestriction, simplicialUndercategoryHomEquiv_change,
        Category.comp_id, Equiv.apply_symm_apply] using eqn
  · intro h A B j hj
    refine ⟨fun {a' b'} sq ↦ ?_⟩
    let a := simplicialUndercategoryHomEquiv c A a'
    let b := simplicialUndercategoryHomEquiv (coneInclusion K ≫ c) B b'
    have hab := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (coneInclusion K ≫ c) A z).val)
      sq.w
    rw [simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_naturality, Category.comp_id] at hab
    obtain ⟨l, hlA, hlB⟩ := h j hj a.val b.val a.property b.property hab
    have hl : simplicialJoinInl _ B ≫ l = c := by
      have h := simplicialJoinInl_naturality (𝟙 (simplicialJoin K Δ[0])) j
      rw [Category.id_comp] at h
      rw [← h, Category.assoc, hlA]
      exact a.property
    let l' := (simplicialUndercategoryHomEquiv c B).symm ⟨l, hl⟩
    refine ⟨⟨l', ?_, ?_⟩⟩
    · apply (simplicialUndercategoryHomEquiv c A).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality]
      simpa only [l', a, Equiv.apply_symm_apply] using hlA
    · apply (simplicialUndercategoryHomEquiv (coneInclusion K ≫ c) B).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
      simpa only [l', b, Equiv.apply_symm_apply] using hlB

private theorem exists_compatible_joinLift {K X Y A B : SSet.{u}} (f : X ⟶ Y)
    [InnerFibration f] (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (hc : IsColimitDiagram c) (hf : IsColimitDiagram (c ≫ f)) (j : A ⟶ B) (hj : Mono j)
    (a : simplicialJoin (simplicialJoin K Δ[0]) A ⟶ X) (b : simplicialJoin K B ⟶ X)
    (d : simplicialJoin (simplicialJoin K Δ[0]) B ⟶ Y)
    (ha : simplicialJoinInl _ _ ≫ a = c) (hb : simplicialJoinInl _ _ ≫ b = coneInclusion K ≫ c)
    (hd : simplicialJoinInl _ _ ≫ d = c ≫ f)
    (hab : simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 A) ≫ a =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b)
    (had : simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ d = a ≫ f)
    (hbd : simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 B) ≫ d = b ≫ f) :
    ∃ l : simplicialJoin (simplicialJoin K Δ[0]) B ⟶ X,
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ l = a ∧
      simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 B) ≫ l = b ∧ l ≫ f = d := by
  let k := coneInclusion K
  let a' := (simplicialUndercategoryHomEquiv c A).symm ⟨a, ha⟩
  let b' := (simplicialUndercategoryHomEquiv (k ≫ c) B).symm ⟨b, hb⟩
  let d' := (simplicialUndercategoryHomEquiv (c ≫ f) B).symm ⟨d, hd⟩
  let rel := simplicialUndercategoryRelativeComparison k c f
  let g : B ⟶ relativeSimplicialUndercategory k c f := pullback.lift b' d' (by
    apply (simplicialUndercategoryHomEquiv (k ≫ c ≫ f) B).injective
    apply Subtype.ext
    simpa only [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id, b', d', Equiv.apply_symm_apply] using hbd.symm)
  let square : CommSq a' j rel g := ⟨by
    apply pullback.hom_ext
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_fst, Category.assoc,
        pullback.lift_fst]
      apply (simplicialUndercategoryHomEquiv (k ≫ c) A).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality,
        Category.comp_id]
      simpa only [a', b', Equiv.apply_symm_apply] using hab
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_snd, Category.assoc,
        pullback.lift_snd]
      apply (simplicialUndercategoryHomEquiv (c ≫ f) A).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      simpa only [a', d', Equiv.apply_symm_apply] using had.symm⟩
  have h := relativeConeRestriction_isTrivial c hc hf
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  let : HasLiftingProperty j rel := h j hj
  let l := (simplicialUndercategoryHomEquiv c B square.lift).val
  have hfst : square.lift ≫ coneRestriction c = b' := by
    rw [coneRestriction, ← simplicialUndercategoryRelativeComparison_fst (q := f), ← Category.assoc]
    change (square.lift ≫ rel) ≫ _ = _
    rw [square.fac_right, pullback.lift_fst]
  have hsnd : square.lift ≫
      simplicialUndercategoryChange (r := c ≫ f) c (𝟙 _) f (by simp) = d' := by
    rw [← simplicialUndercategoryRelativeComparison_snd (i := k), ← Category.assoc]
    change (square.lift ≫ rel) ≫ _ = _
    rw [square.fac_right, pullback.lift_snd]
  refine ⟨l, ?_, ?_, ?_⟩
  · have eqn := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv c A z).val) square.fac_left
    simpa only [l, a', simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply] using eqn
  · have eqn := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (k ≫ c) B z).val) hfst
    simpa only [l, b', coneRestriction, simplicialUndercategoryHomEquiv_change,
      Category.comp_id, Equiv.apply_symm_apply] using eqn
  · have eqn := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (c ≫ f) B z).val) hsnd
    simpa only [l, d', simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Equiv.apply_symm_apply] using eqn

/-- A cocone in the strict inverse limit is colimiting if each of its literal
projections is colimiting. For this implication inner-fibration transitions suffice. -/
theorem isColimitDiagram_limit_tower_of_projections {K : SSet.{u}}
    (F : ℕᵒᵖ ⥤ SSet.{u})
    (hs : ∀ n : ℕ, InnerFibration (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ limit F)
    (hc : ∀ n : ℕ, IsColimitDiagram (c ≫ limit.π F (op n))) : IsColimitDiagram c := by
  apply (isColimitDiagram_iff_joinLift c).2
  intro A B j hj a b ha hb hab
  let U := simplicialJoin K (Δ[0] : SSet.{u})
  let aₙ (n : ℕ) := a ≫ limit.π F (op n)
  let bₙ (n : ℕ) := b ≫ limit.π F (op n)
  let cₙ (n : ℕ) := c ≫ limit.π F (op n)
  have haₙ (n : ℕ) : simplicialJoinInl U A ≫ aₙ n = cₙ n := by
    simpa only [aₙ, cₙ, Category.assoc] using congrArg (· ≫ limit.π F (op n)) ha
  have hbₙ (n : ℕ) : simplicialJoinInl K B ≫ bₙ n = coneInclusion K ≫ cₙ n := by
    simpa only [bₙ, cₙ, Category.assoc] using congrArg (· ≫ limit.π F (op n)) hb
  have habₙ (n : ℕ) : simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 A) ≫ aₙ n =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ bₙ n := by
    simpa only [aₙ, bₙ, Category.assoc] using congrArg (· ≫ limit.π F (op n)) hab
  let stage (n : ℕ) := {d : simplicialJoin U B ⟶ F.obj (op n) //
    simplicialJoinBifunctor.map (𝟙 U ×ₘ j) ≫ d = aₙ n ∧
    simplicialJoinBifunctor.map (coneInclusion K ×ₘ 𝟙 B) ≫ d = bₙ n}
  obtain ⟨d, hd₁, hd₂⟩ := (isColimitDiagram_iff_joinLift (cₙ 0)).1 (hc 0)
    j hj (aₙ 0) (bₙ 0) (haₙ 0) (hbₙ 0) (habₙ 0)
  let base : stage 0 := ⟨d, hd₁, hd₂⟩
  have advance (n : ℕ) (d : stage n) : ∃ e : stage (n + 1),
      e.val ≫ F.map (towerStep n) = d.val := by
    let f := F.map (towerStep n)
    let : InnerFibration f := hs n
    have c_f : cₙ (n + 1) ≫ f = cₙ n := by simp only [cₙ, f, Category.assoc, limit.w]
    have a_f : aₙ (n + 1) ≫ f = aₙ n := by simp only [aₙ, f, Category.assoc, limit.w]
    have b_f : bₙ (n + 1) ≫ f = bₙ n := by simp only [bₙ, f, Category.assoc, limit.w]
    have hstart : simplicialJoinInl U B ≫ d.val = cₙ (n + 1) ≫ f := by
      have w := simplicialJoinInl_naturality (𝟙 U) j
      rw [Category.id_comp] at w
      rw [c_f, ← w, Category.assoc, d.property.1, haₙ]
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_compatible_joinLift f (cₙ (n + 1))
      (hc (n + 1)) (c_f ▸ (hc n)) j hj (aₙ (n + 1)) (bₙ (n + 1)) d.val
      (haₙ (n + 1)) (hbₙ (n + 1)) hstart (habₙ (n + 1))
      (a_f.symm ▸ d.property.1) (b_f.symm ▸ d.property.2)
    exact ⟨⟨e, he₁, he₂⟩, he₃⟩
  let chosen : ∀ n, stage n := Nat.rec base (fun n d ↦ (advance n d).choose)
  let legs : (Functor.const ℕᵒᵖ).obj (simplicialJoin U B) ⟶ F :=
    NatTrans.ofOpSequence (fun n ↦ (chosen n).val) (fun n ↦ by
      change 𝟙 _ ≫ _ = _
      rw [Category.id_comp]
      exact (advance n (chosen n)).choose_spec.symm)
  let l := limit.lift F ⟨simplicialJoin U B, legs⟩
  refine ⟨l, limit.hom_ext fun n ↦ ?_, limit.hom_ext fun n ↦ ?_⟩
  · rw [Category.assoc, limit.lift_π]
    exact (chosen n.unop).property.1
  · rw [Category.assoc, limit.lift_π]
    exact (chosen n.unop).property.2

private theorem hasLiftingProperty_coherentSource_undercategoryPostcomp {K C D : SSet.{u}}
    (p : K ⟶ C) (f : C ⟶ D) (hf : categoricalFibrations f) :
    HasLiftingProperty coherentIso.sourceInclusion (simplicialUndercategoryPostcomp p f) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let i := coherentIso.sourceInclusion.{u}
  let j := simplicialJoinBifunctor.map (𝟙 K ×ₘ i)
  let a' := simplicialUndercategoryHomEquiv p Δ[0] a
  let b' := simplicialUndercategoryHomEquiv (p ≫ f) coherentIso b
  have h := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (p ≫ f) Δ[0] z).val) sq.w
  rw [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_naturality] at h
  let joined : CommSq a'.val j f b'.val := ⟨h⟩
  let : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  let : HasLiftingProperty j f := hf j ⟨simplicialJoin_map_mono _ _,
    categoricalEquivalences_simplicialJoin_map (categoricalEquivalences.id_mem K)
      coherentIso.categoricalEquivalence_sourceInclusion⟩
  have hl : simplicialJoinInl K coherentIso ≫ joined.lift = p := by
    have eqn := simplicialJoinInl_naturality (𝟙 K) i
    rw [Category.id_comp] at eqn
    calc
      _ = (simplicialJoinInl K Δ[0] ≫ j) ≫ joined.lift := congrArg (· ≫ joined.lift) eqn.symm
      _ = p := by rw [Category.assoc, joined.fac_left, a'.property]
  let l := (simplicialUndercategoryHomEquiv p coherentIso).symm ⟨joined.lift, hl⟩
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    simpa only [l, Equiv.apply_symm_apply] using joined.fac_left
  · apply (simplicialUndercategoryHomEquiv (p ≫ f) coherentIso).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp]
    simpa only [l, Equiv.apply_symm_apply] using joined.fac_right

private theorem initialVertex_iff_of_coherentIso {C : SSet.{u}} [C.Quasicategory]
    (e : coherentIso.{u} ⟶ C) :
    IsInitial C (e.app (op ⦋0⦌) coherentIso.x₀) ↔ IsInitial C (e.app (op ⦋0⦌) coherentIso.x₁) := by
  let edge := coherentIso.hom.map e
  let : IsIso (HomotopyCategory.homMk edge) :=
    (isIso_homMk_iff_nonempty_invStruct edge).2 ⟨coherentIso.invStructHom.map e⟩
  rw [← SimplicialMap.isHInitial_iff_isInitial, ← SimplicialMap.isHInitial_iff_isInitial]
  exact SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (HomotopyCategory.homMk edge))

private theorem lift_initialUndercategoryVertex {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : K ⟶ C) (f : C ⟶ D) (hf : categoricalFibrations f)
    (x : (simplicialUndercategory p) _⦋0⦌) (y : (simplicialUndercategory (p ≫ f)) _⦋0⦌)
    (hx : IsInitial (simplicialUndercategory p) x)
    (hfx : IsInitial (simplicialUndercategory (p ≫ f))
      ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) x))
    (hy : IsInitial (simplicialUndercategory (p ≫ f)) y) :
    ∃ z : (simplicialUndercategory p) _⦋0⦌, IsInitial (simplicialUndercategory p) z ∧
      (simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) z = y := by
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let : (simplicialUndercategory (p ≫ f)).Quasicategory := quasicategory_simplicialUndercategory (p ≫ f)
  let iso := (SimplicialMap.IsHInitial.of_isInitial hfx).isInitial_homotopyCategory.some.uniqueUpToIso
    (SimplicialMap.IsHInitial.of_isInitial hy).isInitial_homotopyCategory.some
  obtain ⟨e, he₀, he₁⟩ := exists_coherentIso_of_isomorphic_vertices iso
  let sq : CommSq (SSet.const x) coherentIso.sourceInclusion (simplicialUndercategoryPostcomp p f) e :=
    ⟨by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
        coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const, he₀]⟩
  let := hasLiftingProperty_coherentSource_undercategoryPostcomp p f hf
  have hl₀ : sq.lift.app (op ⦋0⦌) coherentIso.x₀ = x := by
    have hv : SSet.yonedaEquiv coherentIso.sourceInclusion.{u} = coherentIso.x₀ := by
      rw [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const]
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rwa [SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_const] at h
  refine ⟨sq.lift.app (op ⦋0⦌) coherentIso.x₁,
    (initialVertex_iff_of_coherentIso sq.lift).1 (hl₀.symm ▸ hx), ?_⟩
  exact (ConcreteCategory.congr_hom (congr_app sq.fac_right (op ⦋0⦌)) coherentIso.x₁).trans he₁

private theorem isInitial_iff_isColimitDiagram_of_vertex {K C : SSet.{u}} (p : K ⟶ C)
    (x : (simplicialUndercategory p) _⦋0⦌) : IsInitial (simplicialUndercategory p) x ↔
      IsColimitDiagram (simplicialUndercategoryVertexEquiv p x).val :=
  isInfinityColimit_iff_isColimitDiagram p x

private theorem exists_colimitDiagram_over_colimitDiagram {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (p : K ⟶ C) (f : C ⟶ D) (hf : categoricalFibrations f)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hpc : coneInclusion K ≫ c = p)
    (hc : IsColimitDiagram c) (hfc : IsColimitDiagram (c ≫ f))
    (d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) (hpd : coneInclusion K ≫ d = p ≫ f)
    (hd : IsColimitDiagram d) :
    ∃ e : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      coneInclusion K ≫ e = p ∧ IsColimitDiagram e ∧ e ≫ f = d := by
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hpc⟩
  let y := (simplicialUndercategoryVertexEquiv (p ≫ f)).symm ⟨d, hpd⟩
  have hc' := (isInitial_iff_isColimitDiagram_of_vertex p x).2
    (by simpa only [x, Equiv.apply_symm_apply] using hc)
  have hd' := (isInitial_iff_isColimitDiagram_of_vertex (p ≫ f) y).2
    (by simpa only [y, Equiv.apply_symm_apply] using hd)
  have hfc' := (isInitial_iff_isColimitDiagram_of_vertex (p ≫ f)
    ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) x)).2
    (by simpa only [simplicialUndercategoryVertexEquiv_postcomp, x, Equiv.apply_symm_apply] using hfc)
  obtain ⟨z, hz, he⟩ := lift_initialUndercategoryVertex p f hf x y hc' hfc' hd'
  let e := simplicialUndercategoryVertexEquiv p z
  refine ⟨e.val, e.property, (isInitial_iff_isColimitDiagram_of_vertex p z).1 hz, ?_⟩
  have h := congrArg (fun z ↦ (simplicialUndercategoryVertexEquiv (p ≫ f) z).val) he
  simpa only [simplicialUndercategoryVertexEquiv_postcomp, y, Equiv.apply_symm_apply] using h

private theorem isColimitDiagram_map_of_shared_colimit {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (p : K ⟶ C) (f : C ⟶ D)
    (c d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hpc : coneInclusion K ≫ c = p) (hpd : coneInclusion K ≫ d = p)
    (hc : IsColimitDiagram c) (hd : IsColimitDiagram d) (hfc : IsColimitDiagram (c ≫ f)) :
    IsColimitDiagram (d ≫ f) := by
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hpc⟩
  let y := (simplicialUndercategoryVertexEquiv p).symm ⟨d, hpd⟩
  have hc' := (isInitial_iff_isColimitDiagram_of_vertex p x).2
    (by simpa only [x, Equiv.apply_symm_apply] using hc)
  have hd' := (isInitial_iff_isColimitDiagram_of_vertex p y).2
    (by simpa only [y, Equiv.apply_symm_apply] using hd)
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let : (simplicialUndercategory (p ≫ f)).Quasicategory := quasicategory_simplicialUndercategory (p ≫ f)
  let iso := (SimplicialMap.IsHInitial.of_isInitial hc').isInitial_homotopyCategory.some.uniqueUpToIso
    (SimplicialMap.IsHInitial.of_isInitial hd').isInitial_homotopyCategory.some
  let g := simplicialUndercategoryPostcomp p f
  let imageIso : HomotopyCategory.mk (g.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) y) := (SSet.mapHomotopyCategory g).mapIso iso
  have hg := SimplicialMap.isHInitial_iff_of_homotopyCategoryIso imageIso
  simp only [SimplicialMap.isHInitial_iff_isInitial, isInitial_iff_isColimitDiagram_of_vertex,
    simplicialUndercategoryVertexEquiv_postcomp, g, x, y, Equiv.apply_symm_apply] at hg
  exact hg.1 hfc

private theorem exists_pointwise_colimitDiagram_limit_tower {K : SSet.{u}}
    (F : ℕᵒᵖ ⥤ SSet.{u}) (hF : ∀ n : ℕ, Quasicategory (F.obj (op n)))
    (hfib : ∀ n : ℕ, categoricalFibrations (F.map (towerStep n)))
    (hcolim : ∀ (n : ℕ) (p : K ⟶ F.obj (op n)),
      ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ F.obj (op n),
        coneInclusion K ≫ c = p ∧ IsColimitDiagram c)
    (hpres : ∀ (n : ℕ) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ F.obj (op (n + 1))),
      IsColimitDiagram c → IsColimitDiagram (c ≫ F.map (towerStep n)))
    (p : K ⟶ limit F) :
    ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ limit F,
      coneInclusion K ≫ c = p ∧ ∀ n : ℕ, IsColimitDiagram (c ≫ limit.π F (op n)) := by
  let pₙ (n : ℕ) := p ≫ limit.π F (op n)
  let stage (n : ℕ) := {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ F.obj (op n) //
    coneInclusion K ≫ c = pₙ n ∧ IsColimitDiagram c}
  obtain ⟨c₀, hc₀, h₀⟩ := hcolim 0 (pₙ 0)
  let base : stage 0 := ⟨c₀, hc₀, h₀⟩
  have advance (n : ℕ) (d : stage n) : ∃ e : stage (n + 1),
      e.val ≫ F.map (towerStep n) = d.val := by
    let : (F.obj (op n)).Quasicategory := hF n
    let : (F.obj (op (n + 1))).Quasicategory := hF (n + 1)
    let f := F.map (towerStep n)
    have hp : pₙ (n + 1) ≫ f = pₙ n := by simp only [pₙ, f, Category.assoc, limit.w]
    obtain ⟨c, hpc, hc⟩ := hcolim (n + 1) (pₙ (n + 1))
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_colimitDiagram_over_colimitDiagram (pₙ (n + 1)) f (hfib n)
      c hpc hc (hpres n c hc) d.val (d.property.1.trans hp.symm) d.property.2
    exact ⟨⟨e, he₁, he₂⟩, he₃⟩
  let chosen : ∀ n, stage n := Nat.rec base (fun n d ↦ (advance n d).choose)
  let legs : (Functor.const ℕᵒᵖ).obj (simplicialJoin K Δ[0]) ⟶ F :=
    NatTrans.ofOpSequence (fun n ↦ (chosen n).val) (fun n ↦ by
      change 𝟙 _ ≫ _ = _
      rw [Category.id_comp]
      exact (advance n (chosen n)).choose_spec.symm)
  let C : Cone F := ⟨simplicialJoin K Δ[0], legs⟩
  refine ⟨limit.lift F C, limit.hom_ext fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [Category.assoc, limit.lift_π]
    exact (chosen n.unop).property.1
  · rw [limit.lift_π]
    exact (chosen n).property.2

/-- Fixed-shape form of HTT 5.3.4.12(1). In the actual inverse limit of a tower
of quasicategories with categorical-fibration transitions, any shape of
colimits available at every stage and preserved by every transition exists
in the limit. Each literal limit projection preserves these colimits, and
all projections together detect them. -/
theorem colimitDiagrams_limit_categoricalFibrationTower {K : SSet.{u}}
    (F : ℕᵒᵖ ⥤ SSet.{u}) (hF : ∀ n : ℕ, Quasicategory (F.obj (op n)))
    (hfib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (hcolim : ∀ (n : ℕ) (p : K ⟶ F.obj (op n)),
      ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ F.obj (op n),
        simplicialJoinInl K Δ[0] ≫ c = p ∧ IsColimitDiagram c)
    (hpres : ∀ (n : ℕ) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ F.obj (op (n + 1))),
      IsColimitDiagram c → IsColimitDiagram (c ≫ F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    Quasicategory (limit F) ∧
      (∀ p : K ⟶ limit F, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ limit F,
        simplicialJoinInl K Δ[0] ≫ c = p ∧ IsColimitDiagram c) ∧
      (∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ limit F,
        IsColimitDiagram c ↔ ∀ n : ℕ, IsColimitDiagram (c ≫ limit.π F (op n))) := by
  let : (F.obj (op 0)).Quasicategory := hF 0
  let hQ : (limit F).Quasicategory := quasicategory_limit_tower F hfib
  have hs (n : ℕ) : InnerFibration (F.map (towerStep n)) :=
    ((quasicategoryIsofibrations_iff _).1 (categoricalFibrations_le_quasicategoryIsofibrations _ (hfib n))).1
  have hpoint := exists_pointwise_colimitDiagram_limit_tower F hF hfib hcolim hpres
  refine ⟨hQ, ?_, fun c ↦ ⟨?_, isColimitDiagram_limit_tower_of_projections F hs c⟩⟩
  · intro p
    obtain ⟨c, hpc, hc⟩ := hpoint p
    exact ⟨c, hpc, isColimitDiagram_limit_tower_of_projections F hs c hc⟩
  · intro hc n
    let : (F.obj (op n)).Quasicategory := hF n
    obtain ⟨d, hd, hdₙ⟩ := hpoint (coneInclusion K ≫ c)
    exact isColimitDiagram_map_of_shared_colimit (coneInclusion K ≫ c) (limit.π F (op n))
      d c hd rfl (isColimitDiagram_limit_tower_of_projections F hs d hdₙ) hc (hdₙ n)

/-- HTT 5.3.4.12(1) for the original small κ-filtered diagrams and the actual
projections. The countable tower size imposes no additional bound on κ in
this colimit assertion. -/
theorem smallKappaFilteredColimits_limit_categoricalFibrationTower
    (F : ℕᵒᵖ ⥤ SSet.{u}) (κ : Cardinal.{v})
    (hF : ∀ n : ℕ, HasSmallKappaFilteredColimits.{u, v, w} (F.obj (op n)) κ)
    (hfib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (hpres : ∀ n : ℕ, IsSmallKappaContinuous.{u, v, w} (F.map (homOfLE (Nat.le_add_right n 1)).op) κ) :
    HasSmallKappaFilteredColimits.{u, v, w} (limit F) κ ∧
      ∀ n : ℕ, IsSmallKappaContinuous.{u, v, w} (limit.π F (op n)) κ := by
  have hQ₀ := (hF 0).quasicategory
  let : (limit F).Quasicategory := quasicategory_limit_tower F hfib
  have result {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (hK : IsKappaFiltered K κ) :=
    colimitDiagrams_limit_categoricalFibrationTower F (fun n ↦ (hF n).quasicategory) hfib
      (fun n p ↦ (hF n).exists_colimit hK p) (fun n c hc ↦ (hpres n).preserves_colimit hK c hc)
  let hlimit : HasSmallKappaFilteredColimits.{u, v, w} (limit F) κ :=
    ⟨inferInstance, (hF 0).isRegular, fun hK ↦ (result hK).2.1⟩
  exact ⟨hlimit, fun n ↦ ⟨hlimit, (hF n).quasicategory,
    fun hK c hc ↦ ((result hK).2.2 c).1 hc n⟩⟩

end

end HigherToposTheory
