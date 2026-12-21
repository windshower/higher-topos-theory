module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.JoinRangeCells
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinFiltration

open CategoryTheory Limits Opposite SSet
open HigherToposTheory hiding simplicialJoin terminalAugmentation
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace BoundedJoinLayout

universe u

noncomputable section

private abbrev cube (m : ℕ) := simplicialCube.{u} m
private abbrev right (m : ℕ) := (Δ[m] : SSet.{u})
private abbrev ambient (m : ℕ) := simplicialJoin (cube.{u} m) (right.{u} m)

/-- The physical color of a right-hand vertex is its index plus one. -/
private def color {m : ℕ} (k : Fin (m+1)) := k.val + 1

private def coordinates (m j : ℕ) : (cube.{u} m).Subcomplex where
  obj _ := {s | ∀ k ∈ s.obj (Fin.last _), k.down.val + 1 ≤ j}
  map f s h := by
    intro k hk
    exact h k (leOfHom (s.map (homOfLE (Fin.le_last (f.unop.toOrderHom (Fin.last _))))) hk)

private def tail (m j : ℕ) : (right.{u} m).Subcomplex :=
  stdSimplex.face (Finset.univ.filter (fun k ↦ j ≤ color k))

private def oppositeFace {m : ℕ} (k : Fin (m+1)) : (right.{u} m).Subcomplex :=
  stdSimplex.face {k}ᶜ

private def tailBoundary (m j : ℕ) : (right.{u} m).Subcomplex :=
  ⨆ k : {k : Fin (m+1) // j ≤ color k}, tail m j ⊓ oppositeFace k.val

private def upper (m j : ℕ) : (cube.{u} m).Subcomplex :=
  ⨆ k : {k : Fin m // k.val + 1 ≤ j}, simplicialCubeUpperFace k.val

private def lower (m j : ℕ) : (cube.{u} m).Subcomplex :=
  ⨆ k : {k : Fin m // k.val + 1 < j}, simplicialCubeLowerFace k.val

private def facets (m j : ℕ) : (cube.{u} m).Subcomplex :=
  coordinates m j ⊓ (upper m j ⊔ lower m j)

private def piece (m j : ℕ) : (ambient.{u} m).Subcomplex :=
  JoinRangeCells.range (coordinates m j) (tail m j)

private def stage (m j : ℕ) : (ambient.{u} m).Subcomplex :=
  ⨆ k : { k : ℕ // j ≤ k ∧ k ≤ m+1 }, piece m k.val

/-- The uncollapsed bounded join, filtered by descending physical tails. -/
abbrev layout (m : ℕ) := stage.{u} m 1

private def boundaryPart (m : ℕ) : (ambient.{u} m).Subcomplex :=
  JoinRangeCells.range ⊤ (oppositeFace (Fin.last m)) ⊔
    JoinRangeCells.range ⊥ ⊤ ⊔ JoinRangeCells.range (⨆ k : Fin m, simplicialCubeUpperFace k) ⊤ ⊔
      (⨆ k : Fin m, JoinRangeCells.range (simplicialCubeLowerFace k) (oppositeFace k.castSucc))

private def common (m : ℕ) : (ambient.{u} m).Subcomplex :=
  layout m ⊓ boundaryPart m

private def commonStage (m j : ℕ) : (ambient.{u} m).Subcomplex := common m ⊔ stage m j

private theorem stage_succ (m j : ℕ) (hj : j ≤ m+1) :
    stage.{u} m j = stage m (j+1) ⊔ piece m j := by
  apply le_antisymm
  · refine iSup_le ?_
    intro k
    by_cases h : j = k.val
    · rw [← h]
      exact le_sup_right
    · have hk : piece m k.val ≤ stage m (j+1) :=
        le_iSup_of_le (f := fun i : {i : ℕ // j+1 ≤ i ∧ i ≤ m+1} ↦ piece m i.val)
          ⟨k.val, Nat.lt_of_le_of_ne k.prop.1 h, k.prop.2⟩ le_rfl
      exact hk.trans le_sup_left
  · apply sup_le
    · refine iSup_le ?_
      intro k
      exact le_iSup_of_le ⟨k.val, (Nat.le_succ j).trans k.prop.1, k.prop.2⟩ le_rfl
    · exact le_iSup_of_le ⟨j, le_rfl, hj⟩ le_rfl

private theorem stage_terminal (m : ℕ) : stage.{u} m (m+1) = piece m (m+1) := by
  apply le_antisymm
  · refine iSup_le ?_
    intro k
    rw [le_antisymm k.prop.2 k.prop.1]
  · exact le_iSup_of_le ⟨m+1, le_rfl, le_rfl⟩ le_rfl

private theorem mem_tail {m j d : ℕ} (s : (right.{u} m) _⦋d⦌) :
    s ∈ (tail m j).obj (op ⦋d⦌) ↔ ∀ l, j ≤ color (s l) := by
  simp only [tail, stdSimplex.mem_face_iff, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_omit {m d : ℕ} (k : Fin (m+1)) (s : (right.{u} m) _⦋d⦌) :
    s ∈ (oppositeFace k).obj (op ⦋d⦌) ↔ ∀ l, s l ≠ k := by
  simp only [oppositeFace, stdSimplex.mem_face_iff, Finset.mem_compl, Finset.mem_singleton]

private def shape {m a b : ℕ} (s : (cube.{u} m) _⦋a⦌) (t : (right.{u} m) _⦋b⦌) :
    BoundedJoinFiltration.Shape (m+1) where
  first := (fun k : ULift.{u} (Fin m) ↦ k.down.val+1) '' s.obj 0
  last := (fun k : ULift.{u} (Fin m) ↦ k.down.val+1) '' s.obj (Fin.last _)
  physical := Set.range (fun l ↦ color (t l))
private theorem color_injective {m : ℕ} : Function.Injective (color (m := m)) :=
  fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)

private theorem shape_phys_mem {m a b : ℕ} (s : (cube.{u} m) _⦋a⦌) (t : (right.{u} m) _⦋b⦌)
    (k : Fin (m+1)) : color k ∈ (shape s t).physical ↔ ∃ l, t l = k := by
  constructor
  · rintro ⟨l, h⟩
    exact ⟨l, color_injective h⟩
  · rintro ⟨l, h⟩
    exact ⟨l, congrArg color h⟩

private theorem shape_last_mem {m a b : ℕ} (s : (cube.{u} m) _⦋a⦌) (t : (right.{u} m) _⦋b⦌)
    (k : Fin m) : k.val+1 ∈ (shape s t).last ↔ ULift.up k ∈ s.obj (Fin.last _) := by
  constructor
  · rintro ⟨l, hl, h⟩
    have he : l = ULift.up k := ULift.ext (Fin.ext (Nat.add_right_cancel h))
    exact he ▸ hl
  · exact fun h ↦ ⟨⟨k⟩, h, rfl⟩

private theorem shape_piece {m j a b : ℕ} (s : (cube.{u} m) _⦋a⦌) (t : (right.{u} m) _⦋b⦌) :
    (shape s t).Piece j ↔ s ∈ (coordinates m j).obj _ ∧ t ∈ (tail m j).obj _ := by
  rw [mem_tail]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨fun k hk ↦ hs _ ⟨k, hk, rfl⟩, fun l ↦ ht _ ⟨l, rfl⟩⟩
  · rintro ⟨hs, ht⟩
    exact ⟨by rintro _ ⟨k, hk, rfl⟩; exact hs k hk, by rintro _ ⟨l, rfl⟩; exact ht l⟩

private theorem shape_boundary {m a b : ℕ} (s : (cube.{u} m) _⦋a⦌) (t : (right.{u} m) _⦋b⦌) :
    (shape s t).Boundary ↔
      t ∈ (oppositeFace (Fin.last m)).obj _ ∨
      (∃ k : Fin m, s ∈ (simplicialCubeUpperFace k).obj _) ∨
      (∃ k : Fin m, s ∈ (simplicialCubeLowerFace k).obj _ ∧ t ∈ (oppositeFace k.castSucc).obj _) := by
  unfold BoundedJoinFiltration.Shape.Boundary
  have htop : color (Fin.last m) = m + 1 := rfl
  have hFirst : m+1 ∉ (shape s t).physical ↔ t ∈ (oppositeFace (Fin.last m)).obj _ := by
    rw [mem_omit]
    exact (not_congr ((Iff.of_eq (congrArg (· ∈ (shape s t).physical) htop.symm)).trans
      (shape_phys_mem s t (Fin.last m)))).trans not_exists
  apply or_congr hFirst
  constructor
  · rintro (⟨_, k, hk, rfl⟩ | ⟨k, hk₀, hk₁, hv, hp⟩)
    · exact Or.inl ⟨k.down, hk⟩
    · let i : Fin m := ⟨k-1, by omega⟩
      have hi : color i.castSucc = k := by dsimp [color, i]; omega
      have hi' : i.val+1 = k := hi
      exact Or.inr ⟨i, fun hh ↦ hv (hi' ▸ (shape_last_mem s t i).2 hh),
        (mem_omit _ _).2 (fun l h ↦ hp (hi ▸ (shape_phys_mem s t i.castSucc).2 ⟨l, h⟩))⟩
  · rintro (⟨k, hk⟩ | ⟨k, hv, hp⟩)
    · exact Or.inl ⟨k.val+1, ⟨⟨k⟩, hk, rfl⟩⟩
    · exact Or.inr ⟨k.val+1, by omega, by have := k.isLt; omega,
        fun h ↦ hv ((shape_last_mem s t k).1 h),
        fun h ↦ let ⟨l, hl⟩ := (shape_phys_mem s t k.castSucc).1 h; (mem_omit _ _).1 hp l hl⟩

private theorem shape_facets {m j a b : ℕ} (s : (cube.{u} m) _⦋a⦌) (t : (right.{u} m) _⦋b⦌)
    (hs : s ∈ (coordinates m j).obj _) (hj : j < m+1) :
    (shape s t).Facets j ↔ s ∈ (facets m j).obj _ := by
  simp only [facets, Subfunctor.min_obj, Subfunctor.max_obj, upper, lower, Subfunctor.iSup_obj,
    Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
  constructor
  · intro h
    refine ⟨hs, ?_⟩
    rcases h with ⟨_, k, hk, rfl⟩ | ⟨k, hk₀, hk₁, hv⟩
    · exact Or.inl ⟨⟨k.down, hs k (leOfHom (s.map (homOfLE (Fin.zero_le (Fin.last a)))) hk)⟩, hk⟩
    · let i : Fin m := ⟨k-1, by omega⟩
      have hi : i.val+1 = k := by dsimp [i]; omega
      exact Or.inr ⟨⟨i, hi.symm ▸ hk₁⟩, fun hh ↦ hv (hi ▸ (shape_last_mem s t i).2 hh)⟩
  · rintro ⟨_, ⟨⟨k, _⟩, hk⟩ | ⟨⟨k, hjk⟩, hk⟩⟩
    · exact Or.inl ⟨k.val+1, ⟨⟨k⟩, hk, rfl⟩⟩
    · exact Or.inr ⟨k.val+1, by omega, hjk, fun h ↦ hk ((shape_last_mem s t k).1 h)⟩

private theorem shape_tailBoundary {m j a b : ℕ} (s : (cube.{u} m) _⦋a⦌) (t : (right.{u} m) _⦋b⦌)
    (hj : 0 < j) (ht : t ∈ (tail m j).obj _) :
    (shape s t).PhysicalBoundary j ↔ t ∈ (tailBoundary m j).obj _ := by
  simp only [tailBoundary, Subfunctor.iSup_obj, Subfunctor.min_obj, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨k, hk₀, hk₁, hk₂⟩
    let i : Fin (m+1) := ⟨k-1, by omega⟩
    have hi : color i = k := by dsimp [color, i]; omega
    exact ⟨⟨i, hi.symm ▸ hk₀⟩, ht, (mem_omit _ _).2
      (fun l h ↦ hk₂ (hi ▸ (shape_phys_mem s t i).2 ⟨l,h⟩))⟩
  · rintro ⟨⟨k, hk⟩, _, ht'⟩
    exact ⟨color k, hk, by have := k.isLt; simp [color]; omega, fun he ↦
      let ⟨l, hl⟩ := (shape_phys_mem s t k).1 he; (mem_omit _ _).1 ht' l hl⟩

private theorem augMem_join_boundary {m j : ℕ} (hj : 0 < j) (hj' : j < m+1)
    {a b : AugmentedSimplexCategoryᵒᵖ}
    (s : (terminalAugmentation.obj (cube.{u} m)).obj a)
    (t : (terminalAugmentation.obj (right.{u} m)).obj b)
    (hs : JoinRangeCells.augMem (coordinates m j) s) (ht : JoinRangeCells.augMem (tail m j) t) :
    (JoinRangeCells.augMem (oppositeFace (Fin.last m)) t ∨ JoinRangeCells.augMem ⊥ s ∨
      (∃ k : Fin m, JoinRangeCells.augMem (simplicialCubeUpperFace k) s) ∨
      (∃ k : Fin m, JoinRangeCells.augMem (simplicialCubeLowerFace k) s ∧
        JoinRangeCells.augMem (oppositeFace k.castSucc) t) ∨
      (∃ k : ℕ, j < k ∧ k ≤ m+1 ∧
        JoinRangeCells.augMem (coordinates m k) s ∧ JoinRangeCells.augMem (tail m k) t)) ↔
    JoinRangeCells.augMem (facets m j) s ∨ JoinRangeCells.augMem (tailBoundary m j) t := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases a with
  | star =>
    exact iff_of_true (Or.inr (Or.inl (JoinRangeCells.augMem_empty _ _)))
      (Or.inl (JoinRangeCells.augMem_empty _ _))
  | of a =>
    cases b with
    | star =>
      exact iff_of_true (Or.inl (JoinRangeCells.augMem_empty _ _))
        (Or.inr (JoinRangeCells.augMem_empty _ _))
    | of b =>
      obtain ⟨a⟩ := a
      obtain ⟨b⟩ := b
      let v : (cube.{u} m) _⦋a⦌ := s
      let p : (right.{u} m) _⦋b⦌ := t
      have hs' : v ∈ (coordinates m j).obj (op ⦋a⦌) :=
        (JoinRangeCells.augMem_of (coordinates m j) ⦋a⦌ v).1 hs
      have ht' : p ∈ (tail m j).obj (op ⦋b⦌) :=
        (JoinRangeCells.augMem_of (tail m j) ⦋b⦌ p).1 ht
      have hS (A : (cube.{u} m).Subcomplex) := JoinRangeCells.augMem_of A ⦋a⦌ v
      have hT (A : (right.{u} m).Subcomplex) := JoinRangeCells.augMem_of A ⦋b⦌ p
      have hbottom : ¬ JoinRangeCells.augMem (⊥ : (cube.{u} m).Subcomplex) s :=
        fun h ↦ (hS _).1 h
      have h := (shape v p).intersection hj hj' ((shape_piece v p).2 ⟨hs', ht'⟩)
      let L : Prop := p ∈ (oppositeFace (Fin.last m)).obj (op ⦋b⦌) ∨ False ∨
        (∃ k : Fin m, v ∈ (simplicialCubeUpperFace k).obj (op ⦋a⦌)) ∨
        (∃ k : Fin m, v ∈ (simplicialCubeLowerFace k).obj (op ⦋a⦌) ∧
          p ∈ (oppositeFace k.castSucc).obj (op ⦋b⦌)) ∨
        (∃ k : ℕ, j < k ∧ k ≤ m+1 ∧ v ∈ (coordinates m k).obj (op ⦋a⦌) ∧
          p ∈ (tail m k).obj (op ⦋b⦌))
      have hE (k : ℕ) :
          (j < k ∧ k ≤ m+1 ∧ JoinRangeCells.augMem (coordinates m k) s ∧
            JoinRangeCells.augMem (tail m k) t) ↔
          (j < k ∧ k ≤ m+1 ∧ v ∈ (coordinates m k).obj (op ⦋a⦌) ∧
            p ∈ (tail m k).obj (op ⦋b⦌)) :=
        Iff.rfl.and (Iff.rfl.and ((hS (coordinates m k)).and (hT (tail m k))))
      refine Iff.trans (b := L) ?_ ?_
      · exact or_congr (hT _) (or_congr (iff_of_false hbottom not_false) (or_congr
          (exists_congr fun k ↦ hS (simplicialCubeUpperFace k)) (or_congr
          (exists_congr fun k ↦ (hS (simplicialCubeLowerFace k)).and (hT (oppositeFace k.castSucc)))
          (exists_congr hE))))
      have hTwo := (hS (facets m j)).or (hT (tailBoundary m j))
      apply Iff.trans _ hTwo.symm
      dsimp only [L]
      simpa only [false_or, shape_facets v p hs' hj', shape_tailBoundary v p hj ht',
        shape_boundary v p, BoundedJoinFiltration.Shape.Earlier, shape_piece, or_assoc] using h



private theorem augMem_iSup {X : SSet.{u}} {I : Type*} [Nonempty I] (F : I → X.Subcomplex)
    {d : AugmentedSimplexCategoryᵒᵖ} (s : (terminalAugmentation.obj X).obj d) :
    JoinRangeCells.augMem (⨆ i, F i) s ↔ ∃ i, JoinRangeCells.augMem (F i) s := by
  obtain ⟨d⟩ := d
  cases d with
  | star =>
    exact iff_of_true (JoinRangeCells.augMem_empty _ _)
      (⟨Classical.choice inferInstance, JoinRangeCells.augMem_empty _ _⟩)
  | of d =>
    refine (JoinRangeCells.augMem_of _ d s).trans ?_
    rw [Subfunctor.iSup_obj]
    exact Set.mem_iUnion.trans (exists_congr (fun i ↦ (JoinRangeCells.augMem_of (F i) d s).symm))

private theorem bound_by (m j : ℕ) (hj : 0 < j) (hj' : j ≤ m+1) :
    piece.{u} m j ≤ layout m :=
  le_iSup_of_le (f := fun k : {k : ℕ // 1 ≤ k ∧ k ≤ m+1} ↦ piece m k.val)
    ⟨j, hj, hj'⟩ le_rfl

/-- The common boundary with the previously attached tails meets the
next cell in the join of its two actual facial subcomplexes. -/
theorem commonStage_inf_piece (m j : ℕ) (hj : 0 < j) (hj' : j < m+1) :
    commonStage.{u} m (j+1) ⊓ piece m j =
      JoinRangeCells.range (facets m j) (tail m j) ⊔
        JoinRangeCells.range (coordinates m j) (tailBoundary m j) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  ext d y
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv (cube m) (right m) d).surjective y
  have hL : ∀ {x}, x ∈ (piece m j).obj d → x ∈ (layout m).obj d := fun h ↦ bound_by m j hj hj'.le d h
  simp only [commonStage, common, boundaryPart, stage, piece, Subfunctor.max_obj, Subfunctor.min_obj,
    Subfunctor.iSup_obj, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, JoinRangeCells.mem_range_iff,
    JoinRangeCells.augMem_top, augMem_iSup, true_and, and_true]
  have h := augMem_join_boundary (m := m) hj hj' p.1 p.2
  constructor
  · rintro ⟨hpre, hs, ht⟩
    have hh :
        JoinRangeCells.augMem (facets m j) p.1 ∨
          JoinRangeCells.augMem (tailBoundary m j) p.2 := by
      apply (h hs ht).1
      rcases hpre with ⟨_, (((h₀ | h₁) | h₂) | h₃)⟩ | ⟨k, h₄⟩
      · exact Or.inl h₀
      · exact Or.inr (Or.inl h₁)
      · exact Or.inr (Or.inr (Or.inl h₂))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h₃)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k.val, k.prop.1, k.prop.2, h₄⟩)))
    exact hh.elim (fun hf ↦ Or.inl ⟨hf, ht⟩) (fun hf ↦ Or.inr ⟨hs, hf⟩)
  · intro hu
    have hh : JoinRangeCells.augMem (coordinates m j) p.1 ∧
        JoinRangeCells.augMem (tail m j) p.2 := by
      rcases hu with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact ⟨JoinRangeCells.augMem_mono inf_le_left h₀, h₁⟩
      · exact ⟨h₀, JoinRangeCells.augMem_mono (iSup_le fun _ ↦ inf_le_left) h₁⟩
    refine ⟨?_, hh.1, hh.2⟩
    have hp := (h hh.1 hh.2).2 (hu.elim (fun hh ↦ Or.inl hh.1) (fun hh ↦ Or.inr hh.2))
    have hl := hL ((JoinRangeCells.mem_range_iff _ _ d c p).2 hh)
    have hl' : ∃ k : {k : ℕ // 1 ≤ k ∧ k ≤ m+1},
        JoinRangeCells.augMem (coordinates m k.val) p.1 ∧
          JoinRangeCells.augMem (tail m k.val) p.2 := by
      simpa only [layout, stage, piece, Subfunctor.iSup_obj, Set.mem_iUnion,
        JoinRangeCells.mem_range_iff] using hl
    rcases hp with h₀ | h₁ | h₂ | h₃ | ⟨k, hk, hk', h₄⟩
    · exact Or.inl ⟨hl', Or.inl (Or.inl (Or.inl h₀))⟩
    · exact Or.inl ⟨hl', Or.inl (Or.inl (Or.inr h₁))⟩
    · exact Or.inl ⟨hl', Or.inl (Or.inr h₂)⟩
    · exact Or.inl ⟨hl', Or.inr h₃⟩
    · exact Or.inr ⟨⟨k, hk, hk'⟩, h₄⟩

private theorem commonStage_succ (m j : ℕ) (hj : j ≤ m+1) :
    commonStage.{u} m (j+1) ⊔ piece m j = commonStage m j := by
  rw [commonStage, commonStage, stage_succ m j hj, sup_assoc]

/-- Assemble the inner-anodyne formal proof from the right-anodyne face
inclusion for each cubical tail. -/
theorem innerAnodyne_common_to_layout (m : ℕ)
    (hCell : ∀ j, 0 < j → j < m+1 →
      rightAnodyneExtensions (Subcomplex.homOfLE
        (inf_le_left : facets.{u} m j ≤ coordinates m j))) :
    innerAnodyneExtensions (Subcomplex.homOfLE
      (sup_le inf_le_left (bound_by m (m+1) (by omega) le_rfl) : common.{u} m ⊔ piece m (m+1) ≤ layout m)) := by
  let G := commonStage.{u} m
  have step (j : ℕ) (hj : 0 < j) (hj' : j < m+1) :
      innerAnodyneExtensions (Subcomplex.homOfLE (show G (j+1) ≤ G j from by
        change commonStage m (j+1) ≤ commonStage m j
        rw [← commonStage_succ m j hj'.le]
        exact le_sup_left)) := by
    let K := G (j+1) ⊓ piece m j
    have hK : innerAnodyneExtensions (Subcomplex.homOfLE (inf_le_right : K ≤ piece m j)) := by
      have h := JoinRangeCells.innerAnodyne_range_cell
        (A := facets m j) (C := coordinates m j) (B := tailBoundary m j) (D := tail m j)
        inf_le_left (iSup_le fun _ ↦ inf_le_left) (hCell j hj hj')
      have he := commonStage_inf_piece.{u} m j hj hj'
      change innerAnodyneExtensions (Subcomplex.homOfLE (show K ≤ piece m j from inf_le_right))
      have h' := innerAnodyneExtensions.comp_mem (Subcomplex.homOfLE he.le)
        (Subcomplex.homOfLE (sup_le (JoinRangeCells.range_mono inf_le_left le_rfl)
          (JoinRangeCells.range_mono le_rfl (iSup_le fun _ ↦ inf_le_left))))
        (innerAnodyneExtensions.of_isIso (Subcomplex.eqToIso he).hom) h
      have he' : Subcomplex.homOfLE he.le ≫ (Subcomplex.homOfLE (sup_le
          (JoinRangeCells.range_mono inf_le_left le_rfl)
          (JoinRangeCells.range_mono le_rfl (iSup_le fun _ ↦ inf_le_left)))) =
            (Subcomplex.homOfLE (inf_le_right : K ≤ piece m j)) := Subcomplex.homOfLE_comp _ _
      exact he' ▸ h'
    let sq : Subcomplex.BicartSq K (piece m j) (G (j+1)) (G j) :=
      ⟨(sup_comm _ _).trans (commonStage_succ m j hj'.le), inf_comm _ _⟩
    exact innerAnodyneExtensions.of_isPushout sq.isPushout.flip hK
  have hG (i : ℕ) (hi : i ≤ m) :
      innerAnodyneExtensions (Subcomplex.homOfLE (show G (i+1) ≤ G 1 from by
        apply sup_le le_sup_left
        exact (iSup_le fun k ↦ (bound_by m k.val (by omega) k.prop.2).trans le_sup_right))) := by
    induction i with
    | zero => exact innerAnodyneExtensions.id_mem _
    | succ i ih =>
      exact innerAnodyneExtensions.comp_mem _ _ (step (i+1) (by omega) (by omega)) (ih (by omega))
  have terminal : G (m+1) = common m ⊔ piece m (m+1) := by
    change common m ⊔ stage m (m+1) = _
    rw [stage_terminal]
  have initial : G 1 = layout m := sup_eq_right.mpr inf_le_left
  have h := hG m le_rfl
  let a : ((common m ⊔ piece m (m+1) : (ambient.{u} m).Subcomplex) : SSet) ⟶ G (m+1) := Subcomplex.homOfLE terminal.symm.le
  let c : (G 1 : SSet) ⟶ layout m := Subcomplex.homOfLE initial.le
  have ha : innerAnodyneExtensions a :=
    innerAnodyneExtensions.of_isIso (Subcomplex.eqToIso terminal.symm).hom
  have hc : innerAnodyneExtensions c :=
    innerAnodyneExtensions.of_isIso (Subcomplex.eqToIso initial).hom
  have hAll := innerAnodyneExtensions.comp_mem _ _ ha (innerAnodyneExtensions.comp_mem _ _ h hc)
  dsimp only [a, c] at hAll
  rw [Subcomplex.homOfLE_comp, Subcomplex.homOfLE_comp] at hAll
  exact hAll

end

end BoundedJoinLayout
