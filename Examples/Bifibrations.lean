import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-! HTT Definition 2.4.7.2, Remark 2.4.7.4 and Lemma 2.4.7.5 on concrete witnesses.

The witnesses are:
* every isomorphism `X ⟶ S × T`, in particular the identity of `S × T`;
* the product `f × g : L × R ⟶ S × T` of a left fibration `f` and a right fibration `g` between
  ∞-categories;
* the identity of `Δ¹ × Δ⁰`, whose edge `(0 ⟶ 1, id)` is not Cartesian for the projection to
  `Δ⁰` because `0 ⟶ 1` is not an equivalence of `Δ¹`;
* the vertex `{0} × Δ⁰ ⊆ Δ¹ × Δ⁰`, which is not a bifibration: the edge `0 ⟶ 1` of `Δ¹` has no
  lift with source `0`. This checks the orientation of Definition 2.4.7.2. The inclusion is a
  right fibration, so it would satisfy the definition with the roles of `S` and `T` exchanged
  (this is not formalized here). -/

open CategoryTheory Limits HigherToposTheory SSet CartesianMonoidalCategory
open scoped Simplicial MonoidalCategory

universe u

namespace BifibrationsTests

noncomputable section

open SSet.HomotopyCategory (homMk)

/-! ### Isomorphisms -/

/-- Every isomorphism `X ⟶ S × T` is a bifibration. -/
theorem isBifibration_of_isIso {X S T : SSet.{u}} (p : X ⟶ S ⊗ T) [IsIso p] :
    IsBifibration p :=
  ⟨⟨innerFibrations.of_isIso p⟩, fun _ _ _ _ _ ↦ inferInstance, fun _ _ _ _ _ ↦ inferInstance⟩

theorem isBifibration_id (S T : SSet.{u}) : IsBifibration (𝟙 (S ⊗ T)) :=
  isBifibration_of_isIso _

-- Lemma 2.4.7.5 for the identity: the projection `S × T ⟶ T` is a Cartesian fibration.
example (S T : SSet.{u}) [S.Quasicategory] : IsCartesianFibration (𝟙 (S ⊗ T) ≫ snd S T) :=
  (isBifibration_id S T).isCartesianFibration_snd

/-! ### Products of a left fibration and a right fibration -/

/-- A lifting problem against `f × g` is solved by solving its two components. -/
theorem hasLift_tensorHom {A B L R S T : SSet.{u}} {i : A ⟶ B} {f : L ⟶ S} {g : R ⟶ T}
    {a : A ⟶ L ⊗ R} {b : B ⟶ S ⊗ T} (sq : CommSq a i (f ⊗ₘ g) b)
    (h₁ : ∀ sq₁ : CommSq (a ≫ fst L R) i f (b ≫ fst S T), sq₁.HasLift)
    (h₂ : ∀ sq₂ : CommSq (a ≫ snd L R) i g (b ≫ snd S T), sq₂.HasLift) : sq.HasLift := by
  have sq₁ : CommSq (a ≫ fst L R) i f (b ≫ fst S T) := ⟨by
    rw [Category.assoc, ← tensorHom_fst, ← Category.assoc, sq.w, Category.assoc]⟩
  have sq₂ : CommSq (a ≫ snd L R) i g (b ≫ snd S T) := ⟨by
    rw [Category.assoc, ← tensorHom_snd, ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨l₁⟩ := (h₁ sq₁).exists_lift
  obtain ⟨l₂⟩ := (h₂ sq₂).exists_lift
  refine ⟨⟨{ l := lift l₁.l l₂.l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, l₁.fac_left]
    · rw [Category.assoc, lift_snd, l₂.fac_left]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, l₁.fac_right]
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, l₂.fac_right]

/-- The product of a left fibration `f : L ⟶ S` and a right fibration `g : R ⟶ T` between
∞-categories is a bifibration. A horn `Λⁿ₀` over a simplex whose initial edge is degenerate in `T`
lifts in `L` because `f` is a left fibration, and in `R` by Joyal's lifting theorem. The horns
`Λⁿₙ` are dual. -/
theorem isBifibration_tensorHom {L R S T : SSet.{u}} [S.Quasicategory] [T.Quasicategory]
    {f : L ⟶ S} {g : R ⟶ T} (hf : IsLeftFibration f) (hg : IsRightFibration g) :
    IsBifibration (f ⊗ₘ g) := by
  refine ⟨?_, fun n a b sq hb ↦ ?_, fun n a b sq hb ↦ ?_⟩
  · rw [innerFibration_iff]
    rintro _ _ _ @⟨n, i, h0, hn⟩
    constructor
    intro a b sq
    exact hasLift_tensorHom sq (fun sq₁ ↦ (hf (n + 1) i hn).sq_hasLift sq₁)
      (fun sq₂ ↦ (hg (n + 1) i h0).sq_hasLift sq₂)
  · exact hasLift_tensorHom sq (fun sq₁ ↦ (hf n 0 Fin.last_pos').sq_hasLift sq₁)
      (fun sq₂ ↦ hasLift_firstHorn_of_isRightFibration hg sq₂ hb)
  · exact hasLift_tensorHom sq (fun sq₁ ↦ hasLift_lastHorn_of_isLeftFibration hf sq₁ hb)
      (fun sq₂ ↦ (hg n (Fin.last (n + 1)) Fin.last_pos').sq_hasLift sq₂)

-- Lemma 2.4.7.5 for `f × g`: the composite `L × R ⟶ R ⟶ T` is a Cartesian fibration, and an
-- edge is Cartesian exactly when its image under `L × R ⟶ L ⟶ S` is an equivalence.
example {L R S T : SSet.{u}} [S.Quasicategory] [T.Quasicategory] {f : L ⟶ S} {g : R ⟶ T}
    (hf : IsLeftFibration f) (hg : IsRightFibration g) :
    IsCartesianFibration (snd L R ≫ g) := by
  rw [← tensorHom_snd]
  exact (isBifibration_tensorHom hf hg).isCartesianFibration_snd

example {L R S T : SSet.{u}} [S.Quasicategory] [T.Quasicategory] {f : L ⟶ S} {g : R ⟶ T}
    (hf : IsLeftFibration f) (hg : IsRightFibration g) {x y : (L ⊗ R) _⦋0⦌} (e : Edge x y) :
    IsCartesianEdge ((f ⊗ₘ g) ≫ snd S T) (yonedaEquiv.symm e.edge) ↔
      IsIso (homMk (e.map ((f ⊗ₘ g) ≫ fst S T))) :=
  (isBifibration_tensorHom hf hg).isCartesianEdge_snd_iff_isIso e

/-! ### A non-Cartesian edge -/

/-- The edge `(0 ⟶ 1, id)` of `Δ¹ × Δ⁰`. -/
abbrev edgeOneZero : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)

-- The edge `0 ⟶ 1` of `Δ¹` is not an equivalence, so by Lemma 2.4.7.5 the edge `(0 ⟶ 1, id)` is
-- not Cartesian for the projection `Δ¹ × Δ⁰ ⟶ Δ⁰`.
theorem not_isCartesianEdge_edgeOneZero :
    ¬ IsCartesianEdge (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[0]) ≫ snd _ _) edgeOneZero.{u} := by
  rw [(isBifibration_id _ _).isCartesianEdge_snd_iff, Category.id_comp, lift_fst]
  intro h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 h
  exact stdSimplex_one_false_of_edge I.inv rfl rfl

-- The degenerate edge at the vertex `(0, ∗)` is Cartesian, being quasi-Cartesian.
example : IsCartesianEdge (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[0]) ≫ snd _ _)
    (SSet.const (yonedaEquiv (lift (stdSimplex.δ 1) (𝟙 _) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0]))) :=
  (isBifibration_id _ _).isCartesianEdge_of_isDegenerateEdge _ (IsDegenerateEdge.comp ⟨_, rfl⟩ _)

/-! ### Orientation -/

/-- The vertex `(0, ∗)` of `Δ¹ × Δ⁰`. -/
abbrev vertexZero : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] :=
  lift (stdSimplex.δ 1) (𝟙 _)

-- `{0} ⊆ Δ¹` is not a bifibration over `Δ¹ × Δ⁰`: the first condition, with `n = 1`, would lift
-- the edge `0 ⟶ 1` from the vertex `0`.
theorem not_isBifibration_vertexZero : ¬ IsBifibration vertexZero.{u} := by
  intro hp
  have hx : 𝟙 _ ≫ vertexZero.{u} = stdSimplex.δ (1 : Fin 2) ≫ edgeOneZero := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.id_comp, lift_fst, Category.assoc, lift_fst, Category.comp_id]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨e, -, he⟩ := hp.exists_lift_of_source edgeOneZero (𝟙 _) hx
    (isDegenerateEdge_of_isTerminal stdSimplex.isTerminalObj₀ _)
  have h₁ : e ≫ stdSimplex.δ (1 : Fin 2) = 𝟙 _ := by
    have := congrArg (· ≫ fst _ _) he
    simpa only [Category.assoc, lift_fst] using this
  have h₂ : stdSimplex.δ (0 : Fin 2) ≫ e = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₃ : stdSimplex.δ.{u} (1 : Fin 2) = stdSimplex.δ 0 := by
    have := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) h₁
    simpa only [← Category.assoc, h₂, Category.id_comp, Category.comp_id] using this
  have h₄ := congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ yonedaEquiv v 0) h₃
  exact absurd h₄ (by decide)

/-! ### Opposite orientation -/

private abbrev reversedEdge : (Δ[1] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}).op ⊗ (Δ[1] : SSet.{0}).op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ bifibrationOp edgeOneZero

private theorem reversedEdge_snd :
    reversedEdge ≫ snd _ _ = (stdSimplex.opIso ⦋1⦌).inv := by
  rw [reversedEdge, Category.assoc, bifibrationOp_snd, edgeOneZero, lift_fst]
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

private def pointOpTerminal : IsTerminal (Δ[0] : SSet.{0}).op :=
  stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm

private theorem reversedEdge_target :
    (stdSimplex.opIso ⦋0⦌).inv ≫ bifibrationOp vertexZero =
      stdSimplex.δ (0 : Fin 2) ≫ reversedEdge := by
  have hVertex : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) =
      stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    apply SSet.opObjEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  apply CartesianMonoidalCategory.hom_ext
  · exact pointOpTerminal.hom_ext _ _
  · rw [Category.assoc, Category.assoc, reversedEdge_snd, bifibrationOp_snd, vertexZero, lift_fst]
    exact hVertex

example :
    ¬ IsBifibration (bifibrationOp vertexZero.{0}) ∧
      IsDegenerateEdge (reversedEdge ≫ fst _ _) ∧
      ¬ ∃ e : (Δ[1] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}).op,
        e ≫ bifibrationOp vertexZero = reversedEdge := by
  refine ⟨fun hp ↦ not_isBifibration_vertexZero ((isBifibration_iff_bifibrationOp _).2 hp),
    isDegenerateEdge_of_isTerminal pointOpTerminal _, ?_⟩
  rintro ⟨e, he⟩
  have h : e ≫ bifibrationOp vertexZero ≫ snd _ _ ≫ (stdSimplex.opIso ⦋1⦌).hom = 𝟙 _ := by
    rw [← Category.assoc e, he, ← Category.assoc, reversedEdge_snd, Iso.inv_hom_id]
  have hFaces : stdSimplex.δ.{0} (0 : Fin 2) = stdSimplex.δ 1 := by
    have hPoint : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ 1 ≫ e :=
      pointOpTerminal.hom_ext _ _
    have h' := congrArg (· ≫ bifibrationOp vertexZero ≫ snd _ _ ≫ (stdSimplex.opIso ⦋1⦌).hom) hPoint
    simpa only [Category.assoc, h, Category.comp_id] using h'
  exact (by decide : (1 : Fin 2) ≠ 0)
    (congrArg (fun v : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦ SSet.yonedaEquiv v 0) hFaces)

-- The missing edge is prescribed by the last outer horn, with its target fixed.
example (hp : IsBifibration (bifibrationOp vertexZero.{0})) :
    ∃ e : (Δ[1] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}).op,
      stdSimplex.δ (0 : Fin 2) ≫ e = (stdSimplex.opIso ⦋0⦌).inv ∧
      e ≫ bifibrationOp vertexZero = reversedEdge :=
  hp.exists_lift_of_target reversedEdge _ reversedEdge_target
    (isDegenerateEdge_of_isTerminal pointOpTerminal _)

end

end BifibrationsTests
