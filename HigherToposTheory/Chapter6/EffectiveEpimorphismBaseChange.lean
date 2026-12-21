module

public import HigherToposTheory.Chapter6.CechMonomorphism
public import HigherToposTheory.Chapter6.SquareShapeComparison
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.CartesianFibrations

/-!
# Base change of effective epimorphisms

[HTT Remarks 6.2.3.6 and 6.2.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=605)
(April 9, 2017, PDF pp. 605–606, printed pp. 587–588).

A transformation of diagrams `K ⟶ C` is a map `K ⟶ Fun(Δ¹, C)`; it is Cartesian
(`IsCartesianTransformation`) when each of its squares is a pullback.

- `isPullbackSquare_source_of_isCartesianTransformation` and
  `isLimitDiagram_source_of_isCartesianTransformation`: **the cube lemma**. If a Cartesian
  transformation of squares has a pullback square as its target, then its source is a pullback
  square. The cube is read as a square in `Fun(Δ¹, C)` along a second direction. Three of its
  sides are Cartesian for target evaluation, and two applications of HTT Proposition 2.4.1.7
  give the fourth.
- `isCechNerve_source_of_isCartesianTransformation`: a Cartesian transformation on
  `N(Δ)ᵒᵖ ⋆ Δ⁰` whose target is the cone of a Čech nerve has the cone of a Čech nerve as its
  source. By HTT Proposition 6.1.2.11 (`isCechNerve_iff`) a Čech nerve is a groupoid object whose
  degree-one square is a pullback. Each face square of the source and its degree-one square is
  the source of a Cartesian transformation of squares whose target is the corresponding square of
  the target, so the cube lemma applies.
- **HTT Remark 6.2.3.8**: `IsEffectiveEpimorphism.baseChange_of_isCartesianEdge` and
  `IsEffectiveEpimorphism.baseChange_of_isPullbackSquare`. A base change of an effective
  epimorphism is an effective epimorphism. The Čech nerve of `f : x → t` is a colimit diagram.
  The square that exhibits `f'` as the base change of `f` is extended to a Cartesian
  transformation over the cone of the Čech nerve (`exists_isCartesianTransformation_extend`). Its
  source is a colimit diagram by universality (HTT Lemma 6.1.3.3), a Čech nerve by the previous
  item, and its augmentation edge is `f'`.
- **HTT Remark 6.2.3.6**: `IsQuasicategoryLeftAdjoint.isEffectiveEpimorphism_map` and
  `IsQuasicategoryLeftAdjoint.isEffectiveEpimorphism_map_of_isLeftExactAt`. A left exact functor
  with a right adjoint carries effective epimorphisms to effective epimorphisms: it preserves
  Čech nerves (HTT Lemma 6.1.4.3) and colimits (HTT Proposition 5.2.3.5).

**Hypotheses.** The printed Remark 6.2.3.8 assumes a semitopos. The statements here assume
universal colimits of shape `N(Δ)ᵒᵖ` (`HasUniversalColimitsOfShape`, which includes pullbacks) and
the existence of `N(Δ)ᵒᵖ`-indexed colimits. Effectiveness of groupoids is not used. The printed
Remark 6.2.3.6 assumes a geometric morphism of ∞-topoi `f_*` and concerns its left adjoint `f^*`.
The statements here assume only that the functor has a right adjoint and is left exact, or left
exact at the two objects of the morphism. Source erratum (hub issue #3143): the printed Remark
6.2.3.8 writes the base change of `f : X → T` along `S → T` as a map `X ×_T S → X`; its target is
`S`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace EffectiveEpimorphismBaseChange

/-- The vertex `i` of `Δ¹`. -/
private abbrev iv (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The side `{a} × Δ¹` of the square `Δ¹ ⊗ Δ¹`. -/
private abbrev vertEdge (a : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (iv a)) (𝟙 _)

/-- The side `Δ¹ × {b}` of the square `Δ¹ ⊗ Δ¹`. -/
private abbrev horizEdge (b : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (iv b))

/-- The diagonal of the square `Δ¹ ⊗ Δ¹`. -/
private abbrev diagEdge : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (𝟙 _)

/-- The 2-simplex `(0, 0) → (1, 0) → (1, 1)` of `Δ¹ ⊗ Δ¹`. -/
private abbrev lowerTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.σ 1)) (stdSimplex.map (SimplexCategory.σ 0))

/-- The 2-simplex `(0, 0) → (0, 1) → (1, 1)` of `Δ¹ ⊗ Δ¹`. -/
private abbrev upperTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.σ 0)) (stdSimplex.map (SimplexCategory.σ 1))

private theorem δ_zero_lowerTriangle :
    stdSimplex.δ (0 : Fin 3) ≫ lowerTriangle.{u} = vertEdge 1 := by
  apply CartesianMonoidalCategory.hom_ext <;>
  · simp only [comp_lift, lift_fst, lift_snd]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

private theorem δ_one_lowerTriangle :
    stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle.{u} = diagEdge := by
  apply CartesianMonoidalCategory.hom_ext <;>
  · simp only [comp_lift, lift_fst, lift_snd]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

private theorem δ_two_lowerTriangle :
    stdSimplex.δ (2 : Fin 3) ≫ lowerTriangle.{u} = horizEdge 0 := by
  apply CartesianMonoidalCategory.hom_ext <;>
  · simp only [comp_lift, lift_fst, lift_snd]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

private theorem δ_zero_upperTriangle :
    stdSimplex.δ (0 : Fin 3) ≫ upperTriangle.{u} = horizEdge 1 := by
  apply CartesianMonoidalCategory.hom_ext <;>
  · simp only [comp_lift, lift_fst, lift_snd]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

private theorem δ_one_upperTriangle :
    stdSimplex.δ (1 : Fin 3) ≫ upperTriangle.{u} = diagEdge := by
  apply CartesianMonoidalCategory.hom_ext <;>
  · simp only [comp_lift, lift_fst, lift_snd]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

private theorem δ_two_upperTriangle :
    stdSimplex.δ (2 : Fin 3) ≫ upperTriangle.{u} = vertEdge 0 := by
  apply CartesianMonoidalCategory.hom_ext <;>
  · simp only [comp_lift, lift_fst, lift_snd]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

/-- **Three Cartesian sides of a square.** Let `p` be an inner fibration over a quasicategory
and let `Q` be a square in its source. If the sides `{1} × Δ¹`, `Δ¹ × {0}` and `Δ¹ × {1}` of `Q`
are `p`-Cartesian, so is the side `{0} × Δ¹`. This is HTT Proposition 2.4.1.7 applied to the two
triangles of the square. -/
private theorem isCartesianEdge_vertEdge_zero {X S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S)
    [InnerFibration p] (Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₁ : IsCartesianEdge p (vertEdge 1 ≫ Q)) (h₀' : IsCartesianEdge p (horizEdge 0 ≫ Q))
    (h₁' : IsCartesianEdge p (horizEdge 1 ≫ Q)) : IsCartesianEdge p (vertEdge 0 ≫ Q) := by
  have hdiag : IsCartesianEdge p (diagEdge ≫ Q) := by
    have h := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p (lowerTriangle ≫ Q)
      (by rw [← Category.assoc, δ_zero_lowerTriangle]; exact h₁)).1
      (by rw [← Category.assoc, δ_two_lowerTriangle]; exact h₀')
    rwa [← Category.assoc, δ_one_lowerTriangle] at h
  have h := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p (upperTriangle ≫ Q)
    (by rw [← Category.assoc, δ_zero_upperTriangle]; exact h₁')).2
    (by rw [← Category.assoc, δ_one_upperTriangle]; exact hdiag)
  rwa [← Category.assoc, δ_two_upperTriangle] at h

/-- Evaluation at an endpoint of the arrows of a map `e : K ⟶ Fun(Δ¹, C)`. -/
private theorem comp_arrowEndpoint_eq {K C : SSet.{u}}
    (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    e ≫ arrowEndpoint C i = lift (SSet.const (iv i)) (𝟙 K) ≫ uncurry e := by
  rw [← curry_uncurry e, LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
  rfl

/-- The permutation `(i, (t, j)) ↦ (t, (i, j))` of `Δ¹ ⊗ (Δ¹ ⊗ Δ¹)`. It reads a map
`Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, C)`, whose arrow coordinate is `t`, as a square in `Fun(Δ¹, C)` whose arrow
coordinate is `i`. -/
private abbrev cubeSwap :
    (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶
      (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- If `C` has pullbacks (target evaluation is a Cartesian fibration), a transformation on `Δ¹`
given by a single Cartesian edge is a Cartesian transformation: the remaining edges of `Δ¹` are
degenerate. -/
private theorem isCartesianTransformation_of_isCartesianEdge {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    {α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hα : IsCartesianEdge (arrowEndpoint C 1) α) : IsCartesianTransformation α := by
  rw [isCartesianTransformation_iff_cartesianEdges]
  intro e
  rcases stdSimplex_one_edge_cases e with h | rfl
  · exact hp.isCartesianEdge_comp_of_apply_eq e h α
  · rwa [Category.id_comp]

end EffectiveEpimorphismBaseChange

open EffectiveEpimorphismBaseChange

/-- Cartesian transformations are stable under restriction along any map of diagram shapes. -/
theorem IsCartesianTransformation.precomp {K L C : SSet.{u}}
    {α : L ⟶ (ihom (Δ[1] : SSet.{u})).obj C} (hα : IsCartesianTransformation α) (g : K ⟶ L) :
    IsCartesianTransformation (g ≫ α) :=
  fun e ↦ by simpa only [Category.assoc] using hα (e ≫ g)

/-- **The cube lemma, for squares `Δ¹ ⊗ Δ¹`, from two edges.** Let `s : Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, C)` be
a transformation between two squares of a quasicategory `C` whose squares on the two sides
`Δ¹ × {0}` and `Δ¹ × {1}` are pullbacks (Cartesian edges for target evaluation). If its target
`s ≫ arrowEndpoint C 1` is a pullback square, so is its source `s ≫ arrowEndpoint C 0`.

Read the cube as a square `Q` in `Fun(Δ¹, C)` whose arrows go along the first coordinate of
`Δ¹ ⊗ Δ¹`. Two opposite sides of `Q` are the source and the target squares of `s`, read as edges
of `Fun(Δ¹, C)`; the other two are the transposes of the squares of `s` on the sides `Δ¹ × {0}`
and `Δ¹ × {1}`. The last three are Cartesian for target evaluation, hence so is the source side
(HTT Proposition 2.4.1.7, twice). -/
theorem isPullbackSquare_source_of_isCartesianEdge_sides {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hs : ∀ b : Fin 2, IsCartesianEdge (arrowEndpoint C 1)
      (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ s))
    (h₁ : IsPullbackSquare (s ≫ arrowEndpoint C 1)) :
    IsPullbackSquare (s ≫ arrowEndpoint C 0) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry (cubeSwap ≫ uncurry s)
  -- The two coordinate identities `(i, j) ↦ (t, (i, j))` and `(i, t) ↦ (t, (i, b))` hold by
  -- unfolding the chosen products.
  have hv (t : Fin 2) : vertEdge t ≫ Q = curry (s ≫ arrowEndpoint C t) := by
    rw [← curry_natural_left, comp_arrowEndpoint_eq, ← Category.assoc]
    rfl
  have hh (b : Fin 2) : horizEdge b ≫ Q = arrowTranspose (horizEdge b ≫ s) := by
    rw [arrowTranspose, ← curry_natural_left, uncurry_natural_left, ← Category.assoc,
      ← Category.assoc]
    rfl
  have hpb (t : Fin 2) : IsCartesianEdge (arrowEndpoint C 1) (vertEdge t ≫ Q) ↔
      IsPullbackSquare (s ≫ arrowEndpoint C t) := by
    rw [hv, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
  have hcart (b : Fin 2) : IsCartesianEdge (arrowEndpoint C 1) (horizEdge b ≫ Q) := by
    rw [hh, isCartesianEdge_arrowTranspose_iff]
    exact hs b
  exact (hpb 0).1 (isCartesianEdge_vertEdge_zero _ Q ((hpb 1).2 h₁) (hcart 0) (hcart 1))

/-- **The cube lemma, for squares `Δ¹ ⊗ Δ¹`.** Let `s : Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, C)` be a Cartesian
transformation between two squares of a quasicategory `C`. If its target
`s ≫ arrowEndpoint C 1` is a pullback square, so is its source `s ≫ arrowEndpoint C 0`. Only the
squares of `s` on the sides `Δ¹ × {0}` and `Δ¹ × {1}` are used
(`isPullbackSquare_source_of_isCartesianEdge_sides`). -/
theorem isPullbackSquare_source_of_isCartesianTransformation {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hs : IsCartesianTransformation s) (h₁ : IsPullbackSquare (s ≫ arrowEndpoint C 1)) :
    IsPullbackSquare (s ≫ arrowEndpoint C 0) :=
  isPullbackSquare_source_of_isCartesianEdge_sides
    (fun _ ↦ (isCartesianTransformation_iff_cartesianEdges s).1 hs _) h₁

/-- **The cube lemma, for limit diagrams on `Δ⁰ ⋆ N(FaceCospan)`.** Let
`q : Δ⁰ ⋆ N(FaceCospan) ⟶ Fun(Δ¹, C)` be a Cartesian transformation in a quasicategory `C`. If
its target is a limit diagram, so is its source. This is the encoding of pullback squares used
by groupoid objects (`faceSquareDiagram`) and by Čech nerves (`augmentationPullbackSquare`). -/
theorem isLimitDiagram_source_of_isCartesianTransformation {C : SSet.{u}} [C.Quasicategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsCartesianTransformation q) (h₁ : IsLimitDiagram (q ≫ arrowEndpoint C 1)) :
    IsLimitDiagram (q ≫ arrowEndpoint C 0) := by
  rw [isLimitDiagram_iff_isPullbackSquare, ← Category.assoc] at h₁ ⊢
  exact isPullbackSquare_source_of_isCartesianTransformation (hq.precomp _) h₁

/-- **Pullbacks of Čech nerves.** Let `β : N(Δ)ᵒᵖ ⋆ Δ⁰ ⟶ Fun(Δ¹, C)` be a Cartesian
transformation in a quasicategory `C` whose target is the cone of a Čech nerve `V`. Then its source
is the cone of a Čech nerve. No limits or colimits need to exist in `C`.

By HTT Proposition 6.1.2.11 (`isCechNerve_iff`) it suffices that the face squares of the source
and its degree-one square are pullbacks. Each of them is the source of a Cartesian transformation
of squares (the restriction of `β`) whose target is the corresponding square of `V`, a pullback,
so the cube lemma applies. -/
theorem isCechNerve_source_of_isCartesianTransformation {C : SSet.{u}} [C.Quasicategory]
    {β : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj C}
    (hβ : IsCartesianTransformation β) {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerve V)
    (hβV : β ≫ arrowEndpoint C 1 = augmentedSimplicialObjectConeEquiv C V) :
    IsCechNerve ((augmentedSimplicialObjectConeEquiv C).symm (β ≫ arrowEndpoint C 0)) := by
  let B : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj C) :=
    simplicialObjectAugmentationIso.inv ≫ β
  have hB : IsCartesianTransformation B := hβ.precomp _
  have hB₁ : B ≫ arrowEndpoint C 1 = V := by
    simp only [B, Category.assoc, hβV, augmentedSimplicialObjectConeEquiv_apply,
      Iso.inv_hom_id_assoc]
  have hW : (augmentedSimplicialObjectConeEquiv C).symm (β ≫ arrowEndpoint C 0) =
      B ≫ arrowEndpoint C 0 := by
    rw [Equiv.symm_apply_eq, augmentedSimplicialObjectConeEquiv_apply]
    simp only [B, Category.assoc, Iso.hom_inv_id_assoc]
  have hforget (W : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u})).obj C)) (i : Fin 2) :
      AugmentedSimplicialObjectIn.forget (W ≫ arrowEndpoint C i) =
        W.forget ≫ arrowEndpoint C i := by
    rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq,
      Category.assoc]
  rw [hW]
  rw [isCechNerve_iff] at hV ⊢
  refine ⟨fun n S T s hST h ↦ ?_, ?_⟩
  · rw [hforget, SimplicialObjectRestriction.faceSquareDiagram_comp]
    refine isLimitDiagram_source_of_isCartesianTransformation ?_ ?_
    · have hsq : SimplicialObjectRestriction.faceSquareDiagram B.forget S T s h =
          SimplicialObjectRestriction.faceSquareDiagram (𝟙 _) S T s h ≫ B.forget := by
        rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, Category.id_comp]
      rw [hsq, AugmentedSimplicialObjectIn.forget_eq, ← Category.assoc]
      exact hB.precomp _
    · rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, ← hforget, hB₁]
      exact hV.1 n S T s hST h
  · rw [augmentationPullbackSquare_comp]
    refine isLimitDiagram_source_of_isCartesianTransformation ?_ ?_
    · exact hB.precomp _
    · rw [← augmentationPullbackSquare_comp, hB₁]
      exact hV.2

/-- The source arrow of a transposed square is the source component of the square. -/
private theorem arrowTranspose_comp_arrowEndpoint_zero {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowTranspose F ≫ arrowEndpoint C 0 =
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ F)) := by
  rw [← arrowVertexEquiv_δ_one_arrowTranspose (arrowTranspose F), arrowTranspose_involutive]

/-- **HTT Remark 6.2.3.8, Cartesian edge form.** Let `C` be a quasicategory with universal
colimits of shape `N(Δ)ᵒᵖ` (which includes pullbacks) in which every `N(Δ)ᵒᵖ`-indexed diagram has a
colimit. Let `E` be an edge of `Fun(Δ¹, C)` from `f' : x' → s` to `f : x → t` that is Cartesian
for target evaluation, so that `f'` is the base change of `f` along the edge `s → t` under `E`.
If `f` is an effective epimorphism, so is `f'`.

The printed remark assumes that `C` is a semitopos and deduces the claim from Proposition
6.2.3.7(3) applied to the pullback functor `C_{/T} → C_{/S}`. Here the Čech nerve of `f`, a
colimit diagram, is pulled back directly. The transpose of `E` extends to a Cartesian
transformation over the cone of the Čech nerve (`exists_isCartesianTransformation_extend`). Its
source is a colimit diagram by universality (HTT Lemma 6.1.3.3) and a Čech nerve by
`isCechNerve_source_of_isCartesianTransformation`, and its augmentation edge is `f'`.
Effectiveness of groupoids is not used. -/
theorem IsEffectiveEpimorphism.baseChange_of_isCartesianEdge {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hE : IsCartesianEdge (arrowEndpoint C 1) E)
    {x t x' s : C _⦋0⦌} {f : SSet.Edge x t} {f' : SSet.Edge x' s}
    (hEf : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)) =
      SSet.yonedaEquiv.symm f.edge)
    (hEf' : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E)) =
      SSet.yonedaEquiv.symm f'.edge)
    (hf : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism f' := by
  obtain ⟨V, hV, hres⟩ := hf
  let N := (simplexCategoryNerve.{u}).op
  let d := augmentedSimplicialObjectConeEquiv C V
  have hd : IsColimitDiagram d := hres
  -- The square exhibiting `f'` as a base change of `f`, with its arrows along the edge `f`.
  let α := arrowTranspose E
  have hα : IsCartesianEdge (arrowEndpoint C 1) α := (isCartesianEdge_arrowTranspose_iff E).2 hE
  have hα₁ : α ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge := by
    rw [arrowTranspose_comp_arrowEndpoint_one, hEf]
  have hα₀ : α ≫ arrowEndpoint C 0 = SSet.yonedaEquiv.symm f'.edge := by
    rw [arrowTranspose_comp_arrowEndpoint_zero, hEf']
  -- The edge `[0] → [-1]` of the cone `N(Δ)ᵒᵖ ⋆ Δ⁰`.
  let a : (Δ[0] : SSet.{u}) ⟶ N := SSet.const (CechTruncation.degreeVertex 0)
  have : Mono a := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hj : simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialObjectAugmentationIso.hom =
        (simplicialJoinStdIso 0 0).hom ≫ augmentationEdgeMap := by
    rw [← CechTruncation.joinEdge_degreeVertex_zero_augmentation, Iso.hom_inv_id_assoc]
  let α' := (simplicialJoinStdIso 0 0).hom ≫ α
  have hα' : IsCartesianTransformation α' :=
    (isCartesianTransformation_of_isCartesianEdge hU.1 hα).precomp _
  have hα'd : α' ≫ arrowEndpoint C 1 =
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ d := by
    dsimp only [α', d]
    rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc _ _ V, hj,
      Category.assoc _ augmentationEdgeMap V, augmentationEdgeMap_comp, hV.2, Category.assoc, hα₁]
  obtain ⟨β, hβ, hβt, hβα⟩ := exists_isCartesianTransformation_extend hU.1 a d hα' hα'd
  have hβs : IsColimitDiagram (β ≫ arrowEndpoint C 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU β hβ
      (by rw [hβt]; exact hd)
  let W := (augmentedSimplicialObjectConeEquiv C).symm (β ≫ arrowEndpoint C 0)
  have hWβ : augmentedSimplicialObjectConeEquiv C W = β ≫ arrowEndpoint C 0 :=
    Equiv.apply_symm_apply _ _
  have hW : IsCechNerve W := isCechNerve_source_of_isCartesianTransformation hβ hV.1 hβt
  have hWedge : W.app (op ⦋1⦌) augmentationEdge = f'.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← augmentationEdgeMap_comp, ← cancel_epi (simplicialJoinStdIso.{u} 0 0).hom,
      ← Category.assoc, ← hj,
      Category.assoc, ← augmentedSimplicialObjectConeEquiv_apply, hWβ, ← Category.assoc, hβα]
    dsimp only [α']
    rw [Category.assoc, hα₀]
  exact ⟨W, ⟨hW, hWedge⟩, by unfold IsSimplicialResolution; rw [hWβ]; exact hβs⟩

/-- **HTT Remark 6.2.3.8, pullback square form.** In the setting of
`IsEffectiveEpimorphism.baseChange_of_isCartesianEdge`, let `σ : Δ¹ ⊗ Δ¹ ⟶ C` be a pullback
square. If its side `Δ¹ × {1}`, an edge `f : x → t` into the corner, is an effective
epimorphism, then so is the parallel side `Δ¹ × {0}`, the base change `f' : x ×_t s → s` of `f`
along the side `{1} × Δ¹ : s → t`. -/
theorem IsEffectiveEpimorphism.baseChange_of_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    {x t x' s : C _⦋0⦌} {f : SSet.Edge x t} {f' : SSet.Edge x' s}
    (hσf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ =
      SSet.yonedaEquiv.symm f.edge)
    (hσf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ =
      SSet.yonedaEquiv.symm f'.edge)
    (hf : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism f' := by
  have hconst (i : Fin 2) : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (if i = 0 then 1 else 0) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases i <;> fin_cases j <;> (with_unfolding_all rfl)
  refine hf.baseChange_of_isCartesianEdge hU hColim (E := curry σ) ?_ ?_ ?_
  · rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hσ
  · rw [arrowVertexEquiv_δ_comp, uncurry_curry, ← hσf, hconst 1]
    rfl
  · rw [arrowVertexEquiv_δ_comp, uncurry_curry, ← hσf', hconst 0]
    rfl

/-- **HTT Remark 6.2.3.6**, with left exactness at the two objects of the morphism. Let `F` be a
functor with a right adjoint `G`, left exact at the source and the target of an effective
epimorphism `f`. Then `F(f)` is an effective epimorphism.

The printed remark assumes that `F` is the left adjoint `f^*` of a geometric morphism of ∞-topoi.
The argument uses only that `F` has a right adjoint, so it preserves colimits (HTT Proposition
5.2.3.5), and that `F` is left exact, so it preserves Čech nerves (HTT Lemma 6.1.4.3). Both
quasicategories come from the adjunction. -/
theorem IsQuasicategoryLeftAdjoint.isEffectiveEpimorphism_map_of_isLeftExactAt
    {C D : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    {c d : C _⦋0⦌} {f : SSet.Edge c d} (hc : IsLeftExactAt F c) (hd : IsLeftExactAt F d)
    (hf : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism (f.map F) := by
  have hM := hAdj
  obtain ⟨M, -, -⟩ := hM
  have : C.Quasicategory := M.sourceQuasicategory
  have : D.Quasicategory := M.targetQuasicategory
  exact hf.map hc hd fun q hq ↦ hAdj.isColimitDiagram_comp q hq

/-- **HTT Remark 6.2.3.6.** A left exact functor `F` with a right adjoint carries effective
epimorphisms to effective epimorphisms. The left adjoint of a geometric morphism of ∞-topoi is
such a functor. -/
theorem IsQuasicategoryLeftAdjoint.isEffectiveEpimorphism_map
    {C D : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hF : IsLeftExact F) {c d : C _⦋0⦌} {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f) :
    IsEffectiveEpimorphism (f.map F) :=
  hAdj.isEffectiveEpimorphism_map_of_isLeftExactAt (hF.isLeftExactAt c) (hF.isLeftExactAt d) hf

end

end HigherToposTheory
