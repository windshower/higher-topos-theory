module

public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter7.SpacesPointClasses

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.SlicePullbackSquares

/-!
# Maps of spaces with contractible fibres

Let `f : b ⟶ c` be a morphism of the infinity-category `spaces`. We show that `f` is an equivalence
if for every point `y` of `c` there is a pullback square with right side `f`, whose left side is a
morphism between contractible spaces and whose bottom side picks the component of `y`
(`isIso_homMk_of_contractible_fibres`). In other words, a map of spaces with contractible homotopy
fibres is an equivalence, where homotopy fibres are formed in the infinity-category `spaces`.

The proof replaces the map of Kan complexes underlying `f` by a Kan fibration `p`. The strict
pullback of `p` along the constant map at `y` also gives a pullback square of `spaces`. It lies over
a cospan equivalent to the given one, so its left side is an equivalence too. Hence the strict
fibres of `p` are contractible.

## Main results

- `IsSquareWithSides`: a square with its four sides given as edges.
- `IsPullbackSquare.isIso_homMk_iff`: for two pullback squares over equivalent cospans, in any
  quasicategory, the left side of one is an equivalence exactly when the left side of the other is.
- `isSquareWithSides_strictKanSquareNerve`: the sides of a strict square of Kan complexes.
- `isIso_homMk_of_contractible_fibres`: the criterion.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (IsFinal HasSimplicialHomotopyInverse)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- Two arrows with the same underlying edge agree. -/
private theorem arrowVertex_ext {C : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (h : (arrowVertexEdge v).edge = (arrowVertexEdge w).edge) : v = w := by
  rw [arrowVertexEdge_edge_eq, arrowVertexEdge_edge_eq]
    at h
  exact (arrowVertexEquiv C).injective (SSet.yonedaEquiv.injective h)

/-- Composition of edges over a given triangle of the base of an inner fibration. -/
private theorem exists_triangle_of_innerFibration {A C : SSet.{u}} (p : A ⟶ C) [InnerFibration p]
    {f g : (Δ[1] : SSet.{u}) ⟶ A} (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 1 ≫ g)
    (σ : (Δ[2] : SSet.{u}) ⟶ C) (h₂ : stdSimplex.δ 2 ≫ σ = f ≫ p)
    (h₀ : stdSimplex.δ 0 ≫ σ = g ≫ p) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ A, stdSimplex.δ 2 ≫ τ = f ∧ stdSimplex.δ 0 ≫ τ = g ∧ τ ≫ p = σ := by
  let H := horn₂₁.isPushout.{u}
  let d := H.desc f g h
  have sq : CommSq d (horn 2 1).ι p σ := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, H.inl_desc, ← Category.assoc, horn.ι_ι, h₂]
    · rw [← Category.assoc, H.inr_desc, ← Category.assoc, horn.ι_ι, h₀]⟩
  obtain ⟨l⟩ := (((innerFibration_iff p).1 inferInstance) _
    (horn_ι_mem_innerHornInclusions (by decide : (0 : Fin 3) < 1)
      (by decide : (1 : Fin 3) < Fin.last 2))).sq_hasLift sq |>.exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, l.fac_left, H.inl_desc]
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, l.fac_left, H.inr_desc]

/-- The four sides of a square `s : Δ¹ ⊗ Δ¹ ⟶ C`, as edges `a ⟵ x ⟶ b` and `a ⟶ c ⟵ b`. -/
structure IsSquareWithSides {C : SSet.{u}} (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    {x a b c : C _⦋0⦌} (xa : Edge x a) (xb : Edge x b) (ac : Edge a c) (bc : Edge b c) : Prop where
  left : SSet.yonedaEquiv.symm xa.edge =
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s
  top : SSet.yonedaEquiv.symm xb.edge =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s
  bottom : SSet.yonedaEquiv.symm ac.edge =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s
  right : SSet.yonedaEquiv.symm bc.edge =
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s

/-- **Pullback squares over equivalent cospans.** Let `s₁` and `s₃` be pullback squares of a
quasicategory with left sides `x ⟶ a` and `x' ⟶ a`, over the cospans `a ⟶ c ⟵ b` and
`a ⟶ c' ⟵ b'`. Let `s₂` be a square from `b ⟶ c` to `b' ⟶ c'` whose other two sides `b ⟶ b'` and
`c ⟶ c'` are equivalences, and suppose that `a ⟶ c ⟶ c'` is `a ⟶ c'` in the homotopy category. Then
`x ⟶ a` is an equivalence exactly when `x' ⟶ a` is. -/
theorem IsPullbackSquare.isIso_homMk_iff {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ s₃ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₃ : IsPullbackSquare s₃) {x a b c b' c' x' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'}
    {xa' : Edge x' a} {xb' : Edge x' b'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (h₃ : IsSquareWithSides s₃ xa' xb' ac' bc')
    (hbb : IsIso (homMk bb)) (hcc : IsIso (homMk cc))
    (hac : homMk ac ≫ homMk cc = homMk ac') : IsIso (homMk xa) ↔ IsIso (homMk xa') := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, -, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, -, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain ⟨z₀, z₁, F₃, hF₃, h₃₀, -, h₃₂, h₃₃⟩ :=
    exists_edge_of_square h₃.left h₃.top h₃.bottom h₃.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  obtain rfl : z₁ = w₁ := arrowVertex_ext (h₃₃.symm.trans h₂₃)
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  have hC₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs₁
  have hC₃ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₃.edge) := by
    rw [hF₃, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs₃
  have hiso {x y x' y' : C _⦋0⦌} {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge)
      (he : IsIso (homMk e)) : IsEquivalenceEdge (SSet.yonedaEquiv.symm e'.edge) :=
    isIso_homMk_of_edge_eq e _ (h.trans (Equiv.apply_symm_apply _ _).symm) he
  have hC₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) := by
    have hE : IsEquivalenceEdge (SSet.yonedaEquiv.symm F₂.edge) :=
      isEquivalenceEdge_of_arrowEndpoints _ (by rw [hedge]; exact hiso h₂₁ hbb)
        (by rw [hedge]; exact hiso h₂₂ hcc)
    have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
      (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm F₂.edge)))).1 hE).1
    rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at h
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hac
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, h₁₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hC₂)).1 (by rw [hτ₂]; exact hC₁)
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ =
      stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm F₃.edge := by
    have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
    rw [← Category.assoc, h, Category.assoc, hτ₀, F₂.δ_zero_yonedaEquiv_symm,
      F₃.δ_zero_yonedaEquiv_symm]
  have hbase : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ arrowEndpoint C 1 =
      SSet.yonedaEquiv.symm F₃.edge ≫ arrowEndpoint C 1 := by
    rw [Category.assoc, hτ, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, h₃₂, hedge]
  have key := isEquivalenceEdge_source_iff_of_isCartesianEdge hE hC₃ htgt hbase
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm v₀ := by
    rw [← Category.assoc, ← stdSimplex_δ_one_δ_two, Category.assoc, hτ₂,
      F₁.δ_one_yonedaEquiv_symm]
  have harr {x y : C _⦋0⦌} {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {e : Edge x y}
      (h : e.edge = (arrowVertexEdge v).edge) :
      IsEquivalenceEdge (arrowVertexEquiv C v) ↔ IsIso (homMk e) := by
    rw [arrowVertexEdge_edge_eq] at h
    exact ⟨fun h' ↦ isIso_homMk_of_edge_eq (SSet.Edge.mk' _) e h.symm h',
      fun h' ↦ isIso_homMk_of_edge_eq e _ h h'⟩
  rw [hsrc, F₃.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply, harr h₁₀,
    harr h₃₀] at key
  exact key

/-! ### Spaces -/

/-- Every morphism between final objects is an equivalence. -/
private theorem isIso_homMk_of_isFinal {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) (e : Edge x y) : IsIso (homMk e) := by
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  exact isIso_of_isTerminal tx ty _

/-- The sides of the square of `spaces` given by a commutative square of Kan complexes. -/
theorem isSquareWithSides_strictKanSquareNerve {P A B S : KanCat.{u}} (fst' : P ⟶ A) (snd' : P ⟶ B)
    (f : A ⟶ S) (g : B ⟶ S) (w : fst'.hom ≫ f.hom = snd'.hom ≫ g.hom) :
    letI := P.property; letI := A.property; letI := B.property; letI := S.property
    IsSquareWithSides (strictKanSquareNerve fst'.hom snd'.hom f.hom g.hom w)
      (spacesEdgeOfHom fst') (spacesEdgeOfHom snd') (spacesEdgeOfHom f) (spacesEdgeOfHom g) := by
  let := P.property; let := A.property; let := B.property; let := S.property
  have side {i j k l : Fin 2} (hik : i ≤ k) (hjl : j ≤ l)
      (t : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])
      (ht : SSet.yonedaEquiv t = squareTensorEdge i j k l hik hjl) {X Y : KanCat.{u}} (q : X ⟶ Y)
      (hq : (strictKanSquareNerve fst'.hom snd'.hom f.hom g.hom w).app (op ⦋1⦌)
        (squareTensorEdge i j k l hik hjl) = (spacesEdgeOfHom q).edge) :
      SSet.yonedaEquiv.symm (spacesEdgeOfHom q).edge =
        t ≫ strictKanSquareNerve fst'.hom snd'.hom f.hom g.hom w := by
    rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_comp, ht, hq]
  have edge {x y : SquarePoset.{u}} (φ : x ⟶ y) {X Y : KanCat.{u}} (q : X ⟶ Y)
      (hX : X = (strictKanDiagram (strictSquareDiagram fst'.hom snd'.hom f.hom g.hom w)
        (strictSquareDiagram_kanComplex fst'.hom snd'.hom f.hom g.hom w)).obj x)
      (hY : (strictKanDiagram (strictSquareDiagram fst'.hom snd'.hom f.hom g.hom w)
        (strictSquareDiagram_kanComplex fst'.hom snd'.hom f.hom g.hom w)).obj y = Y)
      (h : (strictKanDiagram (strictSquareDiagram fst'.hom snd'.hom f.hom g.hom w)
        (strictSquareDiagram_kanComplex fst'.hom snd'.hom f.hom g.hom w)).map φ =
          eqToHom hX.symm ≫ q ≫ eqToHom hY.symm) :
      (strictKanDiagramNerve (strictSquareDiagram fst'.hom snd'.hom f.hom g.hom w)
        (strictSquareDiagram_kanComplex fst'.hom snd'.hom f.hom g.hom w)).app (op ⦋1⦌)
          (ULift.up (ComposableArrows.mk₁ φ)) = (spacesEdgeOfHom q).edge := by
    refine Eq.trans ?_ (ordinaryToSimplicialNerve_app (op ⦋1⦌) _).symm
    exact congrArg (ordinaryChainSimplex (n := 1)) (ComposableArrows.ext₁ hX.symm hY h :
      ComposableArrows.mk₁ φ ⋙ strictKanDiagram _
        (strictSquareDiagram_kanComplex fst'.hom snd'.hom f.hom g.hom w) = ComposableArrows.mk₁ q)
  have hdeg (i : Fin 2) : SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i) :
      (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) = stdSimplex.edge 1 i i le_rfl := by
    apply stdSimplex.objEquiv.injective
    ext k
    fin_cases i <;> fin_cases k <;> rfl
  have hid : SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})) =
      stdSimplex.edge 1 0 1 (by decide) := by
    apply stdSimplex.objEquiv.injective
    ext k
    fin_cases k <;> rfl
  have kan {X Y : KanCat.{u}} {a b : X ⟶ Y} (h : a.hom = b.hom) :
      a = eqToHom rfl ≫ b ≫ eqToHom rfl := by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact ObjectProperty.hom_ext _ h
  let φ₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let φ₄ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  refine ⟨side (i := 0) (j := 0) (k := 1) (l := 0) (by decide) (by decide) _ ?_ fst' ?_,
    side (i := 0) (j := 0) (k := 0) (l := 1) (by decide) (by decide) _ ?_ snd' ?_,
    side (i := 1) (j := 0) (k := 1) (l := 1) (by decide) (by decide) _ ?_ f ?_,
    side (i := 0) (j := 1) (k := 1) (l := 1) (by decide) (by decide) _ ?_ g ?_⟩
  · exact Prod.ext hid (hdeg 0)
  · exact (strictKanSquareNerve_edge₁ _ _ _ _ w φ₁).trans
      (edge φ₁ fst' rfl rfl (kan (strictSquareDiagram_map₁ _ _ _ _ w φ₁)))
  · exact Prod.ext (hdeg 0) hid
  · exact (strictKanSquareNerve_edge₂ _ _ _ _ w φ₂).trans
      (edge φ₂ snd' rfl rfl (kan (strictSquareDiagram_map₂ _ _ _ _ w φ₂)))
  · exact Prod.ext (hdeg 1) hid
  · exact (strictKanSquareNerve_edge₃ _ _ _ _ w φ₃).trans
      (edge φ₃ f rfl rfl (kan (strictSquareDiagram_map₃ _ _ _ _ w φ₃)))
  · exact Prod.ext hid (hdeg 1)
  · exact (strictKanSquareNerve_edge₄ _ _ _ _ w φ₄).trans
      (edge φ₄ g rfl rfl (kan (strictSquareDiagram_map₄ _ _ _ _ w φ₄)))

/-- Kan fibrations are stable under base change. -/
private theorem fibration_of_isPullback {P A B S : SSet.{u}} {fst' : P ⟶ A} {snd' : P ⟶ B}
    {f : A ⟶ S} {g : B ⟶ S} (h : IsPullback fst' snd' f g) [HomotopicalAlgebra.Fibration f] :
    HomotopicalAlgebra.Fibration snd' :=
  (modelCategoryQuillen.fibration_iff _).2 (modelCategoryQuillen.J.rlp.of_isPullback h
    ((modelCategoryQuillen.fibration_iff f).1 inferInstance))

/-- The strict form of `isIso_homMk_of_contractible_fibres`. -/
private theorem isIso_homMk_spacesEdgeOfHom_of_contractible_fibres {B G : KanCat.{u}} (p : B ⟶ G)
    (h : ∀ y : G.obj _⦋0⦌, ∃ (x : spaces.{u} _⦋0⦌) (A : KanCat.{u}) (_ : IsFinal spaces.{u} x)
      (_ : IsFinal spaces.{u} (spaces.ofKan A)) (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
      (xa : Edge x (spaces.ofKan A)) (xb : Edge x (spaces.ofKan B)) (g : A ⟶ G),
        IsPullbackSquare s ∧
          IsSquareWithSides s xa xb (spacesEdgeOfHom g) (spacesEdgeOfHom p) ∧
            ∀ m, mapπ₀ g.hom m = π₀.mk y) : IsIso (homMk (spacesEdgeOfHom p)) := by
  have := B.property; have := G.property
  refine isIso_homMk_spacesEdgeOfHom p ((isTruncatedKanMap_neg_two_iff p.hom).1
    ((isTruncatedKanMap_iff_exists (-2) p.hom).2 ?_))
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty p.hom
  refine ⟨R, fun y ↦ ?_⟩
  have := R.kanComplex_obj
  obtain ⟨x, A, hx, hA, s, xa, xb, g, hs, hsides, hy⟩ := h y
  have := A.property
  -- A point of `A`, and the constant map at `y`, which is homotopic to `g`.
  obtain ⟨m, hm⟩ : ∃ m : A.obj _⦋0⦌, IsIso (homMk (spacesEdgeOfHom (pointHom m))) := by
    obtain ⟨e, h₁, h₀⟩ := hA.exists_hom (spaces.ofKan onePointSpace)
    let e' : Edge (spaces.ofKan onePointSpace) (spaces.ofKan A) := Edge.mk e h₁ h₀
    obtain ⟨g, hg⟩ : ∃ g : onePointSpace ⟶ A, e' = spacesEdgeOfHom g :=
      ⟨_, (spacesEdgeOfHom_spacesHom e').symm⟩
    have h := isIso_homMk_of_isFinal isFinal_onePointSpace hA e'
    rw [hg, eq_pointHom g] at h
    exact ⟨_, h⟩
  let k : A ⟶ G := ObjectProperty.homMk (SSet.const y)
  have hgk : homMk (spacesEdgeOfHom g) = homMk (spacesEdgeOfHom k) := by
    rw [← cancel_epi (homMk (spacesEdgeOfHom (pointHom m))), ← homMk_spacesEdgeOfHom_comp,
      ← homMk_spacesEdgeOfHom_comp]
    refine homMk_eq_of_π₀_mk_eq _ _ ?_
    rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom]
    let z : A.obj _⦋0⦌ := (pointHom m).hom.app (op ⦋0⦌) PUnit.unit
    change mapπ₀ g.hom (π₀.mk z) = π₀.mk (G.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y)
    rw [hy, SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  -- The strict pullback of the fibration `R.p` along the constant map at `y`.
  have hQ := IsPullback.of_hasPullback k.hom R.p
  have : (pullback k.hom R.p).KanComplex := kanComplex_of_isPullback hQ.flip
  let R' : KanCat.{u} := KanCat.of R.obj
  let i' : B ⟶ R' := ObjectProperty.homMk R.i
  let p' : R' ⟶ G := ObjectProperty.homMk R.p
  let q₁ : KanCat.of (pullback k.hom R.p) ⟶ A := ObjectProperty.homMk (pullback.fst k.hom R.p)
  let q₂ : KanCat.of (pullback k.hom R.p) ⟶ R' := ObjectProperty.homMk (pullback.snd k.hom R.p)
  have h₂ := isSquareWithSides_strictKanSquareNerve p i' (𝟙 G) p'
    ((Category.comp_id _).trans R.fac.symm)
  have h₃ := isSquareWithSides_strictKanSquareNerve q₁ q₂ k p' hQ.w
  have hq : IsIso (homMk (spacesEdgeOfHom q₁)) := by
    refine (hs.isIso_homMk_iff
      (isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ hQ) hsides h₂ h₃
      (isIso_homMk_spacesEdgeOfHom i' R.hasSimplicialHomotopyInverse) ?_ ?_).1
        (isIso_homMk_of_isFinal hx hA xa)
    · rw [homMk_spacesEdgeOfHom_id]
      infer_instance
    · rw [homMk_spacesEdgeOfHom_id, Category.comp_id, hgk]
  -- So the projection to `A` is a trivial fibration, and so is its fibre over `m`.
  have hq' : HasSimplicialHomotopyInverse (pullback.fst k.hom R.p) := by
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
    exact hq
  have := fibration_of_isPullback hQ.flip
  have hrlp := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hq')
  let F := pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ G.obj)
  let m' : (Δ[0] : SSet.{u}) ⟶ A.obj := SSet.const m
  have hF : IsPullback (pullback.lift (pullback.snd _ _ ≫ m') (pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition]; rfl) : F ⟶ pullback k.hom R.p)
        (pullback.snd _ _) (pullback.fst k.hom R.p) m' := by
    refine IsPullback.of_right (h₁₂ := pullback.snd k.hom R.p) (h₂₂ := k.hom) (v₁₃ := R.p) ?_
      (pullback.lift_fst _ _ _) hQ.flip
    rw [pullback.lift_snd]
    exact IsPullback.of_hasPullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ G.obj)
  have := fibration_of_isPullback
    (IsPullback.of_hasPullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ G.obj))
  have hw := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
    ((MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback hF hrlp)
  have hc : IsWeaklyContractible F := by
    unfold IsWeaklyContractible
    rwa [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from F) (pullback.snd _ _)]
  simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using hc

/-- **Maps of spaces with contractible fibres are equivalences.** Let `f : b ⟶ c` be a morphism of
`spaces`. Suppose that for every point `y` of `c` there is a pullback square with right side `f`,
whose left side is a morphism of contractible spaces `x ⟶ a`, and whose bottom side `a ⟶ c` picks
the component of `y`. Then `f` is an equivalence. -/
theorem isIso_homMk_of_contractible_fibres {b c : spaces.{u} _⦋0⦌} (f : Edge b c)
    (h : ∀ y : (spaces.vertexEquiv c).obj _⦋0⦌, ∃ (x a : spaces.{u} _⦋0⦌) (_ : IsFinal spaces.{u} x)
      (_ : IsFinal spaces.{u} a) (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) (xa : Edge x a)
      (xb : Edge x b) (ac : Edge a c), IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac f ∧
        ∀ m, mapπ₀ (spacesHom ac).hom m = π₀.mk y) : IsIso (homMk f) := by
  obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective b
  obtain ⟨G, rfl⟩ := spaces.vertexEquiv.symm.surjective c
  change Edge (spaces.ofKan B) (spaces.ofKan G) at f
  obtain ⟨p, rfl⟩ : ∃ p : B ⟶ G, f = spacesEdgeOfHom p := ⟨_, (spacesEdgeOfHom_spacesHom f).symm⟩
  refine isIso_homMk_spacesEdgeOfHom_of_contractible_fibres p fun y ↦ ?_
  obtain ⟨x, a, hx, ha, s, xa, xb, ac, hs, hsides, hy⟩ := h y
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective a
  change Edge (spaces.ofKan A) (spaces.ofKan G) at ac
  obtain ⟨g, rfl⟩ : ∃ g : A ⟶ G, ac = spacesEdgeOfHom g :=
    ⟨_, (spacesEdgeOfHom_spacesHom ac).symm⟩
  refine ⟨x, A, hx, ha, s, xa, xb, g, hs, hsides, fun m ↦ ?_⟩
  exact (congrArg (fun q : A ⟶ G ↦ mapπ₀ q.hom m) (spacesHom_spacesEdgeOfHom g)).symm.trans (hy m)

end

end HigherToposTheory
