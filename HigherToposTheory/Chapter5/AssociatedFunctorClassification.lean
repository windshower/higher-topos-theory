module

public import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Dependence on the endpoint comparisons, and the classification of correspondences

HTT Remark 5.2.1.2 (April 2017, printed p. 336,
[PDF p. 354](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=354)) and
HTT Remark 5.2.1.6 (printed p. 340,
[PDF p. 358](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358)).

An `IntervalCorrespondence C D` bundles the projection `p : M ⟶ Δ¹` with the two
specified comparisons `h₀ : C ⟶ p⁻¹{0}` and `h₁ : D ⟶ p⁻¹{1}`, so the relation
`IsAssociatedRight` already refers to the whole triple. Remark 5.2.1.2 is the
observation that this is necessary. If `h₀` is replaced by `a ≫ h₀`, then `g` is
associated to the new triple exactly when `g ≫ a` is associated to the old one. If
`h₁` is replaced by `t ≫ h₁` and `g` is associated to the old triple, then the functors
associated to the new triple are those homotopic to `t ≫ g`. For the two-point
discrete quasicategory and its swap, neither change keeps the homotopy class of the
associated functor.

For Remark 5.2.1.6, two Cartesian correspondences are identified when they are
linked by a finite zigzag of categorical equivalences of total spaces that lie over
`Δ¹` and commute with the specified inclusions of `C` and of `D`, i.e. by weak
equivalences of `(Set_Δ)_{C ⊔ D//Δ¹}`. By Proposition 5.2.1.3(2) such a zigzag
preserves the associated functors. By Proposition 5.2.1.3(3) two correspondences with
a common associated functor are joined by a single span, so zigzags and spans give
the same relation. Proposition 5.2.1.4 then shows that taking associated functors is a
well-defined bijection from these classes onto the isomorphism classes of objects
of `hFun(D, C)`, whose inverse sends a functor to its model correspondence.

All simplicial sets, including the total spaces, live in one universe `u`. The class
of correspondences is a quotient in `Type (u + 1)`, and the classification shows that
it is in bijection with a type in `Type u`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.IntervalCorrespondence

noncomputable section

variable {C D : SSet.{u}}

/-! ### Changing the endpoint comparisons -/

/-- The same projection and target comparison with another specified comparison to the
strict zero fiber. -/
@[expose]
def withSource (M : IntervalCorrespondence C D) {C' : SSet.{u}}
    (h₀ : C' ⟶ correspondenceFiber M.projection 0) (hh₀ : categoricalEquivalences h₀) :
    IntervalCorrespondence C' D where
  total := M.total
  projection := M.projection
  source := h₀
  target := M.target
  sourceEquivalence := hh₀
  targetEquivalence := M.targetEquivalence

/-- The same projection and source comparison with another specified comparison to the
strict one fiber. -/
@[expose]
def withTarget (M : IntervalCorrespondence C D) {D' : SSet.{u}}
    (h₁ : D' ⟶ correspondenceFiber M.projection 1) (hh₁ : categoricalEquivalences h₁) :
    IntervalCorrespondence C D' where
  total := M.total
  projection := M.projection
  source := M.source
  target := h₁
  sourceEquivalence := M.sourceEquivalence
  targetEquivalence := hh₁

/-- Composing the source comparison with a map `a` composes the associated functors
with `a`. -/
theorem isAssociatedRight_withSource_comp_iff (M : IntervalCorrespondence C D)
    {C' : SSet.{u}} (a : C' ⟶ C) (ha : categoricalEquivalences (a ≫ M.source)) (g : D ⟶ C') :
    (M.withSource (a ≫ M.source) ha).IsAssociatedRight g ↔ M.IsAssociatedRight (g ≫ a) := by
  have e : g ≫ (M.withSource (a ≫ M.source) ha).sourceInclusion =
      (g ≫ a) ≫ M.sourceInclusion := by
    simp only [withSource, sourceInclusion, Category.assoc]
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨⟨G.hom, G.over, G.atSource.trans e, G.atTarget⟩, hG⟩
  · rintro ⟨G, hG⟩
    exact ⟨⟨G.hom, G.over, G.atSource.trans e.symm, G.atTarget⟩, hG⟩

/-- Composing the target comparison with a map `t` precomposes an associated functor
with `t`. -/
theorem isAssociatedRight_withTarget_comp (M : IntervalCorrespondence C D) {D' : SSet.{u}}
    (t : D' ⟶ D) (ht : categoricalEquivalences (t ≫ M.target)) {g : D ⟶ C}
    (hg : M.IsAssociatedRight g) :
    (M.withTarget (t ≫ M.target) ht).IsAssociatedRight (t ≫ g) := by
  obtain ⟨G, hG⟩ := hg
  have hface (i : Fin 2) :
      intervalFace D' i ≫ (t ▷ (Δ[1] : SSet.{u})) = t ≫ intervalFace D i := by
    simp only [intervalFace, lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id,
      SSet.comp_const]
  refine ⟨⟨(t ▷ (Δ[1] : SSet.{u})) ≫ G.hom, ?_, ?_, ?_⟩, ?_⟩
  · change (t ▷ (Δ[1] : SSet.{u})) ≫ G.hom ≫ M.projection = _
    rw [G.over, whiskerRight_snd]
  · change intervalFace D' 0 ≫ (t ▷ (Δ[1] : SSet.{u})) ≫ G.hom = (t ≫ g) ≫ M.sourceInclusion
    rw [← Category.assoc, hface, Category.assoc, G.atSource, Category.assoc]
  · change intervalFace D' 1 ≫ (t ▷ (Δ[1] : SSet.{u})) ≫ G.hom =
      (t ≫ M.target) ≫ pullback.fst _ _
    rw [← Category.assoc, hface, Category.assoc, G.atTarget, Category.assoc]
  · intro y
    have hy : intervalEdge y ≫ (t ▷ (Δ[1] : SSet.{u})) = intervalEdge (t.app _ y) := by
      simp only [intervalEdge, lift_whiskerRight, SSet.const_comp]
    change IsCartesianEdge M.projection (intervalEdge y ≫ (t ▷ (Δ[1] : SSet.{u})) ≫ G.hom)
    rw [← Category.assoc, hy]
    exact hG (t.app _ y)

/-- After composing the target comparison with `t`, the associated functors are
exactly the functors homotopic to `t` followed by a functor associated to the
original triple. -/
theorem isAssociatedRight_withTarget_comp_iff [C.Quasicategory] (M : IntervalCorrespondence C D)
    (hp : IsCartesianFibration M.projection) {D' : SSet.{u}} (t : D' ⟶ D)
    (ht : categoricalEquivalences (t ≫ M.target)) {g : D ⟶ C} (hg : M.IsAssociatedRight g)
    (g' : D' ⟶ C) :
    (M.withTarget (t ≫ M.target) ht).IsAssociatedRight g' ↔ AreHomotopic g' (t ≫ g) :=
  (M.withTarget (t ≫ M.target) ht).isAssociatedRight_iff_areHomotopic hp
    (M.isAssociatedRight_withTarget_comp t ht hg)

/-! ### HTT Remark 5.2.1.2 -/

/-- The discrete category on two objects. -/
private abbrev TwoPoints : Type u := Discrete (ULift.{u} Bool)

/-- The nerve of the discrete category on two objects. -/
private abbrev pair : SSet.{u} := nerve TwoPoints.{u}

private def swapFunctor : TwoPoints.{u} ⥤ TwoPoints.{u} :=
  Discrete.functor fun b ↦ Discrete.mk (ULift.up (!b.down))

/-- The exchange of the two vertices. -/
private def swap : pair.{u} ⟶ pair.{u} := nerveMap swapFunctor

private theorem swap_swap : swap.{u} ≫ swap.{u} = 𝟙 _ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  change (x ⋙ swapFunctor) ⋙ swapFunctor = x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change Discrete.mk (ULift.up (!!(x.obj i).as.down)) = x.obj i
  rw [Bool.not_not]

private instance : IsIso swap.{u} := ⟨⟨swap, swap_swap, swap_swap⟩⟩

private def vertex (b : Bool) : pair.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (Discrete.mk (ULift.up b))

/-- The identity and the swap of the two-point discrete quasicategory are not
homotopic: a homotopy would supply an edge between the two distinct vertices. -/
private theorem not_areHomotopic_id_swap : ¬ AreHomotopic (𝟙 pair.{u}) swap := by
  intro h
  have : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  let v := vertex.{u} false
  let k : SSet.coherentIso.{u} ⟶ pair.{u} := lift (SSet.const v) (𝟙 _) ≫ H
  have hk (x : SSet.coherentIso.{u} _⦋0⦌) (f : pair.{u} ⟶ pair.{u})
      (hf : lift (𝟙 pair.{u}) (SSet.const x) ≫ H = f) : k.app (op ⦋0⦌) x = f.app (op ⦋0⦌) v := by
    have e : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}) ≫ k =
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ pair.{u}) ≫ f := by
      dsimp only [k]
      have hpt : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) ≫ lift (SSet.const v) (𝟙 _) =
          (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ lift (𝟙 pair.{u}) (SSet.const x) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← hf, ← Category.assoc, ← Category.assoc, hpt]
    have e' := congrArg SSet.yonedaEquiv e
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at e'
  let edge := k.app (op ⦋1⦌) SSet.coherentIso.hom.edge
  have hsrc : pair.{u}.δ 1 edge = v :=
    (SSet.coherentIso.hom.map k).src_eq.trans ((hk _ _ h₀).trans rfl)
  have htgt : pair.{u}.δ 0 edge = swap.app (op ⦋0⦌) v :=
    (SSet.coherentIso.hom.map k).tgt_eq.trans (hk _ _ h₁)
  have hobj : (edge.obj 0).as = (edge.obj 1).as :=
    Discrete.eq_of_hom (edge.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  have h0 : (edge.obj 0).as = ULift.up false := congrArg (fun z : pair.{u} _⦋0⦌ ↦ (z.obj 0).as) hsrc
  have h1 : (edge.obj 1).as = ULift.up true := congrArg (fun z : pair.{u} _⦋0⦌ ↦ (z.obj 0).as) htgt
  rw [h0, h1] at hobj
  exact absurd (congrArg ULift.down hobj) (by decide)

/-- **HTT Remark 5.2.1.2.** Being associated is a property of the triple
`(p, h₀, h₁)` and not of the Cartesian fibration `p` alone. There is a Cartesian
interval correspondence between quasicategories together with another comparison
`h₀'` to the strict zero fiber and another comparison `h₁'` to the strict one fiber
such that each of the triples `(p, h₀, h₁)`, `(p, h₀', h₁)` and `(p, h₀, h₁')` has an
associated functor, and no functor associated to the first triple is homotopic to a
functor associated to either of the other two. -/
theorem exists_isAssociatedRight_depends_on_endpoints :
    ∃ (C D : SSet.{u}) (M : IntervalCorrespondence C D)
      (h₀' : C ⟶ correspondenceFiber M.projection 0) (hh₀' : categoricalEquivalences h₀')
      (h₁' : D ⟶ correspondenceFiber M.projection 1) (hh₁' : categoricalEquivalences h₁'),
      C.Quasicategory ∧ D.Quasicategory ∧ IsCartesianFibration M.projection ∧
      (∃ g, M.IsAssociatedRight g) ∧ (∃ g, (M.withSource h₀' hh₀').IsAssociatedRight g) ∧
      (∃ g, (M.withTarget h₁' hh₁').IsAssociatedRight g) ∧
      ∀ g g' : D ⟶ C, M.IsAssociatedRight g →
        ((M.withSource h₀' hh₀').IsAssociatedRight g' ∨
          (M.withTarget h₁' hh₁').IsAssociatedRight g') →
        ¬ AreHomotopic g g' := by
  let M := CartesianIntervalCorrespondence.correspondence (𝟙 pair.{u})
  have hM : IsCartesianFibration M.projection :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence _
  have hid : M.IsAssociatedRight (𝟙 _) := CartesianIntervalCorrespondence.isAssociatedRight _
  have hh₀ : categoricalEquivalences (swap ≫ M.source) := categoricalEquivalences.of_isIso _
  have hh₁ : categoricalEquivalences (swap ≫ M.target) := categoricalEquivalences.of_isIso _
  have hSource (g' : pair.{u} ⟶ pair.{u}) :
      (M.withSource (swap ≫ M.source) hh₀).IsAssociatedRight g' ↔ AreHomotopic (g' ≫ swap) (𝟙 _) :=
    (M.isAssociatedRight_withSource_comp_iff swap hh₀ g').trans
      (M.isAssociatedRight_iff_areHomotopic hM hid)
  have hTarget (g' : pair.{u} ⟶ pair.{u}) :
      (M.withTarget (swap ≫ M.target) hh₁).IsAssociatedRight g' ↔ AreHomotopic g' swap := by
    rw [M.isAssociatedRight_withTarget_comp_iff hM swap hh₁ hid, Category.comp_id]
  refine ⟨pair, pair, M, swap ≫ M.source, hh₀, swap ≫ M.target, hh₁, inferInstance, inferInstance,
    hM, ⟨_, hid⟩, ⟨swap, (hSource swap).2 (by rw [swap_swap]; exact .refl _)⟩,
    ⟨swap, (hTarget swap).2 (.refl _)⟩, ?_⟩
  intro g g' hg hg' hgg'
  have hg1 : AreHomotopic g' (𝟙 _) :=
    hgg'.symm.trans ((M.isAssociatedRight_iff_areHomotopic hM hid).1 hg)
  rcases hg' with hg' | hg'
  · have e := (hg1.comp_right swap).symm.trans ((hSource g').1 hg')
    rw [Category.id_comp] at e
    exact not_areHomotopic_id_swap e.symm
  · exact not_areHomotopic_id_swap (hg1.symm.trans ((hTarget g').1 hg'))

/-! ### HTT Remark 5.2.1.6 -/

/-- A categorical equivalence of total spaces over `Δ¹` which commutes with the
specified inclusions of both endpoint quasicategories, that is, a morphism of
`(Set_Δ)_{C ⊔ D//Δ¹}` whose underlying map is a categorical equivalence, as in HTT
Proposition 5.2.1.3. -/
@[expose]
def HasEquivalenceTo (M₀ M₁ : IntervalCorrespondence C D) : Prop :=
  ∃ s : M₀.total ⟶ M₁.total, categoricalEquivalences s ∧ s ≫ M₁.projection = M₀.projection ∧
    M₀.sourceInclusion ≫ s = M₁.sourceInclusion ∧ M₀.targetInclusion ≫ s = M₁.targetInclusion

/-- HTT Proposition 5.2.1.3(2) in the language of `HasEquivalenceTo`. -/
theorem HasEquivalenceTo.isAssociatedRight_iff {M₀ M₁ : IntervalCorrespondence C D}
    (h : M₀.HasEquivalenceTo M₁) (h₀ : IsCartesianFibration M₀.projection)
    (h₁ : IsCartesianFibration M₁.projection) (g : D ⟶ C) :
    M₀.IsAssociatedRight g ↔ M₁.IsAssociatedRight g := by
  obtain ⟨s, hs, w, hs₀, hs₁⟩ := h
  exact CartesianIntervalCorrespondence.isAssociatedRight_iff_of_equivalence M₀ M₁ s g w hs₀ hs₁
    hs h₀ h₁

/-- Interval correspondences from `C` to `D` whose projection is a Cartesian
fibration. -/
abbrev Cartesian (C D : SSet.{u}) : Type (u + 1) :=
  {M : IntervalCorrespondence C D // IsCartesianFibration M.projection}

/-- Two Cartesian correspondences are equivalent if a finite zigzag of
`HasEquivalenceTo` through Cartesian correspondences joins them. -/
@[expose]
def Cartesian.Equivalent (M₀ M₁ : Cartesian C D) : Prop :=
  Relation.EqvGen (fun A B : Cartesian C D ↦ A.1.HasEquivalenceTo B.1) M₀ M₁

/-- The equivalence relation of HTT Remark 5.2.1.6 on Cartesian correspondences. -/
@[expose]
def Cartesian.setoid (C D : SSet.{u}) : Setoid (Cartesian C D) :=
  Relation.EqvGen.setoid fun A B : Cartesian C D ↦ A.1.HasEquivalenceTo B.1

/-- Equivalent Cartesian correspondences have the same associated functors. -/
theorem Cartesian.Equivalent.isAssociatedRight_eq {M₀ M₁ : Cartesian C D}
    (h : Cartesian.Equivalent M₀ M₁) : M₀.1.IsAssociatedRight = M₁.1.IsAssociatedRight := by
  induction h with
  | rel A B hAB => exact funext fun g ↦ propext (hAB.isAssociatedRight_iff A.2 B.2 g)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two Cartesian correspondences joined by a span of equivalences are equivalent. -/
theorem Cartesian.equivalent_of_span {M₀ M₁ : Cartesian C D} (M : Cartesian C D)
    (h₀ : M.1.HasEquivalenceTo M₀.1) (h₁ : M.1.HasEquivalenceTo M₁.1) :
    Cartesian.Equivalent M₀ M₁ :=
  Relation.EqvGen.trans _ M _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h₀))
    (Relation.EqvGen.rel _ _ h₁)

private theorem Cartesian.exists_span_of_isAssociatedRight [C.Quasicategory] [D.Quasicategory]
    {M₀ M₁ : Cartesian C D} {g : D ⟶ C} (hg₀ : M₀.1.IsAssociatedRight g)
    (hg₁ : M₁.1.IsAssociatedRight g) :
    ∃ M : Cartesian C D, M.1.HasEquivalenceTo M₀.1 ∧ M.1.HasEquivalenceTo M₁.1 := by
  obtain ⟨M, s₀, s₁, hM, -, hs₀, hs₁, w₀, w₁, a₀, a₁, b₀, b₁⟩ :=
    CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence M₀.1 M₁.1 g
      M₀.2 M₁.2 hg₀ hg₁
  have e₀ : M.HasEquivalenceTo M₀.1 := ⟨s₀, hs₀, w₀, a₀, b₀⟩
  have e₁ : M.HasEquivalenceTo M₁.1 := ⟨s₁, hs₁, w₁, a₁, b₁⟩
  exact ⟨⟨M, hM⟩, e₀, e₁⟩

/-- Two Cartesian correspondences are equivalent exactly when some functor is
associated to both. -/
theorem Cartesian.equivalent_iff_exists_isAssociatedRight [C.Quasicategory] [D.Quasicategory]
    {M₀ M₁ : Cartesian C D} :
    Cartesian.Equivalent M₀ M₁ ↔
      ∃ g : D ⟶ C, M₀.1.IsAssociatedRight g ∧ M₁.1.IsAssociatedRight g := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := M₀.1.exists_isAssociatedRight M₀.2
    refine ⟨g, hg, ?_⟩
    rw [← h.isAssociatedRight_eq]
    exact hg
  · rintro ⟨g, hg₀, hg₁⟩
    obtain ⟨M, h₀, h₁⟩ := Cartesian.exists_span_of_isAssociatedRight hg₀ hg₁
    exact Cartesian.equivalent_of_span M h₀ h₁

/-- A zigzag of equivalences between Cartesian correspondences can be replaced by a
single span, as in HTT Proposition 5.2.1.3(3). -/
theorem Cartesian.equivalent_iff_exists_span [C.Quasicategory] [D.Quasicategory]
    {M₀ M₁ : Cartesian C D} :
    Cartesian.Equivalent M₀ M₁ ↔
      ∃ M : Cartesian C D, M.1.HasEquivalenceTo M₀.1 ∧ M.1.HasEquivalenceTo M₁.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨M, h₀, h₁⟩ ↦ Cartesian.equivalent_of_span M h₀ h₁⟩
  obtain ⟨g, hg₀, hg₁⟩ := Cartesian.equivalent_iff_exists_isAssociatedRight.1 h
  exact Cartesian.exists_span_of_isAssociatedRight hg₀ hg₁

/-- Given associated functors, two Cartesian correspondences are equivalent exactly
when these functors are homotopic. -/
theorem Cartesian.equivalent_iff_areHomotopic [C.Quasicategory] [D.Quasicategory]
    {M₀ M₁ : Cartesian C D} {g₀ g₁ : D ⟶ C} (hg₀ : M₀.1.IsAssociatedRight g₀)
    (hg₁ : M₁.1.IsAssociatedRight g₁) : Cartesian.Equivalent M₀ M₁ ↔ AreHomotopic g₀ g₁ := by
  rw [Cartesian.equivalent_iff_exists_isAssociatedRight]
  constructor
  · rintro ⟨g, h₀, h₁⟩
    exact ((M₀.1.isAssociatedRight_iff_areHomotopic M₀.2 h₀).1 hg₀).trans
      ((M₁.1.isAssociatedRight_iff_areHomotopic M₁.2 h₁).1 hg₁).symm
  · intro h
    exact ⟨g₁, (M₀.1.isAssociatedRight_iff_areHomotopic M₀.2 hg₀).2 h.symm, hg₁⟩

/-- The isomorphism class in `hFun(D, C)` of the functors associated to a class of
Cartesian correspondences. -/
def Cartesian.functorClass (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    Quotient (Cartesian.setoid C D) →
      (hoFunctor ⋙ isomorphismClasses).obj ((ihom D).obj C) :=
  Quotient.lift (fun M : Cartesian C D ↦
      SSet.functionSpaceIsoClass (M.1.exists_isAssociatedRight M.2).choose) fun M₀ M₁ h ↦
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      ((Cartesian.equivalent_iff_areHomotopic (M₀.1.exists_isAssociatedRight M₀.2).choose_spec
        (M₁.1.exists_isAssociatedRight M₁.2).choose_spec).1 h)

/-- The class of a Cartesian correspondence goes to the class of a functor exactly when
the functor is associated to it. -/
theorem Cartesian.functorClass_mk_eq_iff [C.Quasicategory] [D.Quasicategory]
    (M : Cartesian C D) (g : D ⟶ C) :
    Cartesian.functorClass C D (Quotient.mk _ M) = SSet.functionSpaceIsoClass g ↔
      M.1.IsAssociatedRight g := by
  change SSet.functionSpaceIsoClass (M.1.exists_isAssociatedRight M.2).choose = _ ↔ _
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq,
    M.1.isAssociatedRight_iff_areHomotopic M.2 (M.1.exists_isAssociatedRight M.2).choose_spec]
  exact ⟨AreHomotopic.symm, AreHomotopic.symm⟩

/-- Taking associated functors is a bijection from classes of Cartesian
correspondences onto isomorphism classes of objects of `hFun(D, C)`. -/
theorem Cartesian.functorClass_bijective (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    Function.Bijective (Cartesian.functorClass C D) := by
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · induction x using Quotient.inductionOn with | h M₀ => ?_
    induction y using Quotient.inductionOn with | h M₁ => ?_
    have hg₀ := (M₀.1.exists_isAssociatedRight M₀.2).choose_spec
    have hg₁ := (M₁.1.exists_isAssociatedRight M₁.2).choose_spec
    exact Quotient.sound ((Cartesian.equivalent_iff_areHomotopic hg₀ hg₁).2
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hxy))
  · obtain ⟨g, rfl⟩ := SSet.functionSpaceIsoClass_surjective D C z
    exact ⟨Quotient.mk _ ⟨CartesianIntervalCorrespondence.correspondence g,
        CartesianIntervalCorrespondence.isCartesianFibration_correspondence g⟩,
      (Cartesian.functorClass_mk_eq_iff _ g).2
        (CartesianIntervalCorrespondence.isAssociatedRight g)⟩

/-- The bijection of HTT Remark 5.2.1.6, from classes of Cartesian correspondences to
isomorphism classes of objects of `hFun(D, C)`. -/
def Cartesian.classEquiv (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    Quotient (Cartesian.setoid C D) ≃
      (hoFunctor ⋙ isomorphismClasses).obj ((ihom D).obj C) :=
  Equiv.ofBijective _ (Cartesian.functorClass_bijective C D)

/-- The inverse of the bijection sends the class of a functor to the class of its
model correspondence from HTT Proposition 5.2.1.3(1). -/
theorem Cartesian.classEquiv_symm_functionSpaceIsoClass [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) :
    (Cartesian.classEquiv C D).symm (SSet.functionSpaceIsoClass g) =
      Quotient.mk _ ⟨CartesianIntervalCorrespondence.correspondence g,
        CartesianIntervalCorrespondence.isCartesianFibration_correspondence g⟩ := by
  rw [Equiv.symm_apply_eq]
  exact ((Cartesian.functorClass_mk_eq_iff _ g).2
    (CartesianIntervalCorrespondence.isAssociatedRight g)).symm

/-- **HTT Remark 5.2.1.6.** For quasicategories `C` and `D`, association is the graph of
a bijection between isomorphism classes of functors `D ⟶ C` in `hFun(D, C)` and the
classes of Cartesian correspondences under `Cartesian.setoid`: the equivalence
relation generated by categorical equivalences over `Δ¹` that commute with both
specified endpoint inclusions. -/
theorem exists_functorClassEquiv [C.Quasicategory] [D.Quasicategory] :
    ∃ e : (hoFunctor ⋙ isomorphismClasses).obj ((ihom D).obj C) ≃
        Quotient (Cartesian.setoid C D),
      ∀ (g : D ⟶ C) (M : Cartesian C D),
        e (SSet.functionSpaceIsoClass g) = Quotient.mk _ M ↔ M.1.IsAssociatedRight g :=
  ⟨(Cartesian.classEquiv C D).symm, fun g M ↦ by
    rw [Equiv.symm_apply_eq, eq_comm]
    exact Cartesian.functorClass_mk_eq_iff M g⟩

end

end HigherToposTheory.IntervalCorrespondence
