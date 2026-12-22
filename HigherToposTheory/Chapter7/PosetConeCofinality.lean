module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter7.CoherentSpaceSheaves

import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Limits and colimits over subsets of a partially ordered set

Let `P` be a partially ordered set, `u` an element, `Q` a set of elements and `F : N(Pᵒᵖ) ⟶ C` a
diagram in a quasicategory. The cone `posetCone Q u ≫ F` compares `F(u)` with the limit of `F` over
the elements `v ≤ u` in `Q`. Here we introduce the dual notion: `posetCocone Q u ≫ F` compares
`F(u)` with the colimit of `F` over the elements `v ≥ u` in `Q`. For both we prove a criterion
which changes the indexing set, along a monotone map `f : P →o P'`.

- For limits, let `f` map the elements of `Q` below `u` to `Q'`, and suppose that for every
  `b ≤ f u` in `Q'` the set of all `a ≤ u` in `Q` with `b ≤ f a` is nonempty and directed, upwards
  or downwards. Then `F(f u)` is the limit of `F` over the elements of `Q'` below `f u` if and only
  if it is the limit of `F ∘ f` over the elements of `Q` below `u`.
- For colimits, all inequalities are reversed.

Both follow from Quillen's Theorem A
([HTT Theorem 4.1.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=254)): the nerve
of a nonempty directed set is weakly contractible, and so is that of its opposite. This is how
[HTT Theorem 7.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=789) compares limits and
colimits over compact and over open subsets of a space.

## Main definitions and results

- `posetCocone Q u`: the cocone over the elements of `Q` above `u`.
- `isColimitDiagram_inducedCommaCone_iff_posetCocone`: the comparison with the cocones that define
  pointwise left Kan extensions, and `isPointwiseLeftKan_posetObjProp_iff`.
- `isLimitDiagram_posetCone_comp_iff` and `isColimitDiagram_posetCocone_comp_iff`: the two criteria.
- `isLimitDiagram_posetCone_iff_of_subset` and `isColimitDiagram_posetCocone_iff_of_subset`: the
  special case of two subsets of the same partially ordered set.
- `isLimitDiagram_posetCone_comp_iff_of_embedding` and
  `isColimitDiagram_posetCocone_comp_iff_of_embedding`: the special case of an order embedding.
- `isLimitDiagram_posetCone_congr` and `isColimitDiagram_posetCocone_congr`: only the elements of
  `Q` below, respectively above, `u` matter.
- `small_nerve_op`: the size of the diagrams.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
  (IsFinal nerveJoinIso nerveJoinIso_inl nerveJoinIso_inr)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Cofinality for directed fibres -/

/-- A functor `G` between thin categories is cofinal if for every object `d` the objects `a` that
receive a morphism `d ⟶ G a` form a nonempty set which is directed upwards or downwards. -/
private theorem isCofinal_nerveMap_of_directed {J J' : Type u} [SmallCategory J] [SmallCategory J']
    [Quiver.IsThin J] [Quiver.IsThin J'] (G : J ⥤ J')
    (hne : ∀ d, ∃ a, Nonempty (d ⟶ G.obj a))
    (hdir : ∀ d,
      (∀ a₁ a₂, Nonempty (d ⟶ G.obj a₁) → Nonempty (d ⟶ G.obj a₂) →
        ∃ a, Nonempty (d ⟶ G.obj a) ∧ Nonempty (a₁ ⟶ a) ∧ Nonempty (a₂ ⟶ a)) ∨
      (∀ a₁ a₂, Nonempty (d ⟶ G.obj a₁) → Nonempty (d ⟶ G.obj a₂) →
        ∃ a, Nonempty (d ⟶ G.obj a) ∧ Nonempty (a ⟶ a₁) ∧ Nonempty (a ⟶ a₂))) :
    IsCofinal (nerveMap G) := by
  refine (isCofinal_nerveMap_iff G).2 fun d ↦ ?_
  have hthin {s t : StructuredArrow d G} (f g : s ⟶ t) : f = g :=
    StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
  have hom {s t : StructuredArrow d G} (f : s.right ⟶ t.right) : s ⟶ t :=
    StructuredArrow.homMk f (Subsingleton.elim _ _)
  have : Nonempty (StructuredArrow d G) :=
    (hne d).elim fun _ ⟨f⟩ ↦ ⟨StructuredArrow.mk f⟩
  rcases hdir d with h | h
  · have : CategoryTheory.IsFiltered (StructuredArrow d G) :=
      { cocone_objs s t := by
          obtain ⟨a, ⟨f⟩, ⟨g₁⟩, ⟨g₂⟩⟩ := h s.right t.right ⟨s.hom⟩ ⟨t.hom⟩
          exact ⟨StructuredArrow.mk f, hom g₁, hom g₂, trivial⟩
        cocone_maps _ t f g := ⟨t, 𝟙 t, by rw [hthin f g]⟩ }
    exact isWeaklyContractible_nerve_of_isFiltered
  · have : IsCofiltered (StructuredArrow d G) :=
      { cone_objs s t := by
          obtain ⟨a, ⟨f⟩, ⟨g₁⟩, ⟨g₂⟩⟩ := h s.right t.right ⟨s.hom⟩ ⟨t.hom⟩
          exact ⟨StructuredArrow.mk f, hom g₁, hom g₂, trivial⟩
        cone_maps s _ f g := ⟨s, 𝟙 s, by rw [hthin f g]⟩ }
    exact (isWeaklyContractible_nerve_op_iff _).1 isWeaklyContractible_nerve_of_isFiltered

section Cofinal

variable {A B : Type u} [PartialOrder A] [PartialOrder B] {g : A → B} (hg : Monotone g)

include hg

/-- The map `N(Aᵒᵖ) ⟶ N(Bᵒᵖ)` given by a monotone map `g` is cofinal, so that colimits over `Bᵒᵖ`
can be computed over `Aᵒᵖ`, if for every `b` the set of all `a` with `g a ≤ b` is nonempty and
directed upwards or downwards. -/
theorem isCofinal_nerveMap_op_of_directedOn
    (h : ∀ b, {a | g a ≤ b}.Nonempty ∧
      (DirectedOn (· ≤ ·) {a | g a ≤ b} ∨ DirectedOn (· ≥ ·) {a | g a ≤ b})) :
    IsCofinal (nerveMap hg.functor.op) := by
  refine isCofinal_nerveMap_of_directed _ (fun d ↦ ?_) fun d ↦ ?_
  · obtain ⟨a, ha⟩ := (h d.unop).1
    exact ⟨op a, ⟨(homOfLE ha : g a ⟶ d.unop).op⟩⟩
  · rcases (h d.unop).2 with h' | h'
    · refine .inr fun a₁ a₂ ⟨f₁⟩ ⟨f₂⟩ ↦ ?_
      obtain ⟨a, ha, h₁, h₂⟩ := h' a₁.unop (leOfHom f₁.unop) a₂.unop (leOfHom f₂.unop)
      exact ⟨op a, ⟨(homOfLE ha : g a ⟶ d.unop).op⟩, ⟨(homOfLE h₁).op⟩, ⟨(homOfLE h₂).op⟩⟩
    · refine .inl fun a₁ a₂ ⟨f₁⟩ ⟨f₂⟩ ↦ ?_
      obtain ⟨a, ha, h₁, h₂⟩ := h' a₁.unop (leOfHom f₁.unop) a₂.unop (leOfHom f₂.unop)
      exact ⟨op a, ⟨(homOfLE ha : g a ⟶ d.unop).op⟩, ⟨(homOfLE h₁).op⟩, ⟨(homOfLE h₂).op⟩⟩

/-- The map `N(Aᵒᵖ) ⟶ N(Bᵒᵖ)` given by a monotone map `g` has a cofinal opposite, so that limits
over `Bᵒᵖ` can be computed over `Aᵒᵖ`, if for every `b` the set of all `a` with `b ≤ g a` is
nonempty and directed upwards or downwards. -/
theorem isCofinal_op_nerveMap_op_of_directedOn
    (h : ∀ b, {a | b ≤ g a}.Nonempty ∧
      (DirectedOn (· ≤ ·) {a | b ≤ g a} ∨ DirectedOn (· ≥ ·) {a | b ≤ g a})) :
    IsCofinal (SSet.opFunctor.map (nerveMap hg.functor.op)) := by
  refine isCofinal_op_nerveMap_of_isCofinal_op _
    (isCofinal_nerveMap_of_directed _ (fun d ↦ ?_) fun d ↦ ?_)
  · obtain ⟨a, ha⟩ := (h d.unop.unop).1
    exact ⟨op (op a), ⟨(homOfLE ha : d.unop.unop ⟶ g a).op.op⟩⟩
  · rcases (h d.unop.unop).2 with h' | h'
    · refine .inl fun a₁ a₂ ⟨f₁⟩ ⟨f₂⟩ ↦ ?_
      obtain ⟨a, ha, h₁, h₂⟩ :=
        h' a₁.unop.unop (leOfHom f₁.unop.unop) a₂.unop.unop (leOfHom f₂.unop.unop)
      exact ⟨op (op a), ⟨(homOfLE ha : d.unop.unop ⟶ g a).op.op⟩, ⟨(homOfLE h₁).op.op⟩,
        ⟨(homOfLE h₂).op.op⟩⟩
    · refine .inr fun a₁ a₂ ⟨f₁⟩ ⟨f₂⟩ ↦ ?_
      obtain ⟨a, ha, h₁, h₂⟩ :=
        h' a₁.unop.unop (leOfHom f₁.unop.unop) a₂.unop.unop (leOfHom f₂.unop.unop)
      exact ⟨op (op a), ⟨(homOfLE ha : d.unop.unop ⟶ g a).op.op⟩, ⟨(homOfLE h₁).op.op⟩,
        ⟨(homOfLE h₂).op.op⟩⟩

end Cofinal

variable {P P' : Type u} [PartialOrder P] [PartialOrder P']

/-- The nerve of the opposite of a small partially ordered set is small in each degree. -/
theorem small_nerve_op [Small.{v} P] : FunctorToTypes.Small.{v} (nerve Pᵒᵖ) := fun d ↦ by
  change Small.{v} (ComposableArrows Pᵒᵖ d.unop.len)
  refine small_of_injective (f := fun x (i : Fin (d.unop.len + 1)) ↦ (x.obj i).unop) fun a b h ↦ ?_
  exact CategoryTheory.Functor.ext (fun i ↦ unop_injective (congrFun h i))
    fun _ _ _ ↦ Subsingleton.elim _ _

/-! ### Limits -/

/-- **Changing the index set of a limit along a monotone map.** Let `f : P →o P'` be monotone, `F`
a diagram on `P'ᵒᵖ` and `u` an element of `P`. Suppose that `f` maps the elements `a ≤ u` of `Q`
to `Q'`, and that for every `b ≤ f u` in `Q'` the set of all `a ≤ u` in `Q` with `b ≤ f a` is
nonempty and directed upwards or downwards. Then `F(f u)` is the limit of `F ∘ f` over the elements
of `Q` below `u` if and only if it is the limit of `F` over the elements of `Q'` below `f u`. -/
theorem isLimitDiagram_posetCone_comp_iff (f : P →o P') {C : SSet.{u}} [C.Quasicategory]
    (F : nerve P'ᵒᵖ ⟶ C) {Q : P → Prop} {Q' : P' → Prop} {u : P}
    (hmap : ∀ a ≤ u, Q a → Q' (f a))
    (hfib : ∀ b ≤ f u, Q' b → {a | a ≤ u ∧ Q a ∧ b ≤ f a}.Nonempty ∧
      (DirectedOn (· ≤ ·) {a | a ≤ u ∧ Q a ∧ b ≤ f a} ∨
        DirectedOn (· ≥ ·) {a | a ≤ u ∧ Q a ∧ b ≤ f a})) :
    IsLimitDiagram (posetCone Q u ≫ nerveMap f.monotone.functor.op ≫ F) ↔
      IsLimitDiagram (posetCone Q' (f u) ≫ F) := by
  let g : posetSubBelow Q u → posetSubBelow Q' (f u) :=
    fun a ↦ ⟨f a.1, f.monotone a.2.1, hmap a.1 a.2.1 a.2.2⟩
  have hg : Monotone g := fun _ _ h ↦ f.monotone h
  have hcof : IsCofinal (SSet.opFunctor.map (nerveMap hg.functor.op)) := by
    refine isCofinal_op_nerveMap_op_of_directedOn hg fun b ↦ ?_
    obtain ⟨⟨a, ha, hQ, hb⟩, hdir⟩ := hfib b.1 b.2.1 b.2.2
    refine ⟨⟨⟨a, ha, hQ⟩, hb⟩, hdir.imp (fun h x hx y hy ↦ ?_) fun h x hx y hy ↦ ?_⟩ <;>
    · obtain ⟨z, ⟨hz, hQz, hbz⟩, h₁, h₂⟩ := h x.1 ⟨x.2.1, x.2.2, hx⟩ y.1 ⟨y.2.1, y.2.2, hy⟩
      exact ⟨⟨z, hz, hQz⟩, hbz, h₁, h₂⟩
  have hc : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap hg.functor.op) ≫
      posetCone Q' (f u) = posetCone Q u ≫ nerveMap f.monotone.functor.op := by
    apply nerve_join_hom_ext
    · intro y
      rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, posetCone_inl_assoc,
        SSet.const_comp]
      exact congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) y)
        (ComposableArrows.ext₀ rfl)
    · intro y
      rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, posetCone_inr_assoc]
      exact ComposableArrows.ext₀ rfl
  rw [← Category.assoc, ← hc, Category.assoc]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal hcof (posetCone Q' (f u) ≫ F)).symm

/-- **Changing the index set of a limit.** Let `Q₀` and `Q₁` be sets of elements of `P` such that
`Q₀` is contained in `Q₁` below `u`. Suppose that for every `b ≤ u` in `Q₁` the set of all `a` in
`Q₀` with `b ≤ a ≤ u` is nonempty and directed upwards or downwards. Then `F(u)` is the limit of
`F` over the elements of `Q₀` below `u` if and only if it is the limit over those of `Q₁`. -/
theorem isLimitDiagram_posetCone_iff_of_subset {C : SSet.{u}} [C.Quasicategory]
    (F : nerve Pᵒᵖ ⟶ C) {Q₀ Q₁ : P → Prop} {u : P} (hQ : ∀ a ≤ u, Q₀ a → Q₁ a)
    (hfib : ∀ b ≤ u, Q₁ b → {a | a ≤ u ∧ Q₀ a ∧ b ≤ a}.Nonempty ∧
      (DirectedOn (· ≤ ·) {a | a ≤ u ∧ Q₀ a ∧ b ≤ a} ∨
        DirectedOn (· ≥ ·) {a | a ≤ u ∧ Q₀ a ∧ b ≤ a})) :
    IsLimitDiagram (posetCone Q₀ u ≫ F) ↔ IsLimitDiagram (posetCone Q₁ u ≫ F) :=
  isLimitDiagram_posetCone_comp_iff OrderHom.id F hQ hfib

/-- **Limits over a partially ordered subset.** Let `f : P →o P'` be an order embedding. Suppose
that below `f u` all elements of `Q'` lie in the image of `f`, and that they correspond to the
elements of `Q` below `u`. Then the limit criteria for `Q` at `u` and for `Q'` at `f u` agree. -/
theorem isLimitDiagram_posetCone_comp_iff_of_embedding (f : P →o P')
    (hf : ∀ {a b}, f a ≤ f b → a ≤ b) {C : SSet.{u}} [C.Quasicategory] (F : nerve P'ᵒᵖ ⟶ C)
    {Q : P → Prop} {Q' : P' → Prop} {u : P} (hQ : ∀ a ≤ u, (Q a ↔ Q' (f a)))
    (hsurj : ∀ b ≤ f u, Q' b → ∃ a, f a = b) :
    IsLimitDiagram (posetCone Q u ≫ nerveMap f.monotone.functor.op ≫ F) ↔
      IsLimitDiagram (posetCone Q' (f u) ≫ F) := by
  refine isLimitDiagram_posetCone_comp_iff f F (fun a ha ↦ (hQ a ha).1) fun b hb hb' ↦ ?_
  obtain ⟨a, rfl⟩ := hsurj b hb hb'
  exact ⟨⟨a, hf hb, (hQ a (hf hb)).2 hb', le_rfl⟩, .inr fun x hx y hy ↦
    ⟨a, ⟨hf hb, (hQ a (hf hb)).2 hb', le_rfl⟩, hf hx.2.2, hf hy.2.2⟩⟩

/-- The cone `posetCone Q u ≫ F` depends only on the elements of `Q` below `u`. -/
theorem isLimitDiagram_posetCone_congr {C : SSet.{u}} [C.Quasicategory] {Q Q' : P → Prop} {u : P}
    (h : ∀ v ≤ u, (Q v ↔ Q' v)) (F : nerve Pᵒᵖ ⟶ C) :
    IsLimitDiagram (posetCone Q u ≫ F) ↔ IsLimitDiagram (posetCone Q' u ≫ F) :=
  isLimitDiagram_posetCone_comp_iff_of_embedding OrderHom.id id F h fun b _ _ ↦ ⟨b, rfl⟩

/-- If `u` itself lies in `Q`, then `F(u)` is the limit of `F` over the elements of `Q` below
`u`. -/
theorem isLimitDiagram_posetCone_of_prop {C : SSet.{u}} [C.Quasicategory] (F : nerve Pᵒᵖ ⟶ C)
    {Q : P → Prop} {u : P} (hu : Q u) : IsLimitDiagram (posetCone Q u ≫ F) :=
  isLimitDiagram_posetCone_of_mem F hu

/-- The diagram `F` is a pointwise right Kan extension of its restriction to `Q` if and only if
`F(u)` is the limit of `F` over the elements of `Q` below `u`, for every `u` outside `Q`. -/
theorem isPointwiseRightKan_posetObjProp_iff {C : SSet.{u}} [C.Quasicategory] (Q : P → Prop)
    (F : nerve Pᵒᵖ ⟶ C) :
    IsPointwiseRightKan (posetObjProp Q) F ↔ ∀ u, ¬ Q u → IsLimitDiagram (posetCone Q u ≫ F) := by
  refine ⟨fun h u _ ↦ (isLimitDiagram_inducedRightCommaCone_iff_posetCone Q F u).1 (h _),
    fun h x ↦ ?_⟩
  obtain ⟨u, rfl⟩ := nerveVertex_surjective x
  refine (isLimitDiagram_inducedRightCommaCone_iff_posetCone Q F u.unop).2 ?_
  by_cases hu : Q u.unop
  · exact isLimitDiagram_posetCone_of_mem F hu
  · exact h _ hu

/-! ### Colimits -/

/-- The elements `v ≥ u` which satisfy `Q`. -/
abbrev posetSubAbove (Q : P → Prop) (u : P) : Type u :=
  { v : P // u ≤ v ∧ Q v }

/-- The inclusion functor `(posetSubAbove Q u)ᵒᵖ ⥤ Pᵒᵖ`. -/
@[expose]
def posetSubAboveIncl (Q : P → Prop) (u : P) : (posetSubAbove Q u)ᵒᵖ ⥤ Pᵒᵖ where
  obj v := op v.unop.1
  map f := (homOfLE (leOfHom f.unop)).op

/-- The functor from the join of `(posetSubAbove Q u)ᵒᵖ` and a point to `Pᵒᵖ` which is the
inclusion on the first factor and sends the point to `u`. -/
def posetCoconeFunctor (Q : P → Prop) (u : P) :
    Join (posetSubAbove Q u)ᵒᵖ (Discrete PUnit.{u + 1}) ⥤ Pᵒᵖ where
  obj := fun x ↦ match x with
    | .left v => op v.unop.1
    | .right _ => op u
  map := fun {x y} f ↦
    match x, y, f with
    | .left _, .left _, f => (homOfLE (leOfHom f.down.unop)).op
    | .left v, .right _, _ => (homOfLE v.unop.2.1).op
    | .right _, .left _, f => f.elim
    | .right _, .right _, _ => 𝟙 (op u)
  map_id := fun x ↦ by cases x <;> exact Subsingleton.elim _ _
  map_comp := fun _ _ ↦ Subsingleton.elim _ _

/-- The canonical right cocone `N((posetSubAbove Q u)ᵒᵖ) ⋆ Δ[0] ⟶ N(Pᵒᵖ)` over the elements of `Q`
above `u`, with cone point `u`. -/
def posetCocone (Q : P → Prop) (u : P) :
    simplicialJoin (nerve (posetSubAbove Q u)ᵒᵖ) (Δ[0] : SSet.{u}) ⟶ nerve Pᵒᵖ :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdZeroIsoNervePUnit.hom) ≫
    (nerveJoinIso (posetSubAbove Q u)ᵒᵖ (Discrete PUnit.{u + 1})).inv ≫
    nerveMap (posetCoconeFunctor Q u)

@[reassoc (attr := simp)]
theorem posetCocone_inl (Q : P → Prop) (u : P) :
    simplicialJoinInl (nerve (posetSubAbove Q u)ᵒᵖ) (Δ[0] : SSet.{u}) ≫ posetCocone Q u =
      nerveMap (posetSubAboveIncl Q u) := by
  have h : simplicialJoinInl (nerve (posetSubAbove Q u)ᵒᵖ) (nerve (Discrete PUnit.{u + 1})) ≫
      (nerveJoinIso (posetSubAbove Q u)ᵒᵖ (Discrete PUnit.{u + 1})).inv =
      nerveMap (Join.inclLeft (posetSubAbove Q u)ᵒᵖ (Discrete PUnit.{u + 1})) :=
    nerveJoinIso_inl _ _
  dsimp only [posetCocone]
  rw [← Category.assoc, joinInl_map, Category.id_comp, ← Category.assoc, h, nerveMap_comp]
  rfl

@[reassoc (attr := simp)]
theorem posetCocone_inr (Q : P → Prop) (u : P) :
    simplicialJoinInr (nerve (posetSubAbove Q u)ᵒᵖ) (Δ[0] : SSet.{u}) ≫ posetCocone Q u =
      SSet.const (posetOpVertex u) := by
  have h : simplicialJoinInr (nerve (posetSubAbove Q u)ᵒᵖ) (nerve (Discrete PUnit.{u + 1})) ≫
      (nerveJoinIso (posetSubAbove Q u)ᵒᵖ (Discrete PUnit.{u + 1})).inv =
      nerveMap (Join.inclRight (posetSubAbove Q u)ᵒᵖ (Discrete PUnit.{u + 1})) :=
    nerveJoinIso_inr _ _
  have h₁ : simplicialJoinInr (nerve (posetSubAbove Q u)ᵒᵖ) (Δ[0] : SSet.{u}) ≫ posetCocone Q u =
      stdZeroIsoNervePUnit.hom ≫ nerveMap (Join.inclRight _ _ ⋙ posetCoconeFunctor Q u) := by
    dsimp only [posetCocone]
    rw [← Category.assoc, joinInr_map, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      h, nerveMap_comp]
  rw [h₁]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

/-- **Changing the index set of a colimit along a monotone map.** Let `f : P →o P'` be monotone,
`F` a diagram on `P'ᵒᵖ` and `u` an element of `P`. Suppose that `f` maps the elements `a ≥ u` of
`Q` to `Q'`, and that for every `b ≥ f u` in `Q'` the set of all `a ≥ u` in `Q` with `f a ≤ b` is
nonempty and directed upwards or downwards. Then `F(f u)` is the colimit of `F ∘ f` over the
elements of `Q` above `u` if and only if it is the colimit of `F` over those of `Q'` above
`f u`. -/
theorem isColimitDiagram_posetCocone_comp_iff (f : P →o P') {C : SSet.{u}} [C.Quasicategory]
    (F : nerve P'ᵒᵖ ⟶ C) {Q : P → Prop} {Q' : P' → Prop} {u : P}
    (hmap : ∀ a, u ≤ a → Q a → Q' (f a))
    (hfib : ∀ b, f u ≤ b → Q' b → {a | u ≤ a ∧ Q a ∧ f a ≤ b}.Nonempty ∧
      (DirectedOn (· ≤ ·) {a | u ≤ a ∧ Q a ∧ f a ≤ b} ∨
        DirectedOn (· ≥ ·) {a | u ≤ a ∧ Q a ∧ f a ≤ b})) :
    IsColimitDiagram (posetCocone Q u ≫ nerveMap f.monotone.functor.op ≫ F) ↔
      IsColimitDiagram (posetCocone Q' (f u) ≫ F) := by
  let g : posetSubAbove Q u → posetSubAbove Q' (f u) :=
    fun a ↦ ⟨f a.1, f.monotone a.2.1, hmap a.1 a.2.1 a.2.2⟩
  have hg : Monotone g := fun _ _ h ↦ f.monotone h
  have hcof : IsCofinal (nerveMap hg.functor.op) := by
    refine isCofinal_nerveMap_op_of_directedOn hg fun b ↦ ?_
    obtain ⟨⟨a, ha, hQ, hb⟩, hdir⟩ := hfib b.1 b.2.1 b.2.2
    refine ⟨⟨⟨a, ha, hQ⟩, hb⟩, hdir.imp (fun h x hx y hy ↦ ?_) fun h x hx y hy ↦ ?_⟩ <;>
    · obtain ⟨z, ⟨hz, hQz, hbz⟩, h₁, h₂⟩ := h x.1 ⟨x.2.1, x.2.2, hx⟩ y.1 ⟨y.2.1, y.2.2, hy⟩
      exact ⟨⟨z, hz, hQz⟩, hbz, h₁, h₂⟩
  have hc : simplicialJoinBifunctor.map (nerveMap hg.functor.op ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      posetCocone Q' (f u) = posetCocone Q u ≫ nerveMap f.monotone.functor.op := by
    apply nerve_join_hom_ext
    · intro y
      rw [← Category.assoc, joinInl_map, Category.assoc, posetCocone_inl, posetCocone_inl_assoc]
      exact ComposableArrows.ext₀ rfl
    · intro y
      rw [← Category.assoc, joinInr_map, Category.id_comp, posetCocone_inr, posetCocone_inr_assoc,
        SSet.const_comp]
      exact congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) y)
        (ComposableArrows.ext₀ rfl)
  rw [← Category.assoc, ← hc, Category.assoc]
  exact (isColimitDiagram_restrict_iff hcof (posetCocone Q' (f u) ≫ F)).symm

/-- **Changing the index set of a colimit.** Let `Q₀` and `Q₁` be sets of elements of `P` such that
`Q₀` is contained in `Q₁` above `u`. Suppose that for every `b ≥ u` in `Q₁` the set of all `a` in
`Q₀` with `u ≤ a ≤ b` is nonempty and directed upwards or downwards. Then `F(u)` is the colimit of
`F` over the elements of `Q₀` above `u` if and only if it is the colimit over those of `Q₁`. -/
theorem isColimitDiagram_posetCocone_iff_of_subset {C : SSet.{u}} [C.Quasicategory]
    (F : nerve Pᵒᵖ ⟶ C) {Q₀ Q₁ : P → Prop} {u : P} (hQ : ∀ a, u ≤ a → Q₀ a → Q₁ a)
    (hfib : ∀ b, u ≤ b → Q₁ b → {a | u ≤ a ∧ Q₀ a ∧ a ≤ b}.Nonempty ∧
      (DirectedOn (· ≤ ·) {a | u ≤ a ∧ Q₀ a ∧ a ≤ b} ∨
        DirectedOn (· ≥ ·) {a | u ≤ a ∧ Q₀ a ∧ a ≤ b})) :
    IsColimitDiagram (posetCocone Q₀ u ≫ F) ↔ IsColimitDiagram (posetCocone Q₁ u ≫ F) :=
  isColimitDiagram_posetCocone_comp_iff OrderHom.id F hQ hfib

/-- **Colimits over a partially ordered subset.** Let `f : P →o P'` be an order embedding. Suppose
that above `f u` all elements of `Q'` lie in the image of `f`, and that they correspond to the
elements of `Q` above `u`. Then the colimit criteria for `Q` at `u` and for `Q'` at `f u` agree. -/
theorem isColimitDiagram_posetCocone_comp_iff_of_embedding (f : P →o P')
    (hf : ∀ {a b}, f a ≤ f b → a ≤ b) {C : SSet.{u}} [C.Quasicategory] (F : nerve P'ᵒᵖ ⟶ C)
    {Q : P → Prop} {Q' : P' → Prop} {u : P} (hQ : ∀ a, u ≤ a → (Q a ↔ Q' (f a)))
    (hsurj : ∀ b, f u ≤ b → Q' b → ∃ a, f a = b) :
    IsColimitDiagram (posetCocone Q u ≫ nerveMap f.monotone.functor.op ≫ F) ↔
      IsColimitDiagram (posetCocone Q' (f u) ≫ F) := by
  refine isColimitDiagram_posetCocone_comp_iff f F (fun a ha ↦ (hQ a ha).1) fun b hb hb' ↦ ?_
  obtain ⟨a, rfl⟩ := hsurj b hb hb'
  exact ⟨⟨a, hf hb, (hQ a (hf hb)).2 hb', le_rfl⟩, .inl fun x hx y hy ↦
    ⟨a, ⟨hf hb, (hQ a (hf hb)).2 hb', le_rfl⟩, hf hx.2.2, hf hy.2.2⟩⟩

/-- The cocone `posetCocone Q u ≫ F` depends only on the elements of `Q` above `u`. -/
theorem isColimitDiagram_posetCocone_congr {C : SSet.{u}} [C.Quasicategory] {Q Q' : P → Prop}
    {u : P} (h : ∀ v, u ≤ v → (Q v ↔ Q' v)) (F : nerve Pᵒᵖ ⟶ C) :
    IsColimitDiagram (posetCocone Q u ≫ F) ↔ IsColimitDiagram (posetCocone Q' u ≫ F) :=
  isColimitDiagram_posetCocone_comp_iff_of_embedding OrderHom.id id F h fun b _ _ ↦ ⟨b, rfl⟩

/-! ### Pointwise left Kan extensions -/

/-- The inclusion of the elements of `Q` above `u` factors through the comma simplicial set
`commaLink` of the full subcategory on `Q` over `u`. -/
private def posetToCommaLink (Q : P → Prop) (u : P) :
    nerve (posetSubAbove Q u)ᵒᵖ ⟶ commaLink (posetObjProp Q) (posetOpVertex u) :=
  let σ : (Δ[0] : SSet.{u}) ⟶ nerve Pᵒᵖ := SSet.yonedaEquiv.symm (posetOpVertex u)
  let hR : simplicialJoinInr _ (Δ[0] : SSet.{u}) ≫ posetCocone Q u = σ :=
    (posetCocone_inr Q u).trans (SSet.yonedaEquiv_symm_zero _).symm
  let hq : Subcomplex.range (nerveMap (posetSubAboveIncl Q u)) ≤
      fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q) :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ (x.obj 0).unop.2.2
  pullback.lift ((simplicialOvercategoryHomEquiv σ _).symm ⟨posetCocone Q u, hR⟩)
    (Subcomplex.lift _ hq) (by
      rw [Subcomplex.lift_ι]
      refine (simplicialOvercategoryProjection_homEquiv σ _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact posetCocone_inl Q u)

private abbrev commaLinkIncl (Q : P → Prop) (u : P) :
    commaLink (posetObjProp Q) (posetOpVertex u) ⟶ nerve Pᵒᵖ :=
  linkProjection (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
      (SSet.yonedaEquiv.symm (posetOpVertex u)) ≫
    (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι

private theorem posetToCommaLink_incl (Q : P → Prop) (u : P) :
    posetToCommaLink Q u ≫ commaLinkIncl Q u = nerveMap (posetSubAboveIncl Q u) := by
  rw [posetToCommaLink, ← Category.assoc, pullback.lift_snd, Subcomplex.lift_ι]

private theorem posetToCommaLink_cone (Q : P → Prop) (u : P) :
    simplicialJoinBifunctor.map (posetToCommaLink Q u ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      linkEvaluation (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
        (SSet.yonedaEquiv.symm (posetOpVertex u)) = posetCocone Q u := by
  rw [linkEvaluation_on_probe, posetToCommaLink, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The vertices of the comma simplicial set lie above `u`. -/
private theorem le_commaLinkIncl (Q : P → Prop) (u : P)
    (y : (commaLink (posetObjProp Q) (posetOpVertex u)) _⦋0⦌) :
    u ≤ (((commaLinkIncl Q u).app (op ⦋0⦌) y : ComposableArrows Pᵒᵖ 0).obj 0).unop := by
  let i := (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
  let σ : (Δ[0] : SSet.{u}) ⟶ nerve Pᵒᵖ := SSet.yonedaEquiv.symm (posetOpVertex u)
  let D : nerve Pᵒᵖ ⟶ nerve Pᵒᵈ :=
    nerveMap { obj x := OrderDual.toDual x.unop, map f := homOfLE (leOfHom f.unop) }
  have h := (nervePosetJoinHomEquiv _ _ Pᵒᵈ (linkEvaluation i σ ≫ D)).2 y
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  change posetNerveEval (simplicialJoinInl _ _ ≫ linkEvaluation i σ ≫ D) y ≤
    posetNerveEval (simplicialJoinInr _ _ ≫ linkEvaluation i σ ≫ D) _ at h
  rw [linkEvaluation_inl_assoc, linkEvaluation_inr_assoc,
    show σ ≫ D = SSet.const (posetOpVertex u) ≫ D from
      congrArg (· ≫ D) (SSet.yonedaEquiv_symm_zero _)] at h
  exact h

private def commaLinkToPoset (Q : P → Prop) (u : P) :
    commaLink (posetObjProp Q) (posetOpVertex u) ⟶ nerve (posetSubAbove Q u)ᵒᵖ :=
  Subcomplex.lift (B := fullSubcategory (nerve Pᵒᵖ) (posetObjProp fun v ↦ u ≤ v ∧ Q v))
    (commaLinkIncl Q u) (range_le_fullSubcategory_of_vertices _ _ fun y ↦
      ⟨le_commaLinkIncl Q u y, (mem_fullSubcategory_obj_zero _ _).1
        ((linkProjection (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
          (SSet.yonedaEquiv.symm (posetOpVertex u))).app (op ⦋0⦌) y).property⟩) ≫
    (posetFullIso fun v ↦ u ≤ v ∧ Q v).inv

private theorem posetSubAboveIncl_eq (Q : P → Prop) (u : P) :
    nerveMap (posetSubAboveIncl Q u) = nerveMap (posetSubIncl fun v ↦ u ≤ v ∧ Q v) := rfl

private theorem commaLinkToPoset_incl (Q : P → Prop) (u : P) :
    commaLinkToPoset Q u ≫ nerveMap (posetSubAboveIncl Q u) = commaLinkIncl Q u := by
  rw [posetSubAboveIncl_eq, ← posetFullIso_hom_ι, commaLinkToPoset, Category.assoc,
    Iso.inv_hom_id_assoc, Subcomplex.lift_ι]

/-- The nerve of the opposite of the partially ordered set of all `v ≥ u` in `Q` is the comma
simplicial set of the full subcategory on `Q` over `u`. -/
def posetCommaIso (Q : P → Prop) (u : P) :
    nerve (posetSubAbove Q u)ᵒᵖ ≅ commaLink (posetObjProp Q) (posetOpVertex u) where
  hom := posetToCommaLink Q u
  inv := commaLinkToPoset Q u
  hom_inv_id := by
    have h : posetToCommaLink Q u ≫ commaLinkToPoset Q u ≫ nerveMap (posetSubAboveIncl Q u) =
        nerveMap (posetSubAboveIncl Q u) := by
      rw [commaLinkToPoset_incl, posetToCommaLink_incl]
    have : Mono (nerveMap (posetSubAboveIncl Q u)) := by
      rw [posetSubAboveIncl_eq, ← posetFullIso_hom_ι]
      infer_instance
    apply (cancel_mono (nerveMap (posetSubAboveIncl Q u))).1
    rw [Category.assoc, h, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe, ← prod_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
      apply nerve_join_hom_ext <;> intro z
      · rw [← Category.assoc, joinInl_map, Category.assoc, linkEvaluation_inl]
        change ((commaLinkToPoset Q u ≫ posetToCommaLink Q u) ≫ commaLinkIncl Q u).app _ z = _
        rw [Category.assoc, posetToCommaLink_incl, commaLinkToPoset_incl]
      · rw [← Category.assoc, joinInr_map, Category.id_comp, linkEvaluation_inr]
    · apply (cancel_mono (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι).1
      change (commaLinkToPoset Q u ≫ posetToCommaLink Q u) ≫ commaLinkIncl Q u = _
      rw [Category.assoc, posetToCommaLink_incl, commaLinkToPoset_incl, Category.id_comp]

/-- Under `posetCommaIso`, the canonical cocone of the comma simplicial set is `posetCocone`. -/
theorem posetCommaIso_evaluation (Q : P → Prop) (u : P) :
    simplicialJoinBifunctor.map ((posetCommaIso Q u).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      linkEvaluation (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
        (SSet.yonedaEquiv.symm (posetOpVertex u)) = posetCocone Q u :=
  posetToCommaLink_cone Q u

/-- The cocone at `u` that defines pointwise left Kan extensions from the full subcategory on `Q`
is a colimit diagram if and only if `posetCocone Q u ≫ F` is one. -/
theorem isColimitDiagram_inducedCommaCone_iff_posetCocone {C : SSet.{u}} [C.Quasicategory]
    (Q : P → Prop) (F : nerve Pᵒᵖ ⟶ C) (u : P) :
    IsColimitDiagram (inducedCommaCone (posetObjProp Q) F (posetOpVertex u)) ↔
      IsColimitDiagram (posetCocone Q u ≫ F) := by
  have h : simplicialJoinBifunctor.map ((posetCommaIso Q u).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone (posetObjProp Q) F (posetOpVertex u) = posetCocone Q u ≫ F :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (posetCommaIso_evaluation Q u))
  rw [← h]
  exact isColimitDiagram_restrict_iff (isCofinal_of_isIso _) _

/-- If `u` itself lies in `Q`, then `F(u)` is the colimit of `F` over the elements of `Q` above
`u`. -/
theorem isColimitDiagram_posetCocone_of_prop {C : SSet.{u}} [C.Quasicategory]
    (F : nerve Pᵒᵖ ⟶ C) {Q : P → Prop} {u : P} (hu : Q u) :
    IsColimitDiagram (posetCocone Q u ≫ F) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C) :=
    (quasicategory_iff_innerFibration C).1 inferInstance
  have h := isRelativeColimitDiagram_inducedCommaCone_of_included (P := posetObjProp Q)
    (p := terminal.from C) F (posetOpVertex u) (by change Q u; exact hu)
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_terminal_iff] at h
  exact (isColimitDiagram_inducedCommaCone_iff_posetCocone Q F u).1 h

/-- The diagram `F` is a pointwise left Kan extension of its restriction to `Q` if and only if
`F(u)` is the colimit of `F` over the elements of `Q` above `u`, for every `u` outside `Q`. -/
theorem isPointwiseLeftKan_posetObjProp_iff {C : SSet.{u}} [C.Quasicategory] (Q : P → Prop)
    (F : nerve Pᵒᵖ ⟶ C) :
    IsPointwiseLeftKan (posetObjProp Q) F ↔
      ∀ u, ¬ Q u → IsColimitDiagram (posetCocone Q u ≫ F) := by
  refine ⟨fun h u _ ↦ (isColimitDiagram_inducedCommaCone_iff_posetCocone Q F u).1 (h _),
    fun h x ↦ ?_⟩
  obtain ⟨u, rfl⟩ := nerveVertex_surjective x
  refine (isColimitDiagram_inducedCommaCone_iff_posetCocone Q F u.unop).2 ?_
  by_cases hu : Q u.unop
  · exact isColimitDiagram_posetCocone_of_prop F hu
  · exact h _ hu

end

end HigherToposTheory
