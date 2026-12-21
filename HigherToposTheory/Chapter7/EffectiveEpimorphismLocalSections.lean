module

public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.SliceConnectivity
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace

import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# Effective epimorphisms of sheaves of spaces have local sections

Let `X` be a topological space and let `Shv(X)` be the infinity-category of sheaves of spaces on
`X` ([HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781)). If the
map from a sheaf `F` to the final sheaf is an effective epimorphism, that is, if `F` is
`0`-connective ([HTT Definition 6.5.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679)),
then every point of `X` has an open neighborhood `V` with `F(V)` nonempty. This is the case `k = 0`
of the statement that maps `∂Δᵏ ⟶ F(U)` extend to `Δᵏ` locally on `U`, for `k ≤ n`, when `F` is
`n`-connective.

## Proof

Let `F ⟶ G` be an effective epimorphism of sheaves and let `W` be the union of the open subsets on
which `F` has a section. The diagram of `F` maps to the diagram `s` obtained by replacing its values
on the open subsets of `W` by a point (`exists_edge_of_isLowerSet`). The other values of `F` are
empty, so `s` is contractible on the open subsets of `W` and empty on the others. Such a diagram is
a sheaf: for a covering sieve of `U`, either `U ⊆ W` and the whole cone consists of final objects,
or some member of the sieve is not contained in `W` and has an empty value. It is also a subterminal
object of `Shv(X)`. Since `G` is the colimit of the Čech nerve of `F ⟶ G`, whose terms all map to
`F`, it maps to `s` as well. So `G` has sections only on open subsets of `W`. The final sheaf has a
section on `X`, hence `W = X` if `G` is final.

## Main results

- `sheafSections F V`: the Kan complex `F(V)`, with restriction (`sheafRestriction`) and the
  components of a morphism (`sheafValueMap`). `nonempty_sheafSections_iff` compares its points with
  the morphisms from the one-point space to `F(V)` in `spaces`.
- `IsEffectiveEpimorphism.exists_nonempty_sheafSections`: for an effective epimorphism `F ⟶ G`, the
  sheaf `F` has sections locally on every open subset on which `G` has a section.
  `IsEffectiveEpimorphism.isCoveringSieve_nonempty_sheafSections` says it with covering sieves.
- `IsEffectiveEpimorphism.exists_nonempty_sheafSections_of_isFinal` and
  `IsNConnective.exists_nonempty_sheafSections_of_isFinal`: the case of a final target.
- `IsEffectiveEpimorphism.exists_nonempty_obj_of_isFinal`: the same for a strict simplicial sheaf.
  `IsEffectiveEpimorphism.exists_cover_boundary_zero_extension` states it with maps out of `∂Δ⁰`.
- `openSubterminal W`: a subterminal sheaf with sections exactly on the open subsets of `W`. For
  `W = X` it is a final object of `Shv(X)` (`isFinal_openSubterminal_top`).

## Universes

The space `X` is an arbitrary space in `Type (u + 1)`, the universe forced by `spaces.{u}`. It need
not be homeomorphic to a space in `Type u`, so the sheaf property of `s` is proved from the
definition. Only the statement about strict sheaves uses a space in `Type u`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Changing a diagram on a lower set -/

section Collapse

variable {P : Type v} [PartialOrder P]

private theorem subsingleton_join_hom (a b : Join Pᵒᵖ (Discrete PUnit.{v + 1})) :
    Subsingleton (a ⟶ b) := by
  match a, b with
  | .left a, .left b => exact inferInstanceAs (Subsingleton (ULift (a ⟶ b)))
  | .left _, .right _ => exact inferInstanceAs (Subsingleton PUnit)
  | .right _, .left _ => exact inferInstanceAs (Subsingleton PEmpty)
  | .right a, .right b => exact inferInstanceAs (Subsingleton (ULift (a ⟶ b)))

/-- The opposite of `P` with a bottom element added, as the join of `Pᵒᵖ` with a point. -/
private def withBotOpToJoin : (WithBot P)ᵒᵖ ⥤ Join Pᵒᵖ (Discrete PUnit.{v + 1}) where
  obj x := match x.unop with
    | ⊥ => .right ⟨PUnit.unit⟩
    | (v : P) => .left (op v)
  map {x y} f := match x, y, leOfHom f.unop with
    | .op ⊥, .op ⊥, _ => 𝟙 _
    | .op ⊥, .op (v : P), h => (WithBot.not_coe_le_bot v h).elim
    | .op (u : P), .op ⊥, _ => Join.edge _ _
    | .op (u : P), .op (v : P), h => (Join.inclLeft _ _).map (homOfLE (WithBot.coe_le_coe.1 h)).op
  map_id _ := (subsingleton_join_hom _ _).elim _ _
  map_comp _ _ := (subsingleton_join_hom _ _).elim _ _

/-- The monotone map `P ⟶ WithBot P` which sends a lower set `Q` to the bottom element and is the
inclusion on the complement. -/
private def collapseLower {Q : Set P} (hQ : IsLowerSet Q) : P →o WithBot P := by
  classical exact
  { toFun v := if v ∈ Q then ⊥ else v
    monotone' u v h := by
      by_cases hu : u ∈ Q
      · simp [hu]
      · simp [hu, show v ∉ Q from fun hv ↦ hu (hQ h hv), h] }

private theorem collapseLower_le {Q : Set P} (hQ : IsLowerSet Q) (v : P) :
    collapseLower hQ v ≤ v := by
  classical
  change (if v ∈ Q then ⊥ else (v : WithBot P)) ≤ v
  split_ifs <;> simp

/-- A diagram on `Pᵒᵖ` extends to the join with a point, with any final object as value there. -/
private theorem exists_join_extension {C : SSet.{v}} [C.Quasicategory] (g : nerve Pᵒᵖ ⟶ C)
    {z : C _⦋0⦌} (hz : IsFinal C z) :
    ∃ e : nerve (Join Pᵒᵖ (Discrete PUnit.{v + 1})) ⟶ C,
      nerveMap (Join.inclLeft Pᵒᵖ (Discrete PUnit.{v + 1})) ≫ e = g ∧
      nerveMap (Join.inclRight Pᵒᵖ (Discrete PUnit.{v + 1})) ≫ e = SSet.const z := by
  obtain ⟨q, hq, hqz⟩ := exists_rightCone_of_isFinal g hz
  let j : simplicialJoin (nerve Pᵒᵖ) (nerve (Discrete PUnit.{v + 1})) ≅
    nerve (Join Pᵒᵖ (Discrete PUnit.{v + 1})) := (nerveJoinIso _ _).symm
  have hl : simplicialJoinInl _ _ ≫ j.hom = nerveMap (Join.inclLeft Pᵒᵖ (Discrete PUnit.{v + 1})) :=
    nerveJoinIso_inl _ _
  have hr : simplicialJoinInr _ _ ≫ j.hom =
      nerveMap (Join.inclRight Pᵒᵖ (Discrete PUnit.{v + 1})) :=
    nerveJoinIso_inr _ _
  let k : simplicialJoin (nerve Pᵒᵖ) (nerve (Discrete PUnit.{v + 1})) ⟶
    simplicialJoin (nerve Pᵒᵖ) (Δ[0] : SSet.{v}) :=
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdZeroIsoNervePUnit.inv)
  have hkl : simplicialJoinInl _ _ ≫ k = simplicialJoinInl _ _ :=
    (joinInl_map _ _).trans (Category.id_comp _)
  have hkr : simplicialJoinInr _ _ ≫ k = stdZeroIsoNervePUnit.inv ≫ simplicialJoinInr _ _ :=
    joinInr_map _ _
  refine ⟨j.inv ≫ k ≫ q, ?_, ?_⟩
  · rw [← hl, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hkl, hq]
  · rw [← hr, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hkr, hqz, SSet.comp_const]

private theorem nerveMap_nerveVertex {A B : Type v} [SmallCategory A] [SmallCategory B] (F : A ⥤ B)
    (a : A) : (nerveMap F).app (op ⦋0⦌) (nerveVertex a) = nerveVertex (F.obj a) :=
  ComposableArrows.ext₀ rfl

private theorem const_app_vertex {A C : SSet.{v}} (z : C _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const z : A ⟶ C).app (op ⦋0⦌) a = z := by
  have h := SSet.yonedaEquiv_const z
  rwa [← SSet.comp_const (SSet.yonedaEquiv.symm a) z, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at h

/-- **Making a diagram final on a lower set.** Let `g : N(Pᵒᵖ) ⟶ C` be a diagram, let `Q` be a
lower set of `P`, and let `z` be a final object of `C`. There is a diagram `s` with value `z` on `Q`
and with the values of `g` on the complement of `Q`, and a morphism `g ⟶ s` in `Fun(N(Pᵒᵖ), C)`. -/
theorem exists_edge_of_isLowerSet {C : SSet.{v}} [C.Quasicategory] (g : nerve Pᵒᵖ ⟶ C)
    {Q : Set P} (hQ : IsLowerSet Q) {z : C _⦋0⦌} (hz : IsFinal C z) :
    ∃ s : nerve Pᵒᵖ ⟶ C,
      (∀ v ∈ Q, s.app (op ⦋0⦌) (posetOpVertex v) = z) ∧
      (∀ v ∉ Q, s.app (op ⦋0⦌) (posetOpVertex v) = g.app (op ⦋0⦌) (posetOpVertex v)) ∧
      Nonempty (SSet.Edge (functionSpaceVertexEquiv _ C g) (functionSpaceVertexEquiv _ C s)) := by
  classical
  obtain ⟨e, hel, her⟩ := exists_join_extension g hz
  let F : Pᵒᵖ ⥤ Join Pᵒᵖ (Discrete PUnit.{v + 1}) :=
    (WithBot.coe_mono (α := P)).functor.op ⋙ withBotOpToJoin
  let G : Pᵒᵖ ⥤ Join Pᵒᵖ (Discrete PUnit.{v + 1}) :=
    (collapseLower hQ).monotone.functor.op ⋙ withBotOpToJoin
  let α : F ⟶ G :=
    { app v := withBotOpToJoin.map (homOfLE (collapseLower_le hQ v.unop)).op
      naturality _ _ _ := (subsingleton_join_hom _ _).elim _ _ }
  have hF : F = Join.inclLeft Pᵒᵖ (Discrete PUnit.{v + 1}) :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ (subsingleton_join_hom _ _).elim _ _
  have hG (v : P) : (nerveMap G ≫ e).app (op ⦋0⦌) (posetOpVertex v) =
      e.app (op ⦋0⦌) (nerveVertex (withBotOpToJoin.obj (op (collapseLower hQ v)))) :=
    congrArg (e.app (op ⦋0⦌)) (nerveMap_nerveVertex G (op v))
  refine ⟨nerveMap G ≫ e, fun v hv ↦ ?_, fun v hv ↦ ?_,
    nonempty_edge_functionSpace_of_cylinder (nerveNatTransCylinder α ≫ e)
      ((congrArg (· ≫ e) ((ι₀_nerveNatTransCylinder α).trans (congrArg nerveMap hF))).trans hel)
      (congrArg (· ≫ e) (ι₁_nerveNatTransCylinder α))⟩
  · rw [hG, show collapseLower hQ v = ⊥ from ite_eq_left hv, ← const_app_vertex z (nerveVertex
      (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})), ← her]
    exact congrArg (e.app (op ⦋0⦌)) (nerveMap_nerveVertex (Join.inclRight _ _) _).symm
  · rw [hG, show collapseLower hQ v = v from ite_eq_right hv, ← hel]
    exact congrArg (e.app (op ⦋0⦌)) (nerveMap_nerveVertex (Join.inclLeft _ _) _).symm

end Collapse

/-! ### Values of a sheaf -/

section Values

variable {X : Type v} [TopologicalSpace X] {C : SSet.{v}}

/-- The diagram `N(Opens(X)ᵒᵖ) ⟶ C` of an object of `Shv(X; C)`. -/
@[expose] def sheafDiagram (F : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌) : nerve (Opens X)ᵒᵖ ⟶ C :=
  (functionSpaceVertexEquiv _ C).symm F.val

theorem isSheaf_sheafDiagram (F : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌) :
    IsSheaf (sheafDiagram F) := by
  rw [← mem_sheavesOfSpace_vertex, sheafDiagram, Equiv.apply_symm_apply]
  exact F.property

/-- The object of `Shv(X; C)` given by a diagram which is a sheaf. -/
@[expose] def sheafOfDiagram (g : nerve (Opens X)ᵒᵖ ⟶ C) (hg : IsSheaf g) :
    (sheavesOfSpace X C : SSet.{v}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ C g, (mem_sheavesOfSpace_vertex g).2 hg⟩

@[simp]
theorem sheafDiagram_sheafOfDiagram (g : nerve (Opens X)ᵒᵖ ⟶ C) (hg : IsSheaf g) :
    sheafDiagram (sheafOfDiagram g hg) = g :=
  (functionSpaceVertexEquiv _ C).symm_apply_apply g

/-- The value `F(V)` of a sheaf on an open subset, as an object of the coefficients. -/
@[expose] def sheafValue (F : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌) (V : Opens X) : C _⦋0⦌ :=
  (sheafDiagram F).app (op ⦋0⦌) (posetOpVertex V)

/-- The restriction `F(U) ⟶ F(V)` for `V ≤ U`. -/
def sheafRestriction (F : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌) {V U : Opens X} (h : V ≤ U) :
    SSet.Edge (sheafValue F U) (sheafValue F V) :=
  (nerve.edgeMk (homOfLE h).op).map (sheafDiagram F)

/-- The component `F(V) ⟶ G(V)` of a morphism of sheaves. -/
def sheafValueMap {F G : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌} (f : SSet.Edge F G) (V : Opens X) :
    SSet.Edge (sheafValue F V) (sheafValue G V) :=
  have h (H : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌) :
      ((sheavesOfSpace X C).ι ≫ evalAtVertex (posetOpVertex V) C).app (op ⦋0⦌) H =
        sheafValue H V := by
    refine Eq.trans ?_ (evalAtVertex_functionSpaceVertexEquiv (sheafDiagram H) (posetOpVertex V))
    rw [sheafDiagram, Equiv.apply_symm_apply]
    rfl
  (f.map ((sheavesOfSpace X C).ι ≫ evalAtVertex (posetOpVertex V) C)).ofEq (h F) (h G)

end Values

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The Kan complex `F(V)` of sections of a sheaf of spaces, as a simplicial set. -/
abbrev sheafSections (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (V : Opens X) :
    SSet.{u} :=
  (spaces.vertexEquiv (sheafValue F V)).obj

/-- `F(V)` has a point exactly when it receives a morphism from the one-point space in `spaces`. -/
theorem nonempty_sheafSections_iff (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (V : Opens X) :
    Nonempty ((sheafSections F V) _⦋0⦌) ↔
      Nonempty (SSet.Edge (spaces.ofKan onePointSpace.{u}) (sheafValue F V)) :=
  (nonempty_edge_onePointSpace_iff _).symm

/-- Sections restrict to smaller open subsets. -/
theorem nonempty_sheafSections_mono (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {V U : Opens X} (h : V ≤ U) (hU : Nonempty ((sheafSections F U) _⦋0⦌)) :
    Nonempty ((sheafSections F V) _⦋0⦌) := by
  rw [nonempty_sheafSections_iff] at hU ⊢
  exact hU.map (·.comp (sheafRestriction F h))

/-- Sections are carried along morphisms of sheaves. -/
theorem nonempty_sheafSections_of_edge {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : SSet.Edge F G) (V : Opens X) (hF : Nonempty ((sheafSections F V) _⦋0⦌)) :
    Nonempty ((sheafSections G V) _⦋0⦌) := by
  rw [nonempty_sheafSections_iff] at hF ⊢
  exact hF.map (·.comp (sheafValueMap f V))

/-! ### The subterminal sheaf of an open subset -/

/-- A diagram whose value is final on the open subsets of `W` and empty on the others is a sheaf.
Given a covering sieve of `U`, either `U ⊆ W` and the whole cone consists of final objects, or some
member of the sieve is not contained in `W` and has an empty value. -/
theorem isSheaf_of_isFinal_of_isEmpty {g : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}} {W : Opens X}
    (h₁ : ∀ V ≤ W, IsFinal spaces.{u} (g.app (op ⦋0⦌) (posetOpVertex V)))
    (h₀ : ∀ V, ¬ V ≤ W →
      IsEmpty ((spaces.vertexEquiv (g.app (op ⦋0⦌) (posetOpVertex V))).obj _⦋0⦌)) :
    IsSheaf g := by
  intro U S hS
  have hl := posetCone_inl_assoc (· ∈ S) U g
  have hr := posetCone_inr_assoc (· ∈ S) U g
  by_cases hU : U ≤ W
  · refine isLimitDiagram_of_forall_isFinal _ fun z ↦ ?_
    rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have h := ConcreteCategory.congr_hom (congr_app hl (op ⦋0⦌)) x
      exact (h.trans (congrArg (g.app (op ⦋0⦌)) (const_app_vertex _ x))) ▸ h₁ U hU
    · have h := ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) y
      let V := (nerveEquiv y).unop
      have hy : (nerveMap (posetSubBelowIncl (· ∈ S) U)).app (op ⦋0⦌) y = posetOpVertex V.1 :=
        ComposableArrows.ext₀ rfl
      exact (h.trans (congrArg (g.app (op ⦋0⦌)) hy)) ▸ h₁ V.1 (V.2.1.trans hU)
  · obtain ⟨V, hV, hVW⟩ : ∃ V ∈ S, ¬ V ≤ W := by
      by_contra! h
      refine hU fun x hx ↦ ?_
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
      exact h V hV hxV
    refine isLimitDiagram_of_isEmpty_value _ (posetOpVertex ⟨V, hS.2.1 V hV, hV⟩) ?_
    have h := ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌))
      (posetOpVertex ⟨V, hS.2.1 V hV, hV⟩)
    have hy : (nerveMap (posetSubBelowIncl (· ∈ S) U)).app (op ⦋0⦌)
        (posetOpVertex ⟨V, hS.2.1 V hV, hV⟩) = posetOpVertex V := ComposableArrows.ext₀ rfl
    exact (h.trans (congrArg (g.app (op ⦋0⦌)) hy)) ▸ h₀ V hVW

/-- An object of `spaces` which is final has a point. -/
private theorem nonempty_vertex_of_isFinal {x : spaces.{u} _⦋0⦌} (hx : IsFinal spaces.{u} x) :
    Nonempty ((spaces.vertexEquiv x).obj _⦋0⦌) := by
  obtain ⟨e, h₁, h₀⟩ := hx.exists_hom (spaces.ofKan onePointSpace)
  exact (nonempty_edge_onePointSpace_iff x).1 ⟨SSet.Edge.mk e h₁ h₀⟩

/-- A diagram whose values are final or empty is subterminal. -/
private theorem isTruncatedObject_of_isFinal_or_isEmpty {D : SSet.{u + 1}} (g : D ⟶ spaces.{u})
    (h : ∀ s, IsFinal spaces.{u} (g.app (op ⦋0⦌) s) ∨
      IsEmpty ((spaces.vertexEquiv (g.app (op ⦋0⦌) s)).obj _⦋0⦌)) :
    IsTruncatedObject (-1) (functionSpaceVertexEquiv D spaces.{u} g) := by
  refine isTruncatedObject_functionSpace_of_forall g fun s ↦ ?_
  rcases h s with h | h
  · exact ((isTruncatedObject_neg_two_iff_isFinal _).2 h).mono (by decide)
  · let x := g.app (op ⦋0⦌) s
    let : (spaces.vertexEquiv x).obj.KanComplex := (spaces.vertexEquiv x).property
    rw [← spaces.ofKan_vertexEquiv (g.app (op ⦋0⦌) s)]
    exact (isTruncatedObject_spaces_iff (-1) (spaces.vertexEquiv x).obj).2
      (isHomotopyTruncated_of_isEmpty (by decide))

/-- A diagram `g` which is empty outside of `W` maps to a diagram which is final on the open subsets
of `W` and empty on the others. -/
private theorem exists_edge_final_or_empty (g : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}) {W : Opens X}
    (h₀ : ∀ V, ¬ V ≤ W →
      IsEmpty ((spaces.vertexEquiv (g.app (op ⦋0⦌) (posetOpVertex V))).obj _⦋0⦌)) :
    ∃ s : nerve (Opens X)ᵒᵖ ⟶ spaces.{u},
      (∀ V ≤ W, IsFinal spaces.{u} (s.app (op ⦋0⦌) (posetOpVertex V))) ∧
      (∀ V, ¬ V ≤ W →
        IsEmpty ((spaces.vertexEquiv (s.app (op ⦋0⦌) (posetOpVertex V))).obj _⦋0⦌)) ∧
      Nonempty (SSet.Edge (functionSpaceVertexEquiv _ _ g) (functionSpaceVertexEquiv _ _ s)) := by
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_edge_of_isLowerSet g (IsLowerSet.Iic W) isFinal_onePointSpace
  exact ⟨s, fun V hV ↦ h₁ V hV ▸ isFinal_onePointSpace, fun V hV ↦ (h₂ V hV).symm ▸ h₀ V hV, h₃⟩

private theorem isTruncatedObject_sheafOfDiagram {g : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}} {W : Opens X}
    (hg : IsSheaf g) (h₁ : ∀ V ≤ W, IsFinal spaces.{u} (g.app (op ⦋0⦌) (posetOpVertex V)))
    (h₀ : ∀ V, ¬ V ≤ W →
      IsEmpty ((spaces.vertexEquiv (g.app (op ⦋0⦌) (posetOpVertex V))).obj _⦋0⦌)) :
    IsTruncatedObject (-1) (sheafOfDiagram g hg) := by
  refine IsTruncatedObject.of_fullSubcategory (isTruncatedObject_of_isFinal_or_isEmpty g fun x ↦ ?_)
  obtain ⟨V, rfl⟩ : ∃ V, posetOpVertex V = x := ⟨(nerveEquiv x).unop, ComposableArrows.ext₀ rfl⟩
  by_cases hV : V ≤ W
  · exact .inl (h₁ V hV)
  · exact .inr (h₀ V hV)

private theorem nonempty_sheafSections_sheafOfDiagram_iff {g : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}}
    {W : Opens X} (hg : IsSheaf g)
    (h₁ : ∀ V ≤ W, IsFinal spaces.{u} (g.app (op ⦋0⦌) (posetOpVertex V)))
    (h₀ : ∀ V, ¬ V ≤ W →
      IsEmpty ((spaces.vertexEquiv (g.app (op ⦋0⦌) (posetOpVertex V))).obj _⦋0⦌)) (V : Opens X) :
    Nonempty ((sheafSections (sheafOfDiagram g hg) V) _⦋0⦌) ↔ V ≤ W := by
  rw [sheafSections, sheafValue, sheafDiagram_sheafOfDiagram]
  exact ⟨fun h ↦ by_contra fun hV ↦ not_nonempty_iff.2 (h₀ V hV) h,
    fun hV ↦ nonempty_vertex_of_isFinal (h₁ V hV)⟩

/-- **Mapping a sheaf to a subterminal sheaf.** Let `W` contain every open subset on which `F` has
a section. Then `F` maps to a subterminal sheaf which has sections exactly on the open subsets
of `W`. -/
theorem exists_edge_subterminal_sheaf {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {W : Opens X} (hW : ∀ V, Nonempty ((sheafSections F V) _⦋0⦌) → V ≤ W) :
    ∃ s : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌, IsTruncatedObject (-1) s ∧
      (∀ V, Nonempty ((sheafSections s V) _⦋0⦌) ↔ V ≤ W) ∧ Nonempty (SSet.Edge F s) := by
  obtain ⟨s, h₁, h₀, ⟨e⟩⟩ := exists_edge_final_or_empty (sheafDiagram F) (W := W)
    fun V hV ↦ not_nonempty_iff.1 fun h ↦ hV (hW V h)
  have hs := isSheaf_of_isFinal_of_isEmpty h₁ h₀
  refine ⟨sheafOfDiagram s hs, isTruncatedObject_sheafOfDiagram hs h₁ h₀,
    nonempty_sheafSections_sheafOfDiagram_iff hs h₁ h₀, nonempty_edge_fullSubcategory ⟨?_⟩⟩
  exact e.ofEq ((functionSpaceVertexEquiv _ _).apply_symm_apply F.val) rfl

private theorem exists_openSubterminalDiagram (W : Opens X) :
    ∃ s : nerve (Opens X)ᵒᵖ ⟶ spaces.{u},
      (∀ V ≤ W, IsFinal spaces.{u} (s.app (op ⦋0⦌) (posetOpVertex V))) ∧
      ∀ V, ¬ V ≤ W →
        IsEmpty ((spaces.vertexEquiv (s.app (op ⦋0⦌) (posetOpVertex V))).obj _⦋0⦌) := by
  obtain ⟨s, h₁, h₀, -⟩ := exists_edge_final_or_empty (W := W)
    (SSet.const (spaces.ofKan presheaves.emptySpace)) fun V _ ↦ by
      rw [const_app_vertex, spaces.vertexEquiv_ofKan]
      exact inferInstanceAs (IsEmpty PEmpty)
  exact ⟨s, h₁, h₀⟩

/-- **The subterminal sheaf of an open subset.** A sheaf `s_W` on `X` whose value is contractible on
the open subsets of `W` and empty on all other open subsets. -/
def openSubterminal (W : Opens X) : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  sheafOfDiagram (exists_openSubterminalDiagram W).choose
    (isSheaf_of_isFinal_of_isEmpty (exists_openSubterminalDiagram W).choose_spec.1
      (exists_openSubterminalDiagram W).choose_spec.2)

/-- `s_W` has a section on `V` exactly when `V` is contained in `W`. -/
@[simp]
theorem nonempty_sheafSections_openSubterminal_iff {W V : Opens X} :
    Nonempty ((sheafSections (openSubterminal W) V) _⦋0⦌) ↔ V ≤ W :=
  nonempty_sheafSections_sheafOfDiagram_iff _ (exists_openSubterminalDiagram W).choose_spec.1
    (exists_openSubterminalDiagram W).choose_spec.2 V

/-- `s_W` is a subterminal object of `Shv(X)`. -/
theorem isTruncatedObject_openSubterminal (W : Opens X) :
    IsTruncatedObject (-1) (openSubterminal W) :=
  isTruncatedObject_sheafOfDiagram _ (exists_openSubterminalDiagram W).choose_spec.1
    (exists_openSubterminalDiagram W).choose_spec.2

/-- `s_X` is a final object of `Shv(X)`. -/
theorem isFinal_openSubterminal_top :
    IsFinal (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (openSubterminal (⊤ : Opens X)) := by
  refine (isTruncatedObject_neg_two_iff_isFinal _).1 (IsTruncatedObject.of_fullSubcategory
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_functionSpace_of_forall _ fun x ↦ ?_)))
  obtain ⟨V, rfl⟩ : ∃ V, posetOpVertex V = x := ⟨(nerveEquiv x).unop, ComposableArrows.ext₀ rfl⟩
  exact (exists_openSubterminalDiagram ⊤).choose_spec.1 V le_top

/-- A final sheaf has a section on every open subset. -/
theorem nonempty_sheafSections_of_isFinal {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) (U : Opens X) : Nonempty ((sheafSections t U) _⦋0⦌) := by
  obtain ⟨e, h₁, h₀⟩ := ht.exists_hom (openSubterminal ⊤)
  exact nonempty_sheafSections_of_edge (SSet.Edge.mk e h₁ h₀) U
    (nonempty_sheafSections_openSubterminal_iff.2 le_top)

/-! ### Effective epimorphisms -/

/-- **Local sections along an effective epimorphism.** Let `F ⟶ G` be an effective epimorphism of
sheaves of spaces on `X`, and let `U` be an open subset on which `G` has a section. Then every
point of `U` has an open neighborhood `V ⊆ U` on which `F` has a section. -/
theorem IsEffectiveEpimorphism.exists_nonempty_sheafSections
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : SSet.Edge F G}
    (hf : IsEffectiveEpimorphism f) {U : Opens X} (hU : Nonempty ((sheafSections G U) _⦋0⦌))
    {x : X} (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ Nonempty ((sheafSections F V) _⦋0⦌) := by
  let W : Opens X := sSup {V | Nonempty ((sheafSections F V) _⦋0⦌)}
  obtain ⟨s, hs, hsW, hFs⟩ := exists_edge_subterminal_sheaf (F := F) (W := W) fun V hV ↦ le_sSup hV
  obtain ⟨e⟩ := hf.nonempty_edge_of_isTruncatedObject hs hFs
  have hUW : U ≤ W := (hsW U).1 (nonempty_sheafSections_of_edge e U hU)
  obtain ⟨V, hV, hxV⟩ := Opens.mem_sSup.1 (hUW hx)
  exact ⟨V ⊓ U, ⟨hxV, hx⟩, inf_le_right, nonempty_sheafSections_mono F inf_le_left hV⟩

/-- **Local sections along an effective epimorphism, for covering sieves.** If `F ⟶ G` is an
effective epimorphism of sheaves of spaces and `G` has a section on `U`, then the open subsets of
`U` on which `F` has a section form a covering sieve of `U`. -/
theorem IsEffectiveEpimorphism.isCoveringSieve_nonempty_sheafSections
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : SSet.Edge F G}
    (hf : IsEffectiveEpimorphism f) {U : Opens X} (hU : Nonempty ((sheafSections G U) _⦋0⦌)) :
    IsCoveringSieve U {V | V ≤ U ∧ Nonempty ((sheafSections F V) _⦋0⦌)} := by
  refine ⟨fun V V' h hV ↦ ⟨h.trans hV.1, nonempty_sheafSections_mono F h hV.2⟩, fun V hV ↦ hV.1,
    fun x hx ↦ ?_⟩
  obtain ⟨V, hxV, hVU, hV⟩ := hf.exists_nonempty_sheafSections hU hx
  exact Set.mem_iUnion₂.2 ⟨V, ⟨hVU, hV⟩, hxV⟩

/-- **A sheaf covering the final sheaf has local sections.** Let `t` be a final object of `Shv(X)`
and let `F ⟶ t` be an effective epimorphism. Then every point `x` of an open subset `U` has an open
neighborhood `V ⊆ U` such that the Kan complex `F(V)` is nonempty. -/
theorem IsEffectiveEpimorphism.exists_nonempty_sheafSections_of_isFinal
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : SSet.Edge F t} (hf : IsEffectiveEpimorphism f) {U : Opens X} {x : X} (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ Nonempty ((sheafSections F V) _⦋0⦌) :=
  hf.exists_nonempty_sheafSections (nonempty_sheafSections_of_isFinal ht U) hx

/-- **`0`-connective sheaves have local sections**, with the hypothesis in the form of
[HTT Definition 6.5.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679). -/
theorem IsNConnective.exists_nonempty_sheafSections_of_isFinal
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : SSet.Edge F t} (hf : IsNConnective 0 f) {U : Opens X} {x : X} (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ Nonempty ((sheafSections F V) _⦋0⦌) :=
  ((isNConnective_zero_iff f).1 hf).exists_nonempty_sheafSections_of_isFinal ht hx

/-! ### Strict presheaves of Kan complexes -/

/-- The sections of the sheaf on `ULift X` given by a strict presheaf `F` of Kan complexes on `X`
are the values of `F`. -/
theorem sheafSections_strictPresheafDiagramOfSpace {X : Type u} [TopologicalSpace X]
    (F : (Opens X)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex)
    (hs : IsSheaf (strictPresheafDiagramOfSpace F hF)) (V : Opens (ULift.{u + 1} X)) :
    sheafSections (sheafOfDiagram _ hs) V =
      F.obj (op ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V)) := by
  rw [sheafSections, sheafValue, sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex,
    spaces.vertexEquiv_ofKan]
  rfl

/-- **Local sections of a strict simplicial sheaf.** Let `F` be a presheaf of Kan complexes on a
space `X` in `Type u` whose diagram is a sheaf. By `isSimplicialPresheafSheaf_iff_isSheaf` this
says that `F` is a strict sheaf for the open covers. Suppose that the map from `F` to a final object
of `Shv(X)`, formed on the universe lift of `X`, is an effective epimorphism. Then every point `x`
of an open subset `U` has an open neighborhood `V ⊆ U` with `F(V)` nonempty. -/
theorem IsEffectiveEpimorphism.exists_nonempty_obj_of_isFinal {X : Type u} [TopologicalSpace X]
    {F : (Opens X)ᵒᵖ ⥤ SSet.{u}} {hF : ∀ V, (F.obj V).KanComplex}
    {hs : IsSheaf (strictPresheafDiagramOfSpace F hF)}
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : SSet.Edge (sheafOfDiagram _ hs) t} (hf : IsEffectiveEpimorphism f) {U : Opens X} {x : X}
    (hx : x ∈ U) : ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ Nonempty ((F.obj (op V)) _⦋0⦌) := by
  let e := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨V, hxV, hVU, hV⟩ := hf.exists_nonempty_sheafSections_of_isFinal ht (U := e.symm U)
    (x := ULift.up x) hx
  rw [sheafSections_strictPresheafDiagramOfSpace] at hV
  exact ⟨e V, hxV, (e.le_symm_apply).1 hVU, hV⟩

/-- **Local fillers of `∂Δ⁰`.** Under the hypotheses of
`IsEffectiveEpimorphism.exists_nonempty_obj_of_isFinal`, every open subset `U` has a covering on
whose members the map `∂Δ⁰ ⟶ F(U)` extends to `Δ⁰`. This is the case `k = 0` of the local extension
property of maps `∂Δᵏ ⟶ F(U)`. -/
theorem IsEffectiveEpimorphism.exists_cover_boundary_zero_extension {X : Type u}
    [TopologicalSpace X] {F : (Opens X)ᵒᵖ ⥤ SSet.{u}} {hF : ∀ V, (F.obj V).KanComplex}
    {hs : IsSheaf (strictPresheafDiagramOfSpace F hF)}
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : SSet.Edge (sheafOfDiagram _ hs) t} (hf : IsEffectiveEpimorphism f) (U : Opens X)
    (g : (∂Δ[0] : SSet.{u}) ⟶ F.obj (op U)) :
    ∃ (ι : Type u) (V : ι → Opens X) (hV : ∀ i, V i ≤ U), (U : Set X) ⊆ ⋃ i, (V i : Set X) ∧
      ∀ i, ∃ h : (Δ[0] : SSet.{u}) ⟶ F.obj (op (V i)),
        (boundary 0).ι ≫ h = g ≫ F.map (homOfLE (hV i)).op := by
  refine ⟨{V : Opens X // V ≤ U ∧ Nonempty ((F.obj (op V)) _⦋0⦌)}, Subtype.val, fun i ↦ i.2.1,
    fun x hx ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨V, hxV, hVU, hV⟩ := hf.exists_nonempty_obj_of_isFinal ht hx
    exact Set.mem_iUnion.2 ⟨⟨V, hVU, hV⟩, hxV⟩
  · obtain ⟨v⟩ := i.2.2
    exact ⟨SSet.yonedaEquiv.symm v, by ext⟩

end

end HigherToposTheory
