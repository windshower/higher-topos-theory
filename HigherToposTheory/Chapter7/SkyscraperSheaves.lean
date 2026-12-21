module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.DiagramsIntoTruncated
public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-!
# Skyscraper sheaves of sets and maps into them

Let `x` be a point of a topological space `X` and let `A` be a type. The skyscraper sheaf at `x`
with values `A` has the discrete space `A` as value on the open subsets containing `x`, and a point
as value on the others. We construct it as an object of the infinity-category `Shv(X)` of sheaves of
spaces on `X`
([HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781)) and describe
the morphisms into it.

## Main results

- `skyscraperSheaf`: the skyscraper sheaf. Its value on `V` is the discrete space of functions
  `PLift (x ∈ V) → A` (`sheafValue_skyscraperSheaf`), with the evident restrictions
  (`skyscraperSectionsEquiv_restriction`).
- `isTruncatedObject_skyscraperSheaf`: it is a `0`-truncated object of `Shv(X)`.
- `exists_edge_skyscraperSheaf`: let `F` be a sheaf of spaces, and for each open `V` containing `x`
  let `φ V` be a function from the path components of `F(V)` to `A`, compatible with restriction.
  Then some morphism from `F` to the skyscraper sheaf induces all `φ V`.
- `homMk_eq_iff_skyscraperSheaf`: two morphisms to the skyscraper sheaf are homotopic exactly when
  they induce the same functions. Every morphism induces a compatible family
  (`mapπ₀_sheafSectionsMap_restriction`), so the homotopy classes are the compatible families.
- `isLimitDiagram_posetCone_of_monotone`: a criterion for the sheaf condition of a diagram pulled
  back along a monotone map.
- `functionSpaceEdgeValue_naturality`: the values of a morphism of diagrams are natural.

## The sheaf condition

The skyscraper presheaf is pulled back along the monotone map from the open subsets to propositions
which sends `V` to `x ∈ V`. Let `S` be a covering sieve of `U`. If `x ∉ U`, then the whole cone
consists of final objects. If `x ∈ U`, then for each proposition `b` the members `V` of `S` for
which `b` implies `x ∈ V` are nonempty and closed under intersection, so their nerve is weakly
contractible. By cofinality the limit over `S` is the limit over all propositions, which is the
value at `x ∈ U`.

The space `X` is in `Type (u + 1)`, as for the other results on `Shv(X)` with coefficients
`spaces.{u}`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

section Cones

variable {P P' : Type v} [PartialOrder P] [PartialOrder P']

/-- **Cones pulled back along a monotone map.** Let `f : P ⟶ P'` be monotone, `F` a diagram on
`P'ᵒᵖ`, and `u` an element of `P`. Suppose that for every `b ≤ f u` the set of `a ≤ u` with `Q a`
and `b ≤ f a` is nonempty and directed downwards. Then the cone of `F ∘ f` over the elements `a ≤ u`
with `Q a`, with apex `u`, is a limit diagram. -/
theorem isLimitDiagram_posetCone_of_monotone (f : P →o P') {C : SSet.{v}} [C.Quasicategory]
    (F : nerve P'ᵒᵖ ⟶ C) {Q : P → Prop} {u : P}
    (hne : ∀ b ≤ f u, ∃ a ≤ u, Q a ∧ b ≤ f a)
    (hdir : ∀ b ≤ f u, ∀ a₁ ≤ u, ∀ a₂ ≤ u, Q a₁ → Q a₂ → b ≤ f a₁ → b ≤ f a₂ →
      ∃ a, a ≤ a₁ ∧ a ≤ a₂ ∧ Q a ∧ b ≤ f a) :
    IsLimitDiagram (posetCone Q u ≫ nerveMap f.monotone.functor.op ≫ F) := by
  let G : (posetSubBelow Q u)ᵒᵖ ⥤ (posetSubBelow (· ≤ f u) (f u))ᵒᵖ :=
    (show Monotone fun a : posetSubBelow Q u ↦
      (⟨f a.1, f.monotone a.2.1, f.monotone a.2.1⟩ : posetSubBelow (· ≤ f u) (f u)) from
        fun _ _ h ↦ f.monotone h).functor.op
  have hG : IsCofinal (nerveMap G.op) := by
    refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
    let b := d.unop.unop
    -- The comma category is the set of all `a ≤ u` with `Q a` and `b ≤ f a`.
    let elt (a : P) (h : a ≤ u ∧ Q a) (hb : b.1 ≤ f a) : StructuredArrow d G.op :=
      StructuredArrow.mk (Y := op (op (⟨a, h⟩ : posetSubBelow Q u)))
        (show d.unop.unop ⟶ (G.obj (op ⟨a, h⟩)).unop from homOfLE hb).op.op
    have hb (s : StructuredArrow d G.op) : b.1 ≤ f s.right.unop.unop.1 := leOfHom s.hom.unop.unop
    let hom {s t : StructuredArrow d G.op} (h : s.right.unop.unop.1 ≤ t.right.unop.unop.1) :
        s ⟶ t :=
      StructuredArrow.homMk (show s.right.unop.unop ⟶ t.right.unop.unop from homOfLE h).op.op
        (Subsingleton.elim _ _)
    have : IsCofiltered (StructuredArrow d G.op) :=
      { nonempty := by
          obtain ⟨a, ha, hQ, h⟩ := hne b.1 b.2.1
          exact ⟨elt a ⟨ha, hQ⟩ h⟩
        cone_objs s t := by
          obtain ⟨a, h₁, h₂, hQ, h⟩ := hdir b.1 b.2.1 _ s.right.unop.unop.2.1 _
            t.right.unop.unop.2.1 s.right.unop.unop.2.2 t.right.unop.unop.2.2 (hb s) (hb t)
          exact ⟨elt a ⟨h₁.trans s.right.unop.unop.2.1, hQ⟩ h, hom h₁, hom h₂, trivial⟩
        cone_maps s t f g := ⟨s, 𝟙 s, StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩ }
    exact (isWeaklyContractible_nerve_op_iff _).1 isWeaklyContractible_nerve_of_isFiltered
  have hc : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ nerveMap G) ≫
      posetCone (· ≤ f u) (f u) = posetCone Q u ≫ nerveMap f.monotone.functor.op := by
    apply nerve_join_hom_ext
    · intro y
      rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, posetCone_inl_assoc,
        SSet.const_comp]
      exact congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{v}) ⟶ _).app (op ⦋0⦌) y)
        (ComposableArrows.ext₀ rfl)
    · intro y
      rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, posetCone_inr_assoc]
      exact ComposableArrows.ext₀ rfl
  rw [← Category.assoc, ← hc, Category.assoc]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_op_nerveMap_of_isCofinal_op G hG)
    (posetCone (· ≤ f u) (f u) ≫ F)).1 (isLimitDiagram_posetCone_of_mem F le_rfl)

/-- The cone over any set of elements below `u` is a limit if all values of the diagram on
elements below `u` are final. -/
private theorem isLimitDiagram_posetCone_of_isFinal {C : SSet.{v}} [C.Quasicategory]
    (F : nerve Pᵒᵖ ⟶ C) (Q : P → Prop) {u : P}
    (h : ∀ a ≤ u, IsFinal C (F.app (op ⦋0⦌) (posetOpVertex a))) :
    IsLimitDiagram (posetCone Q u ≫ F) := by
  refine isLimitDiagram_of_forall_isFinal _ fun z ↦ ?_
  rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hx := ConcreteCategory.congr_hom (congr_app (posetCone_inl Q u) (op ⦋0⦌)) x
    have hc : (SSet.const (posetOpVertex u) : (Δ[0] : SSet.{v}) ⟶ _).app (op ⦋0⦌) x =
        posetOpVertex u := by simp
    exact (congrArg (F.app (op ⦋0⦌)) (hx.trans hc)).symm ▸ h u le_rfl
  · have hy := ConcreteCategory.congr_hom (congr_app (posetCone_inr Q u) (op ⦋0⦌)) y
    let a := (nerveEquiv y).unop
    have ha : (nerveMap (posetSubBelowIncl Q u)).app (op ⦋0⦌) y = posetOpVertex a.1 :=
      ComposableArrows.ext₀ rfl
    exact (congrArg (F.app (op ⦋0⦌)) (hy.trans ha)).symm ▸ h a.1 a.2.1

end Cones

/-! ### Diagrams of discrete spaces -/

section Discrete

variable {J : Type (u + 1)} [SmallCategory J]

/-- The diagram of discrete spaces of a functor to types. -/
def discreteSpacesDiagram (F : J ⥤ Type u) : nerve J ⟶ spaces.{u} :=
  ({ app _ := ↾fun c ↦ (c ⋙ F : ComposableArrows (Type u) _)
     naturality _ _ _ := rfl } : nerve J ⟶ nerve (Type u)) ≫ discreteSpaces

/-- The values of `discreteSpacesDiagram F` are the discrete spaces `F.obj j`. -/
theorem discreteSpacesDiagram_vertex (F : J ⥤ Type u) (j : J) :
    (discreteSpacesDiagram F).app (op ⦋0⦌) (nerveVertex j) =
      spaces.ofKan (discreteKan (F.obj j)) := by
  refine Eq.trans ?_ (discreteSpaces_vertex (F.obj j))
  exact congrArg (discreteSpaces.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The path components of an object of `spaces` which equals a discrete space. -/
def discretePointEquiv {y : spaces.{u} _⦋0⦌} {A : Type u} (h : y = spaces.ofKan (discreteKan A)) :
    π₀ (spaces.vertexEquiv y).obj ≃ A :=
  (Equiv.cast (congrArg (fun y ↦ π₀ (spaces.vertexEquiv y).obj) h)).trans (π₀DiscreteKanEquiv A)

/-- The identification of path components is natural in functions. -/
private theorem discretePointEquiv_map {y z : spaces.{u} _⦋0⦌} {A B : Type u}
    (hy : y = spaces.ofKan (discreteKan A)) (hz : z = spaces.ofKan (discreteKan B))
    (φ : A ⟶ B) (e : Edge y z) (he : e.edge = (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (discreteKanFunctor.map φ))) (c : π₀ (spaces.vertexEquiv y).obj) :
    discretePointEquiv hz (mapπ₀ (spacesHom e).hom c) = φ (discretePointEquiv hy c) := by
  subst hy hz
  obtain rfl : e = spacesEdgeOfHom (discreteKanFunctor.map φ) := Edge.ext he
  have h := spacesHom_spacesEdgeOfHom (discreteKanFunctor.map φ)
  refine (congrArg (fun f : discreteKan A ⟶ discreteKan B ↦
    π₀DiscreteKanEquiv B (mapπ₀ f.hom c)) h).trans ?_
  induction c with | _ a
  rfl

/-- The path components of a value of a diagram of discrete spaces. The diagram is given up to an
equation, since the diagram of a sheaf made from `g` equals `g` only propositionally. -/
def discreteSpacesDiagramπ₀Equiv {F : J ⥤ Type u} {g : nerve J ⟶ spaces.{u}}
    (hg : g = discreteSpacesDiagram F) (j : J) :
    π₀ (spaces.vertexEquiv (g.app (op ⦋0⦌) (nerveVertex j))).obj ≃ F.obj j :=
  discretePointEquiv ((congrArg (fun g ↦ g.app (op ⦋0⦌) (nerveVertex j)) hg).trans
    (discreteSpacesDiagram_vertex F j))

/-- On path components the maps of `discreteSpacesDiagram F` are those of `F`. -/
theorem discreteSpacesDiagramπ₀Equiv_map {F : J ⥤ Type u} {g : nerve J ⟶ spaces.{u}}
    (hg : g = discreteSpacesDiagram F) {j k : J} (f : j ⟶ k)
    (c : π₀ (spaces.vertexEquiv (g.app (op ⦋0⦌) (nerveVertex j))).obj) :
    discreteSpacesDiagramπ₀Equiv hg k (mapπ₀ (spacesHom ((nerve.edgeMk f).map g)).hom c) =
      F.map f (discreteSpacesDiagramπ₀Equiv hg j c) := by
  refine discretePointEquiv_map _ _ (F.map f) _ ?_ c
  subst hg
  exact congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Discrete spaces are `0`-truncated objects of `spaces`. -/
theorem isTruncatedObject_ofKan_discreteKan (A : Type u) :
    IsTruncatedObject 0 (spaces.ofKan (discreteKan A)) :=
  (isTruncatedObject_spaces_iff 0 (discreteKan A).obj).2 (isHomotopyTruncated_zero_const A)

/-- The discrete space on a type with one element is a final object of `spaces`. -/
theorem isFinal_ofKan_discreteKan (A : Type u) [Unique A] :
    IsFinal spaces.{u} (spaces.ofKan (discreteKan A)) :=
  (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_spaces_iff (-2) _).2
    (isHomotopyTruncated_of_isTerminal
      (Functor.isTerminalConst _ ((Limits.Types.isTerminalEquivUnique A).symm ‹_›)) _))

end Discrete

/-! ### Skyscraper sheaves -/

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- Membership of `x`, as a monotone map from the open subsets. -/
def memOrderHom (x : X) : Opens X →o ULift.{u + 1} Prop where
  toFun V := ⟨x ∈ V⟩
  monotone' _ _ h := fun hx ↦ h hx

/-- The functor with value `PLift p → A` at a proposition `p`: this is `A` if `p` is true, and a
point if `p` is false. -/
def propPower (A : Type u) : (ULift.{u + 1} Prop)ᵒᵖ ⥤ Type u where
  obj p := PLift p.unop.down → A
  map f := ↾fun s h ↦ s ⟨leOfHom f.unop h.down⟩

/-- The skyscraper presheaf of sets: `A` on the open subsets containing `x`, and a point on the
others. -/
def skyscraperPresheaf (x : X) (A : Type u) : (Opens X)ᵒᵖ ⥤ Type u :=
  (memOrderHom x).monotone.functor.op ⋙ propPower A

/-- The skyscraper presheaf, as a diagram of discrete spaces, is a sheaf. -/
theorem isSheaf_discreteSpacesDiagram_skyscraperPresheaf (x : X) (A : Type u) :
    IsSheaf (discreteSpacesDiagram (skyscraperPresheaf x A)) := by
  intro U S hS
  by_cases hx : x ∈ U
  · refine isLimitDiagram_posetCone_of_monotone (memOrderHom x)
      (discreteSpacesDiagram (propPower A)) ?_ ?_
    · intro b _
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
      exact ⟨V, hS.2.1 V hV, hV, fun _ ↦ hxV⟩
    · intro b _ V₁ _ V₂ _ h₁ _ hb₁ hb₂
      exact ⟨V₁ ⊓ V₂, inf_le_left, inf_le_right, hS.1 inf_le_left h₁, fun h ↦ ⟨hb₁ h, hb₂ h⟩⟩
  · refine isLimitDiagram_posetCone_of_isFinal _ _ fun V hV ↦ ?_
    rw [discreteSpacesDiagram_vertex]
    have : IsEmpty (PLift (x ∈ V)) := ⟨fun h ↦ hx (hV h.down)⟩
    let : Unique (PLift (x ∈ V) → A) := Pi.uniqueOfIsEmpty _
    exact isFinal_ofKan_discreteKan (PLift (x ∈ V) → A)

/-- **The skyscraper sheaf** at `x` with values `A`, as an object of `Shv(X)`. -/
def skyscraperSheaf (x : X) (A : Type u) : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  sheafOfDiagram _ (isSheaf_discreteSpacesDiagram_skyscraperPresheaf x A)

/-- The value of the skyscraper sheaf on `V` is a discrete space. -/
theorem sheafValue_skyscraperSheaf (x : X) (A : Type u) (V : Opens X) :
    sheafValue (skyscraperSheaf x A) V = spaces.ofKan (discreteKan (PLift (x ∈ V) → A)) := by
  rw [sheafValue, skyscraperSheaf, sheafDiagram_sheafOfDiagram]
  exact discreteSpacesDiagram_vertex _ _

/-- The skyscraper sheaf is a `0`-truncated object of `Shv(X)`. -/
theorem isTruncatedObject_skyscraperSheaf (x : X) (A : Type u) :
    IsTruncatedObject 0 (skyscraperSheaf x A) := by
  refine IsTruncatedObject.of_fullSubcategory
    (isTruncatedObject_functionSpaceVertexEquiv _ fun j ↦ ?_)
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective j
  exact (discreteSpacesDiagram_vertex (skyscraperPresheaf x A) j).symm ▸
    isTruncatedObject_ofKan_discreteKan _

/-! ### Morphisms of sheaves on path components -/

section Morphisms

variable {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}

/-- The map of Kan complexes `F(U) ⟶ F(V)` underlying the restriction of `F` to `V ≤ U`. -/
abbrev sheafSectionsRestriction (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {V U : Opens X} (h : V ≤ U) : sheafSections F U ⟶ sheafSections F V :=
  (spacesHom (sheafRestriction F h)).hom

/-- The map of Kan complexes `F(V) ⟶ G(V)` underlying a morphism of sheaves. -/
abbrev sheafSectionsMap (f : SSet.Edge F G) (V : Opens X) : sheafSections F V ⟶ sheafSections G V :=
  (spacesHom (sheafValueMap f V)).hom

end Morphisms

/-- The path components of the sections of the skyscraper sheaf on `V`: they are the elements of `A`
if `x ∈ V`, and there is one component otherwise. -/
def skyscraperSectionsEquiv (x : X) (A : Type u) (V : Opens X) :
    π₀ (sheafSections (skyscraperSheaf x A) V) ≃ (PLift (x ∈ V) → A) :=
  discreteSpacesDiagramπ₀Equiv (F := skyscraperPresheaf x A)
    (sheafDiagram_sheafOfDiagram _ _) (op V)

/-- The restriction maps of the skyscraper sheaf restrict functions. -/
theorem skyscraperSectionsEquiv_restriction (x : X) (A : Type u) {V U : Opens X} (h : V ≤ U)
    (c : π₀ (sheafSections (skyscraperSheaf x A) U)) (hx : PLift (x ∈ V)) :
    skyscraperSectionsEquiv x A V (mapπ₀ (sheafSectionsRestriction (skyscraperSheaf x A) h) c) hx =
      skyscraperSectionsEquiv x A U c ⟨h hx.down⟩ :=
  congrFun (discreteSpacesDiagramπ₀Equiv_map (F := skyscraperPresheaf x A)
    (sheafDiagram_sheafOfDiagram _ _) (homOfLE h).op c) hx

section Cylinder

open scoped MonoidalCategory

/-- A map `K ⊗ Δ[1] ⟶ C` restricts to a commutative square in the homotopy category of `C` over
each edge of `K`. -/
private theorem homMk_comp_eq_of_cylinder {K C : SSet.{v}} {a b : K ⟶ C}
    (H : K ⊗ (Δ[1] : SSet.{v}) ⟶ C)
    (ha : K ◁ stdSimplex.δ 1 ≫ H = CartesianMonoidalCategory.fst _ _ ≫ a)
    (hb : K ◁ stdSimplex.δ 0 ≫ H = CartesianMonoidalCategory.fst _ _ ≫ b)
    {x y : K _⦋0⦌} (e : SSet.Edge x y)
    {vx : SSet.Edge (a.app (op ⦋0⦌) x) (b.app (op ⦋0⦌) x)}
    {vy : SSet.Edge (a.app (op ⦋0⦌) y) (b.app (op ⦋0⦌) y)}
    (hx : H.app (op ⦋1⦌) (K.σ 0 x, SSet.yonedaEquiv (𝟙 _)) = vx.edge)
    (hy : H.app (op ⦋1⦌) (K.σ 0 y, SSet.yonedaEquiv (𝟙 _)) = vy.edge) :
    HomotopyCategory.homMk (e.map a) ≫ HomotopyCategory.homMk vy =
      HomotopyCategory.homMk vx ≫ HomotopyCategory.homMk (e.map b) := by
  let ι : (Δ[1] : SSet.{v}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have hend (i : Fin 2) (g : K ⟶ C)
      (hg : K ◁ stdSimplex.δ i ≫ H = CartesianMonoidalCategory.fst _ _ ≫ g) (s : K _⦋1⦌) :
      H.app (op ⦋1⦌) (s, (Δ[1] : SSet.{v}).σ 0 ((Δ[1] : SSet.{v}).δ i ι)) =
        g.app (op ⦋1⦌) s := by
    let pt : (K ⊗ (Δ[0] : SSet.{v}) : SSet.{v}) _⦋1⦌ :=
      (s, (Δ[0] : SSet.{v}).σ 0 (stdSimplex.obj₀Equiv.symm 0))
    have hpt : ((s, (Δ[1] : SSet.{v}).σ 0 ((Δ[1] : SSet.{v}).δ i ι)) :
        (K ⊗ (Δ[1] : SSet.{v}) : SSet.{v}) _⦋1⦌) = (K ◁ stdSimplex.δ i).app (op ⦋1⦌) pt := by
      refine Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ ?_)
      fin_cases i <;> fin_cases j <;> rfl
    exact (congrArg (H.app (op ⦋1⦌)) hpt).trans
      (ConcreteCategory.congr_hom (congr_app hg (op ⦋1⦌)) pt)
  let T₁ : (K ⊗ (Δ[1] : SSet.{v}) : SSet.{v}) _⦋2⦌ := (K.σ 1 e.edge, (Δ[1] : SSet.{v}).σ 0 ι)
  let T₂ : (K ⊗ (Δ[1] : SSet.{v}) : SSet.{v}) _⦋2⦌ := (K.σ 0 e.edge, (Δ[1] : SSet.{v}).σ 1 ι)
  have h₁₂ : C.δ 2 (H.app _ T₁) = (e.map a).edge :=
    (SSet.δ_naturality_apply H 2 T₁).symm.trans ((congrArg (H.app _) (Prod.ext
      (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) e.edge)
      (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) ι))).trans
        (hend 1 a ha e.edge))
  have h₁₀ : C.δ 0 (H.app _ T₁) = vy.edge :=
    (SSet.δ_naturality_apply H 0 T₁).symm.trans ((congrArg (H.app _) (Prod.ext
      ((SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (by decide) e.edge).trans
        (congrArg (K.σ 0) e.tgt_eq))
      (SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) ι))).trans hy)
  have h₂₂ : C.δ 2 (H.app _ T₂) = vx.edge :=
    (SSet.δ_naturality_apply H 2 T₂).symm.trans ((congrArg (H.app _) (Prod.ext
      ((SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) e.edge).trans
        (congrArg (K.σ 0) e.src_eq))
      (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) ι))).trans hx)
  have h₂₀ : C.δ 0 (H.app _ T₂) = (e.map b).edge :=
    (SSet.δ_naturality_apply H 0 T₂).symm.trans ((congrArg (H.app _) (Prod.ext
      (SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) e.edge)
      (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (by decide) ι))).trans
        (hend 0 b hb e.edge))
  have h₁ : C.δ 1 (H.app _ T₁) = C.δ 1 (H.app _ T₂) :=
    (SSet.δ_naturality_apply H 1 T₁).symm.trans ((congrArg (H.app _) (Prod.ext
      ((SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) e.edge).trans
        (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) e.edge).symm)
      ((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) ι).trans
        (SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) ι).symm))).trans
          (SSet.δ_naturality_apply H 1 T₂))
  let d : SSet.Edge (a.app (op ⦋0⦌) x) (b.app (op ⦋0⦌) y) :=
    Edge.mk (C.δ 1 (H.app _ T₁))
      ((SSet.δ_comp_δ_self_apply (i := (1 : Fin 2)) (H.app _ T₁)).trans
        ((congrArg (C.δ 1) h₁₂).trans (e.map a).src_eq))
      ((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) (H.app _ T₁)).symm.trans
        ((congrArg (C.δ 0) h₁₀).trans vy.tgt_eq))
  exact (HomotopyCategory.homMk_comp_homMk (e₀₂ := d) (Edge.CompStruct.mk _ h₁₂ h₁₀ rfl)).trans
    (HomotopyCategory.homMk_comp_homMk (e₀₂ := d) (Edge.CompStruct.mk _ h₂₂ h₂₀ h₁.symm)).symm

/-- The values of a morphism of diagrams `a ⟶ b` are natural for the edges of the index. -/
theorem functionSpaceEdgeValue_naturality {K C : SSet.{v}} {a b : K ⟶ C}
    (h : SSet.Edge (functionSpaceVertexEquiv K C a) (functionSpaceVertexEquiv K C b))
    {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    HomotopyCategory.homMk (e.map a) ≫ HomotopyCategory.homMk (functionSpaceEdgeValue h y) =
      HomotopyCategory.homMk (functionSpaceEdgeValue h x) ≫ HomotopyCategory.homMk (e.map b) := by
  have hend (i : Fin 2) (g : K ⟶ C) (hg : ((ihom K).obj C).δ i h.edge =
      functionSpaceVertexEquiv K C g) :
      K ◁ stdSimplex.δ i ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm h.edge) =
        CartesianMonoidalCategory.fst _ _ ≫ g := by
    rw [← MonoidalClosed.uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, hg,
      uncurry_functionSpaceVertex]
  have hval (z : K _⦋0⦌) : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm h.edge)).app (op ⦋1⦌)
      (K.σ 0 z, SSet.yonedaEquiv (𝟙 _)) = (functionSpaceEdgeValue h z).edge := by
    have h₂ := congrArg SSet.yonedaEquiv
      (comp_evalAtVertex z (SSet.yonedaEquiv.symm h.edge))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h₂
    have h₁ : ((K.σ 0 z, SSet.yonedaEquiv (𝟙 _)) : (K ⊗ (Δ[1] : SSet.{v}) : SSet.{v}) _⦋1⦌) =
        SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 _)) :=
      Prod.ext (const_app_one (Y := Δ[1]) z (SSet.yonedaEquiv (𝟙 _))).symm rfl
    exact (congrArg _ h₁).trans h₂.symm
  exact homMk_comp_eq_of_cylinder _ (hend 1 a h.src_eq) (hend 0 b h.tgt_eq) e (hval x) (hval y)

end Cylinder

section Morphisms

variable {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}

private theorem homMk_ofEq_eq {C : SSet.{v}} {y z y' z' : C _⦋0⦌} {e e' : SSet.Edge y z}
    (hy : y = y') (hz : z = z') (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    HomotopyCategory.homMk (e.ofEq hy hz) = HomotopyCategory.homMk (e'.ofEq hy hz) := by
  subst hy hz
  exact h

private theorem diagram_eq (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    functionSpaceVertexEquiv _ _ (sheafDiagram F) = F.val :=
  Equiv.apply_symm_apply _ _

/-- A morphism of sheaves as a morphism of diagrams. -/
private def diagramEdge (f : SSet.Edge F G) :
    SSet.Edge (functionSpaceVertexEquiv _ _ (sheafDiagram F))
      (functionSpaceVertexEquiv _ _ (sheafDiagram G)) :=
  (f.map (sheavesOfSpace X spaces.{u}).ι).ofEq (diagram_eq F).symm (diagram_eq G).symm

private theorem sheafValueMap_eq (f : SSet.Edge F G) (V : Opens X) :
    sheafValueMap f V = functionSpaceEdgeValue (diagramEdge f) (posetOpVertex V) :=
  Edge.ext rfl

private theorem homMk_eq_of_diagramEdge {f f' : SSet.Edge F G}
    (h : HomotopyCategory.homMk (diagramEdge f) = HomotopyCategory.homMk (diagramEdge f')) :
    HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary
  exact ff.map_injective (homMk_ofEq_eq (diagram_eq F) (diagram_eq G) h)

private theorem exists_diagramEdge
    (e : SSet.Edge (functionSpaceVertexEquiv _ _ (sheafDiagram F))
      (functionSpaceVertexEquiv _ _ (sheafDiagram G))) :
    ∃ f : SSet.Edge F G, HomotopyCategory.homMk (diagramEdge f) = HomotopyCategory.homMk e := by
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary
  let e' : SSet.Edge F.val G.val := e.ofEq (diagram_eq F) (diagram_eq G)
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (ff.preimage
    (X := HomotopyCategory.mk F) (Y := HomotopyCategory.mk G) (HomotopyCategory.homMk e'))
  refine ⟨f, homMk_ofEq_eq (e' := e') _ _ ?_⟩
  exact (congrArg (mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι).map hf).trans
    (ff.map_preimage _)

/-- Morphisms of sheaves with the same class induce the same maps on path components. -/
theorem mapπ₀_sheafSectionsMap_eq_of_homMk_eq {f f' : SSet.Edge F G}
    (h : HomotopyCategory.homMk f = HomotopyCategory.homMk f') (V : Opens X) :
    mapπ₀ (sheafSectionsMap f V) = mapπ₀ (sheafSectionsMap f' V) := by
  have h' : HomotopyCategory.homMk (diagramEdge f) = HomotopyCategory.homMk (diagramEdge f') :=
    homMk_ofEq_eq _ _ (congrArg (mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι).map h)
  refine mapπ₀_spacesHom_eq_of_homMk_eq ?_
  rw [sheafValueMap_eq, sheafValueMap_eq]
  exact homMk_functionSpaceEdgeValue_eq h' (posetOpVertex V)

end Morphisms

private theorem isTruncatedObject_skyscraper_value (x : X) (A : Type u)
    (j : (nerve (Opens X)ᵒᵖ) _⦋0⦌) :
    IsTruncatedObject 0 ((sheafDiagram (skyscraperSheaf x A)).app (op ⦋0⦌) j) := by
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective j
  have h : (sheafDiagram (skyscraperSheaf x A)).app (op ⦋0⦌) (nerveEquiv.symm j) =
    spaces.ofKan (discreteKan (PLift (x ∈ j.unop) → A)) := sheafValue_skyscraperSheaf x A j.unop
  exact h ▸ isTruncatedObject_ofKan_discreteKan _

/-- The maps on path components induced by a morphism of sheaves commute with restrictions. -/
theorem mapπ₀_sheafSectionsMap_restriction
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : SSet.Edge F G) {V U : Opens X} (h : V ≤ U) (c : π₀ (sheafSections F U)) :
    mapπ₀ (sheafSectionsMap f V) (mapπ₀ (sheafSectionsRestriction F h) c) =
      mapπ₀ (sheafSectionsRestriction G h) (mapπ₀ (sheafSectionsMap f U) c) := by
  have key {x y z : spaces.{u} _⦋0⦌} (e : SSet.Edge x y) (e' : SSet.Edge y z) (c) :
      spacesπ₀.map (HomotopyCategory.homMk e ≫ HomotopyCategory.homMk e') c =
        mapπ₀ (spacesHom e').hom (mapπ₀ (spacesHom e).hom c) :=
    (ConcreteCategory.congr_hom (spacesπ₀.map_comp _ _) c).trans
      ((spacesπ₀_map_homMk e' _).trans (congrArg _ (spacesπ₀_map_homMk e c)))
  have nat : HomotopyCategory.homMk (sheafRestriction F h) ≫
      HomotopyCategory.homMk (sheafValueMap f V) = HomotopyCategory.homMk (sheafValueMap f U) ≫
        HomotopyCategory.homMk (sheafRestriction G h) := by
    rw [sheafValueMap_eq, sheafValueMap_eq]
    exact functionSpaceEdgeValue_naturality (diagramEdge f) (nerve.edgeMk (homOfLE h).op)
  exact (key _ _ c).symm.trans ((congrArg (fun k : HomotopyCategory.mk (sheafValue F U) ⟶
    HomotopyCategory.mk (sheafValue G V) ↦ spacesπ₀.map k c) nat).trans (key _ _ c))

/-- **Morphisms into a skyscraper sheaf, existence.** Let `F` be a sheaf of spaces on `X`. For each
open subset `V` containing `x` let `φ V` be a function from the path components of `F(V)` to `A`,
such that `φ V` of the restriction of a section on `U ⊇ V` is `φ U` of that section. Then there is a
morphism from `F` to the skyscraper sheaf which induces `φ V` for all such `V`. A function on the
vertices of `F(V)` which is constant along edges gives such a `φ V` by `π₀.lift`. -/
theorem exists_edge_skyscraperSheaf (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (x : X) (A : Type u) (φ : ∀ V : Opens X, x ∈ V → π₀ (sheafSections F V) → A)
    (hφ : ∀ ⦃V U : Opens X⦄ (h : V ≤ U) (hx : x ∈ V) (c : π₀ (sheafSections F U)),
      φ V hx (mapπ₀ (sheafSectionsRestriction F h) c) = φ U (h hx) c) :
    ∃ f : SSet.Edge F (skyscraperSheaf x A), ∀ (V : Opens X) (hx : x ∈ V)
      (c : π₀ (sheafSections F V)),
        skyscraperSectionsEquiv x A V (mapπ₀ (sheafSectionsMap f V) c) ⟨hx⟩ = φ V hx c := by
  let T := skyscraperSheaf x A
  have ht (V : Opens X) := (bijective_spacesπ₀_map (x := sheafValue F V)
    (sheafValue_skyscraperSheaf x A V)).2
      fun c ↦ (skyscraperSectionsEquiv x A V).symm fun hx ↦ φ V hx.down c
  choose t ht using ht
  have ht' (V : Opens X) (c) : skyscraperSectionsEquiv x A V (spacesπ₀.map (t V) c) =
      fun hx ↦ φ V hx.down c :=
    (congrArg (skyscraperSectionsEquiv x A V) (congrFun (ht V) c)).trans
      (Equiv.apply_symm_apply _ _)
  have nat {V U : Opens X} (h : V ≤ U) : HomotopyCategory.homMk (sheafRestriction F h) ≫ t V =
      t U ≫ HomotopyCategory.homMk (sheafRestriction T h) := by
    refine (bijective_spacesπ₀_map (sheafValue_skyscraperSheaf x A V)).1 (funext fun c ↦
      (skyscraperSectionsEquiv x A V).injective (funext fun hx ↦ ?_))
    have h₁ : spacesπ₀.map (HomotopyCategory.homMk (sheafRestriction F h) ≫ t V) c =
        spacesπ₀.map (t V) (mapπ₀ (sheafSectionsRestriction F h) c) :=
      (ConcreteCategory.congr_hom (spacesπ₀.map_comp (HomotopyCategory.homMk
        (sheafRestriction F h)) (t V)) c).trans
          (congrArg (fun d : π₀ (sheafSections F V) ↦ spacesπ₀.map (t V) d)
            (spacesπ₀_map_homMk (sheafRestriction F h) c))
    have h₂ : spacesπ₀.map (t U ≫ HomotopyCategory.homMk (sheafRestriction T h)) c =
        mapπ₀ (sheafSectionsRestriction T h) (spacesπ₀.map (t U) c) :=
      (ConcreteCategory.congr_hom (spacesπ₀.map_comp (t U) (HomotopyCategory.homMk
        (sheafRestriction T h))) c).trans (spacesπ₀_map_homMk (sheafRestriction T h) _)
    refine (congrFun ((congrArg _ h₁).trans (ht' V _)) hx).trans ((hφ h hx.down c).trans ?_)
    refine Eq.trans ?_ (congrFun (congrArg (skyscraperSectionsEquiv x A V) h₂) hx).symm
    refine Eq.trans ?_ (skyscraperSectionsEquiv_restriction x A h _ hx).symm
    exact (congrFun (ht' U c) _).symm
  -- A vertex of the nerve is an open subset only up to an equation.
  let a := sheafDiagram F
  let b := sheafDiagram T
  have hs (j) : ∃ s : HomotopyCategory.mk (a.app (op ⦋0⦌) j) ⟶ HomotopyCategory.mk (b.app _ j),
      ∀ (V : Opens X) (hj : posetOpVertex V = j), s = hj ▸ t V := by
    obtain ⟨⟨V⟩, rfl⟩ := nerveEquiv.symm.surjective j
    refine ⟨t V, fun W hj ↦ ?_⟩
    obtain rfl : W = V := op_injective (nerveEquiv.symm.injective hj)
    rfl
  choose s hs using hs
  obtain ⟨e, he⟩ := exists_edge_functionSpace_of_natural a b
    (isTruncatedObject_skyscraper_value x A) s (by
      intro j k e
      obtain ⟨⟨U⟩, rfl⟩ := nerveEquiv.symm.surjective j
      obtain ⟨⟨V⟩, rfl⟩ := nerveEquiv.symm.surjective k
      obtain ⟨i, rfl⟩ := nerve.edgeMk_surjective e
      exact (congrArg (_ ≫ ·) (hs _ V rfl)).trans ((nat (leOfHom i.unop)).trans
        (congrArg (· ≫ _) (hs _ U rfl)).symm))
  obtain ⟨f, hf⟩ := exists_diagramEdge e
  refine ⟨f, fun V hx c ↦ ?_⟩
  have h : HomotopyCategory.homMk (sheafValueMap f V) = t V := by
    rw [sheafValueMap_eq]
    exact (homMk_functionSpaceEdgeValue_eq hf (posetOpVertex V)).trans ((he _).trans (hs _ V rfl))
  have hc : mapπ₀ (sheafSectionsMap f V) c = spacesπ₀.map (t V) c :=
    h ▸ (spacesπ₀_map_homMk (sheafValueMap f V) c).symm
  exact congrFun ((congrArg _ hc).trans (ht' V c)) ⟨hx⟩

/-- **Morphisms into a skyscraper sheaf, uniqueness.** Two morphisms from a sheaf of spaces to the
skyscraper sheaf at `x` have the same homotopy class exactly when they induce the same functions on
the path components of the sections on every open subset containing `x`. -/
theorem homMk_eq_iff_skyscraperSheaf {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {x : X} {A : Type u} {f f' : SSet.Edge F (skyscraperSheaf x A)} :
    HomotopyCategory.homMk f = HomotopyCategory.homMk f' ↔
      ∀ V : Opens X, x ∈ V → mapπ₀ (sheafSectionsMap f V) = mapπ₀ (sheafSectionsMap f' V) := by
  refine ⟨fun h V _ ↦ mapπ₀_sheafSectionsMap_eq_of_homMk_eq h V, fun h ↦ ?_⟩
  refine homMk_eq_of_diagramEdge (homMk_eq_of_functionSpaceEdgeValue
    (isTruncatedObject_skyscraper_value x A) fun j ↦ ?_)
  obtain ⟨⟨V⟩, rfl⟩ := nerveEquiv.symm.surjective j
  change HomotopyCategory.homMk (functionSpaceEdgeValue (diagramEdge f) (posetOpVertex V)) =
    HomotopyCategory.homMk (functionSpaceEdgeValue (diagramEdge f') (posetOpVertex V))
  rw [← sheafValueMap_eq, ← sheafValueMap_eq]
  refine (bijective_spacesπ₀_map (sheafValue_skyscraperSheaf x A V)).1 (funext fun c ↦ ?_)
  refine (spacesπ₀_map_homMk _ c).trans (Eq.trans ?_ (spacesπ₀_map_homMk _ c).symm)
  by_cases hx : x ∈ V
  · exact congrFun (h V hx) c
  · have : IsEmpty (PLift (x ∈ V)) := ⟨fun h ↦ hx h.down⟩
    exact (skyscraperSectionsEquiv x A V).injective (Subsingleton.elim _ _)

end

end HigherToposTheory
