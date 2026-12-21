module

public import HigherToposTheory.Chapter1.CoherentTriangleHom
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.OrdinalStraightening
public import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter1.CoherentPosetHom
public import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Max
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import all HigherToposTheory.Chapter2.OrdinalStraightening

/-!
# The augmentation of the coherent ordinal

[HTT Remark 1.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=39).
The direct path is the least element of each nonempty path poset. The
augmentation collapses its nerve to the unique ordinary arrow. The same
augmentation labels the straightening construction of HTT Lemma 2.2.3.1.
-/

public section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherToposTheory

open SimplicialThickening
open LeanFormalizations.Quasicategories.SimplicialComponents

noncomputable section

variable {J : Type u} [LinearOrder J]

/-- Read a chain from left to right, composing the actual endpoint paths in the
ordinal thickening. The singleton chain is the identity. -/
inductive ThickeningEndpointComposite :
    {x y : SimplicialThickening J} → List J → (x ⟶ y) → Prop where
| single (x : SimplicialThickening J) : ThickeningEndpointComposite [x.as] (𝟙 x)
| appendLast {x y z : SimplicialThickening J} {chain : List J} {p : x ⟶ y}
    (initialChain : ThickeningEndpointComposite chain p) (h : y.as < z.as) :
      ThickeningEndpointComposite (chain ++ [z.as])
        (p ≫ (thickeningEndpointPath y.as z.as h.le : y ⟶ z))

/-- The composite contains exactly the vertices of its chain, in strict increasing order. -/
theorem ThickeningEndpointComposite.chain_spec {x y : SimplicialThickening J} {chain : List J}
    {p : x ⟶ y} (h : ThickeningEndpointComposite chain p) :
    chain.Pairwise (· < ·) ∧ ∀ t, t ∈ chain ↔ t ∈ p.I := by
  induction h with
  | single =>
      simp [SimplicialThickening.id_I]
  | @appendLast y z chain p _ hyz ih =>
      refine ⟨List.pairwise_append.2 ⟨ih.1, by simp, ?_⟩, ?_⟩
      · intro t ht b hb
        rw [List.mem_singleton] at hb
        subst b
        exact (p.le_right t ((ih.2 t).1 ht)).trans_lt hyz
      · intro t
        simp only [List.mem_append, List.mem_singleton, SimplicialThickening.comp_I,
          Set.mem_union, thickeningEndpointPath, Set.mem_insert_iff, Set.mem_singleton_iff,
          ih.2]
        constructor
        · exact Or.imp_right Or.inr
        · rintro (ht | rfl | rfl)
          · exact Or.inl ht
          · exact Or.inl p.right
          · exact Or.inr rfl

/-- In a finite ordinal every path is the composite of the endpoint paths between
successive entries of its unique strictly increasing chain. -/
theorem thickeningEndpointComposite_existsUnique [Finite J] {x y : SimplicialThickening J}
    (p : x ⟶ y) : ∃! chain, ThickeningEndpointComposite chain p := by
  classical
  have exists_chain (N : ℕ) (x y : SimplicialThickening J) (p : x ⟶ y)
      (hp : (Set.toFinite p.I).toFinset.card ≤ N) :
      ∃ chain, ThickeningEndpointComposite chain p := by
    induction N generalizing x y with
    | zero =>
        have hn : 0 < (Set.toFinite p.I).toFinset.card :=
          Finset.card_pos.2 ⟨x.as, (Set.Finite.mem_toFinset _).2 p.left⟩
        exact (Nat.not_lt_zero _ (hn.trans_le hp)).elim
    | succ N ih =>
        by_cases hxy : x = y
        · subst y
          have hId : p = 𝟙 x := (inferInstance : Subsingleton (SimplicialThickening.Path x.as x.as)).elim p (𝟙 x)
          exact ⟨[x.as], hId.symm ▸ .single x⟩
        have hlt : x.as < y.as :=
          (SimplicialThickening.Path.le p).lt_of_ne (fun h ↦ hxy (by cases x; cases y; congr))
        let support := (Set.toFinite p.I).toFinset
        let earlier := support.erase y.as
        have hx : x.as ∈ earlier :=
          Finset.mem_erase.2 ⟨hlt.ne, (Set.Finite.mem_toFinset _).2 p.left⟩
        let m : SimplicialThickening J := ⟨earlier.max' ⟨_, hx⟩⟩
        have hm : m.as ∈ earlier := Finset.max'_mem earlier ⟨_, hx⟩
        have hm_lt : m.as < y.as := by
          obtain ⟨hne, hp_mem⟩ := Finset.mem_erase.1 hm
          exact (p.le_right _ ((Set.Finite.mem_toFinset _).1 hp_mem)).lt_of_ne hne
        let q : x ⟶ m :=
          { I := earlier
            left := hx
            right := hm
            left_le := fun t ht ↦ p.left_le t ((Set.Finite.mem_toFinset _).1
              (Finset.mem_of_mem_erase ht))
            le_right := fun t ht ↦ Finset.le_max' _ t ht }
        have hq_support : (Set.toFinite q.I).toFinset = earlier := by
          ext t
          exact (Set.Finite.mem_toFinset _)
        have hq : (Set.toFinite q.I).toFinset.card ≤ N := by
          rw [hq_support]
          exact Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem
            ((Set.Finite.mem_toFinset _).2 p.right)).trans_le hp)
        obtain ⟨chain, hchain⟩ := ih x m q hq
        have hcomp : q ≫ (thickeningEndpointPath m.as y.as hm_lt.le : m ⟶ y) = p := by
          apply SimplicialThickening.Path.ext
          ext t
          change (t ∈ earlier ∨ t ∈ ({m.as, y.as} : Set J)) ↔ t ∈ p.I
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (ht | rfl | rfl)
            · exact (Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase ht)
            · exact (Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase hm)
            · exact p.right
          · intro ht
            by_cases hty : t = y.as
            · exact Or.inr (Or.inr hty)
            · exact Or.inl (Finset.mem_erase.2 ⟨hty, (Set.Finite.mem_toFinset _).2 ht⟩)
        exact ⟨chain ++ [y.as], hcomp ▸ hchain.appendLast hm_lt⟩
  obtain ⟨chain, hchain⟩ := exists_chain _ x y p (Nat.le_refl _)
  refine ⟨chain, hchain, fun other hother ↦ ?_⟩
  exact hother.chain_spec.1.eq_of_mem_iff hchain.chain_spec.1
    (fun t ↦ (hother.chain_spec.2 t).trans (hchain.chain_spec.2 t).symm)

open scoped Simplicial

/-- The description of increasing composites holds on the literal vertices of
the mapping simplicial set. -/
theorem thickeningEndpointComposite_vertex_existsUnique [Finite J]
    {x y : SimplicialThickening J} (v : (nerve (SimplicialThickening.Path x.as y.as)) _⦋0⦌) :
    ∃! chain, ThickeningEndpointComposite (x := x) (y := y) chain (nerveEquiv v) :=
  thickeningEndpointComposite_existsUnique (nerveEquiv v)

/-- A forward Hom of the thickening contracts by the least path, which consists of
just its endpoints. -/
theorem thickeningHom_isWeaklyContractible (x y : SimplicialThickening J) (h : x.as ≤ y.as) :
    IsWeaklyContractible (x ⟶[SSet.{u}] y) := by
  change IsWeaklyContractible (nerve (SimplicialThickening.Path x.as y.as))
  apply isWeaklyContractible_nerve_of_isInitial (c := thickeningEndpointPath x.as y.as h)
  refine IsInitial.ofUniqueHom (fun p ↦ InducedCategory.homMk (homOfLE ?_))
    (fun _ _ ↦ Subsingleton.elim _ _)
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact p.left
  · exact Set.mem_singleton_iff.mp ht ▸ p.right

/-- The actual augmentation is the unique enriched functor fixing the ordinal objects. -/
theorem thickeningToOrdinal_unique
    (F : EnrichedCat.of SSet.{u} (SimplicialThickening J) ⟶ discreteSimplicialCategory (Cat.of J))
    (hF : ∀ x : SimplicialThickening J, F.obj x = x.as) :
    F = thickeningToOrdinal J :=
  discreteOrdinal_hom_ext (fun x ↦ (hF x).trans (thickeningToOrdinal_obj J x).symm)

/-- In every simplicial degree, the augmentation sends a chain of paths to the
ordinary arrow with those endpoints. -/
theorem thickeningToOrdinal_map_app (x y : SimplicialThickening J)
    (d : SimplexCategoryᵒᵖ) (p : (nerve (SimplicialThickening.Path x.as y.as)).obj d) :
    ((thickeningToOrdinal J).map x y).app d p =
      @homOfLE J _ _ _ (by
        rw [thickeningToOrdinal_obj, thickeningToOrdinal_obj]
        exact (p.obj 0).le) :=
  (discreteOrdinalHomSubsingleton _ _ d).elim _ _

/-- The original map of mapping simplicial sets is a weak homotopy equivalence
for every pair of objects, including when both Homs are empty. -/
theorem thickeningToOrdinal_map_weakEquivalence (x y : SimplicialThickening J) :
    simplicialGeometricWeakEquivalences ((thickeningToOrdinal J).map x y) := by
  let F := thickeningToOrdinal J
  by_cases h : x.as ≤ y.as
  · have hF : (show J from F.obj x) ≤ F.obj y :=
      (thickeningToOrdinal_obj J x).symm ▸ (thickeningToOrdinal_obj J y).symm ▸ h
    -- Use the map from the discrete Hom to the point to cancel the target.
    let q := stdSimplex.isTerminalObj₀.from (F.obj x ⟶[SSet.{u}] F.obj y)
    have : IsIso q := isIso_of_isTerminal (discreteOrdinalHomTerminal hF) stdSimplex.isTerminalObj₀ _
    apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso (F.map x y) q).1
    rw [stdSimplex.isTerminalObj₀.hom_ext (F.map x y ≫ q) (stdSimplex.isTerminalObj₀.from _)]
    exact thickeningHom_isWeaklyContractible x y h
  · have hF : (show J from F.obj y) < F.obj x :=
      (thickeningToOrdinal_obj J y).symm ▸ (thickeningToOrdinal_obj J x).symm ▸ lt_of_not_ge h
    have : IsIso (F.map x y) :=
      isIso_of_isInitial (simplicialThickening_isInitial_of_lt x y (lt_of_not_ge h))
        (discreteOrdinalHomInitial hF) _
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance

/-- HTT Remark 1.1.5.2. The object-preserving augmentation to the discretely
enriched ordinal is an equivalence of simplicial categories. -/
theorem thickeningToOrdinal_isGeometricEquivalence (J : Type u) [LinearOrder J] :
    SimplicialFunctor.IsGeometricEquivalence (thickeningToOrdinal J) := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  refine ⟨fun x y ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · exact Localization.inverts _ _ _ (thickeningToOrdinal_map_weakEquivalence x y)
  · exact ⟨of
      (⟨y⟩ : SimplicialThickening J), ⟨eqToIso (thickeningToOrdinal_obj J ⟨y⟩)⟩⟩

/-- The same conclusion for the canonical augmentation from the Book's native realization
of the actual standard simplex. -/
theorem coherentRealizationOrdinalAugmentation_isGeometricEquivalence (n : ℕ) :
    SimplicialFunctor.IsGeometricEquivalence (coherentRealizationOrdinalAugmentation.{u} n) := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  let e : coherentRealization.obj (Δ[n] : SSet.{u}) ≅
      EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) :=
    coherentRealizationStdSimplexIso.app ⦋n⦌
  let F := thickeningToOrdinal (ULift.{u} (Fin (n + 1)))
  have hF := (SimplicialFunctor.isGeometricEquivalence_iff F).1
    (thickeningToOrdinal_isGeometricEquivalence _)
  refine ⟨fun x y ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · let Q := simplicialGeometricWeakEquivalences.Q
    change IsIso (Q.map (e.hom.map x y ≫ F.map (e.hom.obj x) (e.hom.obj y)))
    have := EndpointChain.homMap_isIso e x y
    have := hF.1 (e.hom.obj x) (e.hom.obj y)
    rw [Q.map_comp]
    infer_instance
  · let a : SimplicialThickening (ULift.{u} (Fin (n + 1))) := ⟨y⟩
    have h : e.hom.obj (e.inv.obj a) = a :=
      congrArg (fun G : EnrichedFunctor SSet.{u} _ _ ↦ G.obj a) e.inv_hom_id
    exact ⟨of (e.inv.obj a), ⟨eqToIso (show F.obj (e.hom.obj (e.inv.obj a)) = y from
      (congrArg F.obj h).trans (thickeningToOrdinal_obj _ a))⟩⟩

end

end HigherToposTheory
