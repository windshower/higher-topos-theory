module

public import HigherToposTheory.Chapter1.WeakContractibility
public import Mathlib.Data.Finset.NAry
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopicMorphisms

/-!
# Upper-closed families of finite simplex subsets

[HTT Lemma 5.5.9.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=542).
For a contractible Kan complex, a degreewise upper-closed family of nonempty
finite simplex subsets over a standard simplex is weakly contractible if its
projection is surjective.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Classical Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory

noncomputable section

universe u

/-- Nonempty finite subsets, with direct image on functions. -/
def nonemptyFiniteSubsetFunctor : Type u ⥤ Type u where
  obj A := {s : Finset A // s.Nonempty}
  map {A B} f := ↾fun s ↦ by
    classical
    exact ⟨s.val.image f, s.property.image f⟩
  map_id A := by
    classical
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact Finset.image_id
  map_comp {A B C} f g := by
    classical
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change s.val.image (g ∘ f : A → C) = (s.val.image (f : A → B)).image (g : B → C)
    rw [Finset.image_image]

/-- Lurie's `M(K)`: the nonempty finite subsets of simplices in each degree. -/
def finiteSimplexSubsets (K : SSet.{u}) : SSet.{u} :=
  K ⋙ nonemptyFiniteSubsetFunctor

namespace FiniteSimplexSubsets

set_option backward.isDefEq.respectTransparency false

/-- Membership in the family is preserved by enlarging the finite collection
with its base simplex fixed. -/
def IsUpperClosed {K : SSet.{u}} {n : ℕ} (X : (finiteSimplexSubsets K ⊗ Δ[n]).Subcomplex) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (s t : (finiteSimplexSubsets K).obj d) (z : (Δ[n] : SSet.{u}).obj d),
    s.val ⊆ t.val → (s, z) ∈ X.obj d → (t, z) ∈ X.obj d

/-- The original second projection restricted to the given subcomplex. -/
def projection {K : SSet.{u}} {n : ℕ} (X : (finiteSimplexSubsets K ⊗ Δ[n]).Subcomplex) :
    X.toSSet ⟶ Δ[n] :=
  X.ι ≫ snd _ _

private abbrev I : SSet.{u} := coherentIso
private abbrev start (A : SSet.{u}) : A ⟶ A ⊗ I := (coherentIsoCylinder A).i₀
private abbrev finish (A : SSet.{u}) : A ⟶ A ⊗ I := (coherentIsoCylinder A).i₁

private abbrev endpointSimplex (d : SimplexCategoryᵒᵖ) (x : I.{u} _⦋0⦌) : I.obj d :=
  (SSet.const x : (Δ[0] : SSet.{u}) ⟶ I).app d (stdSimplex.const 0 0 d)

/-- One coherent-interval interpolation between the two original projections. -/
private theorem exists_interpolation (K : SSet.{u}) [K.KanComplex]
    (hK : IsWeaklyContractible K) :
    ∃ h : (K ⊗ K) ⊗ I ⟶ K,
      start (K ⊗ K) ≫ h = fst K K ∧ finish (K ⊗ K) ≫ h = snd K K := by
  let c := coherentIsoCylinder (K ⊗ K)
  let f := coprod.desc (fst K K) (snd K K)
  have hm : Mono (coprod.desc c.i₀ c.i₁) := c.mono_desc
  let t := SSet.stdSimplex.isTerminalObj₀.from K
  have ht := (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex K).2 hK
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  let : HasLiftingProperty (coprod.desc c.i₀ c.i₁) t := ht _ hm
  let sq : CommSq f (coprod.desc c.i₀ c.i₁) t (SSet.stdSimplex.isTerminalObj₀.from _) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨sq.lift, ?_, ?_⟩
  · simpa only [← Category.assoc, coprod.inl_desc, f] using
      congrArg (coprod.inl ≫ ·) sq.fac_left
  · simpa only [← Category.assoc, coprod.inr_desc, f] using
      congrArg (coprod.inr ≫ ·) sq.fac_left

private def interpolate {K : SSet.{u}} (h : (K ⊗ K) ⊗ I ⟶ K)
    {d : SimplexCategoryᵒᵖ} (s t : (finiteSimplexSubsets K).obj d) (a : I.obj d) :
    (finiteSimplexSubsets K).obj d := by
  classical
  exact ⟨s.val ∪ Finset.image₂ (fun x y ↦ h.app d ((x, y), a)) s.val t.val,
    s.property.mono Finset.subset_union_left⟩

private theorem interpolate_map {K : SSet.{u}} (h : (K ⊗ K) ⊗ I ⟶ K)
    {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e) (s t : (finiteSimplexSubsets K).obj d) (i : I.obj d) :
    (finiteSimplexSubsets K).map a (interpolate h s t i) =
      interpolate h ((finiteSimplexSubsets K).map a s) ((finiteSimplexSubsets K).map a t)
        (I.map a i) := by
  classical
  apply Subtype.ext
  change (s.val ∪ Finset.image₂ (fun x y ↦ h.app d ((x, y), i)) s.val t.val).image (K.map a) =
    s.val.image (K.map a) ∪ Finset.image₂ (fun x y ↦ h.app e ((x, y), I.map a i))
      (s.val.image (K.map a)) (t.val.image (K.map a))
  rw [Finset.image_union]
  congr 1
  apply Finset.image_image₂_distrib
  intro x y
  exact (congrArg (fun g : ((K ⊗ K) ⊗ I).obj d ⟶ K.obj e ↦ g ((x, y), i))
    (h.naturality a)).symm

private theorem interpolate_start {K : SSet.{u}} {h : (K ⊗ K) ⊗ I ⟶ K}
    (h₀ : start (K ⊗ K) ≫ h = fst K K) {d : SimplexCategoryᵒᵖ}
    (s t : (finiteSimplexSubsets K).obj d) :
    interpolate h s t (endpointSimplex d coherentIso.x₀) = s := by
  classical
  apply Subtype.ext
  have hf (x y : K.obj d) : h.app d ((x, y), endpointSimplex d coherentIso.x₀) = x :=
    congrArg (fun f : K ⊗ K ⟶ K ↦ f.app d (x, y)) h₀
  change s.val ∪ Finset.image₂ (fun x y ↦ h.app d ((x, y), endpointSimplex d coherentIso.x₀))
    s.val t.val = s.val
  simp only [hf, Finset.image₂_left t.property, Finset.union_self]

private theorem interpolate_finish {K : SSet.{u}} {h : (K ⊗ K) ⊗ I ⟶ K}
    (h₁ : finish (K ⊗ K) ≫ h = snd K K) {d : SimplexCategoryᵒᵖ}
    (s t : (finiteSimplexSubsets K).obj d) :
    (interpolate h s t (endpointSimplex d coherentIso.x₁)).val = s.val ∪ t.val := by
  have hf (x y : K.obj d) : h.app d ((x, y), endpointSimplex d coherentIso.x₁) = y :=
    congrArg (fun f : K ⊗ K ⟶ K ↦ f.app d (x, y)) h₁
  change s.val ∪ Finset.image₂ (fun x y ↦ h.app d ((x, y), endpointSimplex d coherentIso.x₁))
    s.val t.val = s.val ∪ t.val
  simp only [hf, Finset.image₂_right s.property]

private def unionHomotopy {K : SSet.{u}} {n : ℕ}
    {X : (finiteSimplexSubsets K ⊗ Δ[n]).Subcomplex} (hX : IsUpperClosed X)
    (h : (K ⊗ K) ⊗ I ⟶ K) (f g : X.toSSet ⟶ X.toSSet) : X.toSSet ⊗ I ⟶ X.toSSet where
  app d := ↾fun x ↦
    let s := (f.app d x.1).val
    let t := (g.app d x.1).val
    ⟨(interpolate h s.1 t.1 x.2, s.2),
      hX d _ _ _ Finset.subset_union_left (f.app d x.1).property⟩
  naturality {d e} a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, i⟩
    have hf : f.app e (X.toSSet.map a x) = X.toSSet.map a (f.app d x) :=
      congrArg (fun k : X.toSSet.obj d ⟶ X.toSSet.obj e ↦ k x) (f.naturality a)
    have hg : g.app e (X.toSSet.map a x) = X.toSSet.map a (g.app d x) :=
      congrArg (fun k : X.toSSet.obj d ⟶ X.toSSet.obj e ↦ k x) (g.naturality a)
    apply Subtype.ext
    apply Prod.ext
    · change interpolate h (f.app e (X.toSSet.map a x)).val.1 (g.app e (X.toSSet.map a x)).val.1
          (I.map a i) =
        (finiteSimplexSubsets K).map a (interpolate h (f.app d x).val.1 (g.app d x).val.1 i)
      rw [hf, hg]
      exact (interpolate_map h a _ _ i).symm
    · change (f.app e (X.toSSet.map a x)).val.2 = (Δ[n] : SSet.{u}).map a (f.app d x).val.2
      exact congrArg (fun z : X.toSSet.obj e ↦ z.val.2) hf

private theorem unionHomotopy_start {K : SSet.{u}} {n : ℕ}
    {X : (finiteSimplexSubsets K ⊗ Δ[n]).Subcomplex} (hX : IsUpperClosed X)
    {h : (K ⊗ K) ⊗ I ⟶ K} (h₀ : start (K ⊗ K) ≫ h = fst K K)
    (f g : X.toSSet ⟶ X.toSSet) :
    start X.toSSet ≫ unionHomotopy hX h f g = f := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact Subtype.ext (Prod.ext (interpolate_start h₀ (f.app d x).val.1 (g.app d x).val.1) rfl)

private theorem unionHomotopy_finish_swap {K : SSet.{u}} {n : ℕ}
    {X : (finiteSimplexSubsets K ⊗ Δ[n]).Subcomplex} (hX : IsUpperClosed X)
    {h : (K ⊗ K) ⊗ I ⟶ K} (h₁ : finish (K ⊗ K) ≫ h = snd K K)
    (f g : X.toSSet ⟶ X.toSSet) (he : f ≫ projection X = g ≫ projection X) :
    finish X.toSSet ≫ unionHomotopy hX h f g = finish X.toSSet ≫ unionHomotopy hX h g f := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    let s := (f.app d x).val.1
    let t := (g.app d x).val.1
    exact (interpolate_finish h₁ s t).trans
      ((Finset.union_comm _ _).trans (interpolate_finish h₁ t s).symm)
  · exact congrArg (fun k : X.toSSet ⟶ Δ[n] ↦ k.app d x) he

private theorem map_eq_of_intervalHomotopy {A B : SSet.{u}} (h : A ⊗ I ⟶ B) :
    toKanHomotopyCategory.map (start A ≫ h) = toKanHomotopyCategory.map (finish A ≫ h) := by
  let F := toKanHomotopyCategory
  let c := coherentIsoCylinder A
  let : I.KanComplex := coherentIso_kanComplex
  have htriv : trivialKanFibrations c.r :=
    trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible A I coherentIso_isWeaklyContractible
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  let : IsIso (F.map c.r) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ htriv))
  have hin : F.map c.i₀ = F.map c.i₁ := by
    apply (cancel_mono (F.map c.r)).1
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, c.i₀_comp_r, c.i₁_comp_r]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact congrArg (· ≫ F.map h) hin

/-- The actual projection of the family is inverted in the Kan homotopy
category. A lift of the identity simplex gives its inverse there. -/
theorem isIso_map_projection {K : SSet.{u}} [K.KanComplex] (hK : IsWeaklyContractible K) {n : ℕ}
    (X : (finiteSimplexSubsets K ⊗ Δ[n]).Subcomplex) (hX : IsUpperClosed X)
    (hp : ∀ d, Function.Surjective ((projection X).app d)) :
    IsIso (toKanHomotopyCategory.map (projection X)) := by
  let p := projection X
  obtain ⟨x, hx⟩ := hp (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  let s : (Δ[n] : SSet.{u}) ⟶ X.toSSet := SSet.yonedaEquiv.symm x
  have hs : s ≫ p = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change p.app _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) = _
    rw [Equiv.apply_symm_apply]
    exact hx
  obtain ⟨h, h₀, h₁⟩ := exists_interpolation K hK
  let f : X.toSSet ⟶ X.toSSet := 𝟙 _
  let g := p ≫ s
  have he : f ≫ p = g ≫ p := by
    change (𝟙 _) ≫ p = (p ≫ s) ≫ p
    rw [Category.id_comp, Category.assoc, hs, Category.comp_id]
  have hfg := map_eq_of_intervalHomotopy (unionHomotopy hX h f g)
  have hgf := map_eq_of_intervalHomotopy (unionHomotopy hX h g f)
  rw [unionHomotopy_start hX h₀] at hfg hgf
  rw [unionHomotopy_finish_swap hX h₁ f g he] at hfg
  have hsplit : toKanHomotopyCategory.map f = toKanHomotopyCategory.map g := hfg.trans hgf.symm
  refine ⟨⟨toKanHomotopyCategory.map s, ?_, ?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp]
    exact hsplit.symm.trans (CategoryTheory.Functor.map_id _ _)
  · rw [← CategoryTheory.Functor.map_comp, hs, CategoryTheory.Functor.map_id]

/-- HTT Lemma 5.5.9.13 for the supplied upper-closed subcomplex and its
original surjective projection to the simplex. -/
theorem isWeaklyContractible {K : SSet.{u}} [K.KanComplex] (hK : IsWeaklyContractible K) {n : ℕ}
    (X : (finiteSimplexSubsets K ⊗ Δ[n]).Subcomplex) (hX : IsUpperClosed X)
    (hp : ∀ d, Function.Surjective ((projection X).app d)) :
    IsWeaklyContractible X.toSSet :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (isIso_map_projection hK X hX hp))).2 (simplicialGeometricWeakEquivalences_stdSimplex _)

end FiniteSimplexSubsets

end

end HigherToposTheory
