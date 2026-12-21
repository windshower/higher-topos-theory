module

public import HigherToposTheory.Chapter7.ConstantSimplicialPresheaves
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Instances.Real.Lemmas

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Homotopy sheaves and degreewise sheaves

[HTT Warning 7.1.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=713) compares two
conditions on a simplicial presheaf `F` on a space: `F` may be a sheaf in the homotopical sense,
and `F` may be a simplicial object in sheaves of sets. We give an example of each condition
without the other. Both examples have Kan complexes as values, so they are projectively fibrant
and the homotopical condition is the strict form of the one in the book. It is not compared here
with membership in an ∞-category of sheaves. The case of constant simplicial sets, where the
conditions agree, is `isSimplicialPresheafSheaf_iff_degreewise_isSheafFor_of_constantValues`.

Let `E A` be the simplicial set whose `n`-simplices are all `(n + 1)`-tuples in a set `A`. It is
a Kan complex, contractible when `A` is nonempty and empty otherwise. For a presheaf of sets `A`
we apply `E` objectwise. In degree `n` this gives the presheaf `A ^ (n + 1)`, which is a sheaf
when `A` is one. The homotopical condition only sees where `A` has elements
(`isSimplicialPresheafSheaf_tuplePresheaf_iff`): for each covering sieve of `U`, if `A` is
nonempty on every member of the sieve then `A(U)` is nonempty.

* On the real line let `A` be the sheaf of continuous functions to `Bool` with value `true` at `0`
  and `false` at `1` where these points lie in the domain. It has sections away from `0` and away
  from `1`, but none on the line. So `E A` is a sheaf of sets in every degree and is not a
  homotopy sheaf.
* On the discrete space `Bool` let `A` be the presheaf of constant functions to `Bool`. All its
  values are nonempty, so `E A` is a homotopy sheaf. In degree zero it is `A`, which is not a
  sheaf of sets.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet TopologicalSpace
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The simplicial set of all tuples in a set, functorially in the set. Mathlib has the same
simplices in `nerve (Codiscrete A)`. -/
@[expose] def tupleSimplicialSet : Type u ⥤ SSet.{u} where
  obj A :=
    { obj n := Fin (n.unop.len + 1) → A
      map f := ↾fun x ↦ x ∘ f.unop.toOrderHom }
  map g := { app _ := ↾fun x ↦ g ∘ x }

section Tuples

variable {A : Type u}

private theorem tuple_vertex {K : SSet.{u}} (f : K ⟶ tupleSimplicialSet.obj A)
    (n : SimplexCategoryᵒᵖ) (x : K.obj n) (i : Fin (n.unop.len + 1)) :
    (f.app n x : Fin (n.unop.len + 1) → A) i =
      (f.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op x) : Fin 1 → A) 0 :=
  (congrFun (f.naturality_apply (SimplexCategory.const ⦋0⦌ n.unop i).op x) 0).symm

private theorem tuple_ext {K : SSet.{u}} {f g : K ⟶ tupleSimplicialSet.obj A}
    (h : ∀ x : K _⦋0⦌, (f.app (op ⦋0⦌) x : Fin 1 → A) 0 = (g.app (op ⦋0⦌) x : Fin 1 → A) 0) :
    f = g := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  funext i
  exact (tuple_vertex f n x i).trans ((h _).trans (tuple_vertex g n x i).symm)

/-- The map given by a function on vertices. -/
private def tupleHom {K : SSet.{u}} (h : K _⦋0⦌ → A) : K ⟶ tupleSimplicialSet.obj A where
  app n := ↾fun x i ↦ h (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change h (K.map _ (K.map f x)) = h (K.map _ x)
    rw [← K.map_comp_apply]
    rfl

private theorem tupleHom_vertex {K : SSet.{u}} (h : K _⦋0⦌ → A) (x : K _⦋0⦌) :
    ((tupleHom h).app (op ⦋0⦌) x : Fin 1 → A) 0 = h x := by
  change h (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = h x
  rw [SimplexCategory.const_eq_id, op_id, K.map_id]
  rfl

end Tuples

/-- The set with one element when `A` is nonempty and no element otherwise. -/
private def support : Type u ⥤ Type u where
  obj A := ULift (PLift (Nonempty A))
  map g := ↾fun h ↦ ⟨⟨h.down.down.map g⟩⟩

private def tupleToSupport :
    tupleSimplicialSet.{u} ⟶ support ⋙ SimplicialObject.const (Type u) where
  app A := { app _ := ↾fun x ↦ ⟨⟨⟨x 0⟩⟩⟩ }

private theorem tupleToSupport_rlp (A : Type u) [Nonempty A] :
    (monomorphisms SSet.{u}).rlp (tupleToSupport.app A) := by
  classical
  intro K L i hi
  have : Mono i := hi
  have hinj : Function.Injective (i.app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  refine ⟨fun {f g} sq ↦ ?_⟩
  let e : L _⦋0⦌ → A := fun y ↦ if h : ∃ x, i.app (op ⦋0⦌) x = y then
    (f.app (op ⦋0⦌) h.choose : Fin 1 → A) 0 else Classical.arbitrary A
  refine ⟨⟨tupleHom e, tuple_ext fun x ↦ ?_, rfl⟩⟩
  have h : ∃ x', i.app (op ⦋0⦌) x' = i.app (op ⦋0⦌) x := ⟨x, rfl⟩
  have he : e (i.app (op ⦋0⦌) x) = (f.app (op ⦋0⦌) x : Fin 1 → A) 0 := by
    change dite _ _ _ = _
    rw [dite_eq_left h, hinj h.choose_spec]
  exact (tupleHom_vertex e _).trans he

private theorem tupleToSupport_isIso (A : Type u) [IsEmpty A] : IsIso (tupleToSupport.app A) := by
  let g : (support ⋙ SimplicialObject.const (Type u)).obj A ⟶ tupleSimplicialSet.obj A :=
    { app _ := ↾fun h ↦ (IsEmpty.false h.down.down.some).elim
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro h
        exact (IsEmpty.false h.down.down.some).elim }
  refine ⟨g, ?_, rfl⟩
  apply tuple_ext
  intro x
  exact (IsEmpty.false ((x : Fin 1 → A) 0)).elim

private theorem tupleToSupport_fibration (A : Type u) : Fibration (tupleToSupport.app A) := by
  cases isEmpty_or_nonempty A
  · have := tupleToSupport_isIso A
    infer_instance
  · exact (modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ (tupleToSupport_rlp A))

private theorem tupleToSupport_weakEquivalence (A : Type u) :
    simplicialGeometricWeakEquivalences (tupleToSupport.app A) := by
  cases isEmpty_or_nonempty A
  · have := tupleToSupport_isIso A
    exact simplicialGeometricWeakEquivalences.of_isIso _
  · have := tupleToSupport_fibration A
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
      (tupleToSupport_rlp A)

/-- The simplicial set of tuples in any set is a Kan complex. -/
theorem kanComplex_tupleSimplicialSet (A : Type u) : (tupleSimplicialSet.obj A).KanComplex := by
  have := tupleToSupport_fibration A
  have : IsFibrant ((support ⋙ SimplicialObject.const (Type u)).obj A : SSet.{u}) :=
    kanComplex_const (support.obj A)
  exact isFibrant_of_fibration (tupleToSupport.app A)

section Presheaves

variable {B : Type u} [Preorder B]

/-- The simplicial presheaf of tuples in a presheaf of sets. -/
@[expose] def tuplePresheaf (A : Bᵒᵖ ⥤ Type u) : Bᵒᵖ ⥤ SSet.{u} :=
  A ⋙ tupleSimplicialSet

/-- The values of the presheaf of tuples are Kan complexes. -/
theorem kanComplex_tuplePresheaf (A : Bᵒᵖ ⥤ Type u) (V : Bᵒᵖ) :
    ((tuplePresheaf A).obj V).KanComplex :=
  kanComplex_tupleSimplicialSet (A.obj V)

/-- The presheaf of tuples satisfies the homotopical sheaf condition exactly when `A` has an
element over `U` whenever it has elements over all members of a covering sieve of `U`. -/
theorem isSimplicialPresheafSheaf_tuplePresheaf_iff (covers : B → Set B → Prop)
    (A : Bᵒᵖ ⥤ Type u) :
    IsSimplicialPresheafSheaf covers (tuplePresheaf A) ↔
      ∀ (U : B) (S : Set B), IsLowerSet S → (∀ V ∈ S, V ≤ U) → covers U S →
        (∀ V ∈ S, Nonempty (A.obj (op V))) → Nonempty (A.obj (op U)) := by
  rw [isSimplicialPresheafSheaf_iff_of_weakEquivalence
    (G := constantSimplicialPresheaf (A ⋙ support)) covers
    (kanComplex_tuplePresheaf A) (kanComplex_constantSimplicialPresheaf _)
    (Functor.whiskerLeft A tupleToSupport) (fun V ↦ tupleToSupport_weakEquivalence (A.obj V)),
    isSimplicialPresheafSheaf_constant_iff_isSheafFor]
  refine forall_congr' fun U ↦ forall_congr' fun S ↦ forall_congr' fun hS ↦ forall_congr' fun hU ↦
    imp_congr_right fun _ ↦ ⟨fun h hne ↦ ?_, fun h x _ ↦ ?_⟩
  · obtain ⟨t, _⟩ := h (fun V _ hV ↦ ⟨⟨hne V hV⟩⟩) fun _ _ _ _ _ _ _ _ _ _ ↦ rfl
    exact t.down.down
  · exact ⟨⟨⟨h fun V hV ↦ (x (homOfLE (hU V hV)) hV).down.down⟩⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- If `A` has unique gluings along a sieve, then so does every degree of the presheaf of
tuples. -/
theorem isSheafFor_simplicialPresheafDegree_tuplePresheaf {A : Bᵒᵖ ⥤ Type u} {U : B}
    {R : Presieve U} (h : Presieve.IsSheafFor A R) (n : ℕ) :
    Presieve.IsSheafFor (simplicialPresheafDegree (tuplePresheaf A) n) R := by
  intro x hx
  let y (i : Fin (n + 1)) : Presieve.FamilyOfElements A R := fun V f hf ↦
    (x f hf : Fin (n + 1) → A.obj (op V)) i
  have hy (i) : (y i).Compatible := fun _ _ _ g₁ g₂ f₁ f₂ h₁ h₂ e ↦
    congrFun (hx g₁ g₂ h₁ h₂ e) i
  choose t ht hu using fun i ↦ h (y i) (hy i)
  refine ⟨(t : Fin (n + 1) → A.obj (op U)), fun V f hf ↦ funext fun i ↦ ht i f hf, fun s hs ↦ ?_⟩
  exact funext fun i ↦ hu i _ fun V f hf ↦ congrFun (hs f hf) i

/-- The degree zero part of the presheaf of tuples is the original presheaf. -/
def simplicialPresheafDegreeZeroIso (A : Bᵒᵖ ⥤ Type u) :
    simplicialPresheafDegree (tuplePresheaf A) 0 ≅ A :=
  NatIso.ofComponents (fun V ↦ (Equiv.funUnique (Fin 1) (A.obj V)).toIso) fun _ ↦ rfl

end Presheaves

section Spaces

variable {X : TopCat.{u}}

/-- If `A` is a sheaf of sets on a space, then the presheaf of tuples is a sheaf of sets in every
degree. -/
theorem isSheaf_simplicialPresheafDegree_tuplePresheaf (A : TopCat.Presheaf (Type u) X)
    (hA : A.IsSheaf) (n : ℕ) :
    TopCat.Presheaf.IsSheaf (X := X) (simplicialPresheafDegree (tuplePresheaf A) n) := by
  rw [TopCat.Presheaf.IsSheaf, isSheaf_iff_isSheaf_of_type] at hA ⊢
  exact fun U T hT ↦ isSheafFor_simplicialPresheafDegree_tuplePresheaf (hA T hT) n

/-- The degree zero part of the presheaf of tuples is a sheaf of sets exactly when the original
presheaf is. -/
theorem isSheaf_simplicialPresheafDegree_zero_tuplePresheaf_iff (A : TopCat.Presheaf (Type u) X) :
    TopCat.Presheaf.IsSheaf (X := X) (simplicialPresheafDegree (tuplePresheaf A) 0) ↔
      A.IsSheaf :=
  Presheaf.isSheaf_of_iso_iff (simplicialPresheafDegreeZeroIso A)

/-! ### A sheaf of sets in every degree which is not a homotopy sheaf -/

/-- The condition of being continuous with value `true` at `0` and `false` at `1`, for functions
on opens of the real line. -/
@[expose] def separatingPredicate :
    TopCat.LocalPredicate (X := TopCat.of ℝ) fun _ ↦ Bool where
  pred {U} f := Continuous f ∧ ∀ x : U, (x.1 = (0 : ℝ) → f x = true) ∧ (x.1 = (1 : ℝ) → f x = false)
  res i f h := ⟨(TopCat.continuousLocal (TopCat.of ℝ) Bool).res i f h.1,
    fun x ↦ h.2 ⟨x.1, leOfHom i x.2⟩⟩
  locality f w := by
    refine ⟨(TopCat.continuousLocal (TopCat.of ℝ) Bool).locality f fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨V, hx, i, h⟩ := w x
      exact ⟨V, hx, i, h.1⟩
    · obtain ⟨V, hx, i, h⟩ := w x
      exact h.2 ⟨x.1, hx⟩

/-- The sheaf of continuous functions to `Bool` on opens of the real line, with value `true` at
`0` and `false` at `1`. -/
@[expose] def separatingFunctions : TopCat.Presheaf Type (TopCat.of ℝ) :=
  TopCat.subpresheafToTypes separatingPredicate.toPrelocalPredicate

/-- The separating functions form a sheaf, since the condition on them is local. -/
theorem isSheaf_separatingFunctions : separatingFunctions.IsSheaf :=
  TopCat.subpresheafToTypes.isSheaf separatingPredicate

/-- No continuous function on the whole line separates `0` from `1`. -/
theorem isEmpty_separatingFunctions_top :
    IsEmpty (separatingFunctions.obj (op (⊤ : Opens (TopCat.of ℝ)))) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨f, hc, hf⟩ := f
  let g : ℝ → Bool := fun x ↦ f ⟨x, trivial⟩
  have hg : Continuous g := hc.comp (continuous_id.subtype_mk _)
  have h : g 0 = g 1 := hg.isConst_of_preconnectedSpace 0 1
  exact Bool.noConfusion (((hf ⟨(0 : ℝ), trivial⟩).1 rfl).symm.trans
    (h.trans ((hf ⟨(1 : ℝ), trivial⟩).2 rfl)))

/-- The presheaf of tuples of separating functions is not a homotopy sheaf. The opens which miss
`0` or miss `1` form a covering sieve of the line, and separating functions exist on them. -/
theorem not_isSimplicialPresheafSheaf_separatingFunctions :
    ¬ IsSimplicialPresheafSheaf openSieveCovers (tuplePresheaf separatingFunctions) := by
  intro h
  rw [isSimplicialPresheafSheaf_tuplePresheaf_iff] at h
  let S : Set (Opens (TopCat.of ℝ)) := {V | (0 : ℝ) ∉ V ∨ (1 : ℝ) ∉ V}
  have hne := h ⊤ S (fun V W hWV hV ↦ hV.imp (fun h₀ h ↦ h₀ (hWV h)) fun h₁ h ↦ h₁ (hWV h))
    (fun V _ ↦ le_top) ?_ ?_
  · exact isEmpty_separatingFunctions_top.false hne.some
  · intro x _
    by_cases hx : x = (0 : ℝ)
    · exact ⟨⟨{(1 : ℝ)}ᶜ, isOpen_compl_singleton⟩, Or.inr fun h ↦ h rfl,
        fun h ↦ zero_ne_one (hx.symm.trans h)⟩
    · exact ⟨⟨{(0 : ℝ)}ᶜ, isOpen_compl_singleton⟩, Or.inl fun h ↦ h rfl, hx⟩
  · rintro V (hV | hV)
    · exact ⟨⟨fun _ ↦ false, continuous_const,
        fun x ↦ ⟨fun hx ↦ (hV (hx ▸ x.2)).elim, fun _ ↦ rfl⟩⟩⟩
    · exact ⟨⟨fun _ ↦ true, continuous_const,
        fun x ↦ ⟨fun _ ↦ rfl, fun hx ↦ (hV (hx ▸ x.2)).elim⟩⟩⟩

/-! ### A homotopy sheaf which is not a sheaf of sets in degree zero -/

/-- The presheaf of constant functions to `Bool` on opens of the discrete space `Bool`. -/
@[expose] def constantFunctions : TopCat.Presheaf Type (TopCat.of Bool) :=
  TopCat.subpresheafToTypes (T := fun _ ↦ Bool)
    { pred f := ∀ x y, f x = f y
      res i _ h := fun x y ↦ h ⟨x.1, leOfHom i x.2⟩ ⟨y.1, leOfHom i y.2⟩ }

/-- Constant functions with different values on the two points do not glue. -/
theorem not_isSheaf_constantFunctions : ¬ constantFunctions.IsSheaf := by
  intro h
  let U : Bool → Opens (TopCat.of Bool) := fun b ↦ ⟨{b}, isOpen_discrete _⟩
  let s : ∀ b, constantFunctions.obj (op (U b)) := fun b ↦ ⟨fun _ ↦ b, fun _ _ ↦ rfl⟩
  have hs : constantFunctions.IsCompatible U s := by
    intro b c
    apply Subtype.ext
    funext x
    exact (show x.1 = b from x.2.1).symm.trans (show x.1 = c from x.2.2)
  obtain ⟨t, ht, _⟩ := h.isSheafUniqueGluing_types s hs
  have hv (b : Bool) : t.1 ⟨b, Opens.mem_iSup.2 ⟨b, rfl⟩⟩ = b :=
    congrFun (congrArg Subtype.val (ht b)) ⟨b, rfl⟩
  exact Bool.noConfusion ((hv true).symm.trans ((t.2 _ _).trans (hv false)))

/-- The presheaf of tuples of constant functions is a homotopy sheaf, since all its values are
contractible. -/
theorem isSimplicialPresheafSheaf_constantFunctions :
    IsSimplicialPresheafSheaf openSieveCovers (tuplePresheaf constantFunctions) :=
  (isSimplicialPresheafSheaf_tuplePresheaf_iff _ _).2 fun _ _ _ _ _ _ ↦
    ⟨⟨fun _ ↦ true, fun _ _ ↦ rfl⟩⟩

/-! ### The warning -/

/-- First half of HTT Warning 7.1.3.1. There are a space and a projectively fibrant simplicial
presheaf on its opens which is a sheaf of sets in every degree and is not a sheaf in the
homotopical sense. -/
theorem exists_degreewise_isSheaf_not_isSimplicialPresheafSheaf :
    ∃ (X : TopCat.{0}) (F : (Opens X)ᵒᵖ ⥤ SSet.{0}), (∀ V, (F.obj V).KanComplex) ∧
      (∀ n, TopCat.Presheaf.IsSheaf (X := X) (simplicialPresheafDegree F n)) ∧
        ¬ IsSimplicialPresheafSheaf openSieveCovers F :=
  ⟨TopCat.of ℝ, tuplePresheaf separatingFunctions, kanComplex_tuplePresheaf _,
    isSheaf_simplicialPresheafDegree_tuplePresheaf _ isSheaf_separatingFunctions,
    not_isSimplicialPresheafSheaf_separatingFunctions⟩

/-- Second half of HTT Warning 7.1.3.1. There are a space and a projectively fibrant simplicial
presheaf on its opens which is a sheaf in the homotopical sense and whose vertices do not form a
sheaf of sets. -/
theorem exists_isSimplicialPresheafSheaf_not_degreewise_isSheaf :
    ∃ (X : TopCat.{0}) (F : (Opens X)ᵒᵖ ⥤ SSet.{0}), (∀ V, (F.obj V).KanComplex) ∧
      IsSimplicialPresheafSheaf openSieveCovers F ∧
        ¬ TopCat.Presheaf.IsSheaf (X := X) (simplicialPresheafDegree F 0) :=
  ⟨TopCat.of Bool, tuplePresheaf constantFunctions, kanComplex_tuplePresheaf _,
    isSimplicialPresheafSheaf_constantFunctions,
    fun h ↦ not_isSheaf_constantFunctions
      ((isSheaf_simplicialPresheafDegree_zero_tuplePresheaf_iff _).1 h)⟩

end Spaces

end

end HigherToposTheory
