module

public import HigherToposTheory.Chapter7.SieveDescentSections
public import Mathlib.Topology.Sheaves.Sheaf

import all HigherToposTheory.Chapter7.SieveDescentLimits
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter4.RelativeNerveOppositeValues
import Mathlib.CategoryTheory.Sites.Spaces

/-!
# The homotopy sheaf condition for presheaves of sets

A presheaf of sets `P` on a preorder is a simplicial presheaf which is constant in the
simplicial direction. We prove that it satisfies the condition of
[HTT §7.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=713) for a covering sieve
exactly when compatible families of elements of `P` on the sieve have unique gluings. For the
open covers of a space this is the usual sheaf condition. It is the special case in which
[HTT Warning 7.1.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=713) says that
sheaves in the homotopical sense and simplicial objects in sheaves of sets agree. The module
`HigherToposTheory.Chapter7.DegreewiseSheafCounterexamples` shows that they do not agree in
general.

Maps from a simplicial set `K` to a constant simplicial set `A` are functions `π₀ K → A`. So
the mapping complex from any simplicial presheaf `Q` to `P` is the constant simplicial set of
maps `Q ⟶ P`, and an objectwise weak equivalence into `Q` does not change it. No cofibrant
replacement of the characteristic presheaf of the sieve is needed.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace HigherToposTheory

noncomputable section

section Constant

variable {C : Type u} [Category.{v} C]

/-- A presheaf of sets, regarded as a simplicial presheaf with constant simplicial sets as
values. -/
@[expose] def constantSimplicialPresheaf (P : C ⥤ Type u) : C ⥤ SSet.{u} :=
  P ⋙ SimplicialObject.const (Type u)

/-- The presheaf of `n`-simplices of a simplicial presheaf. -/
@[expose] def simplicialPresheafDegree (F : C ⥤ SSet.{u}) (n : ℕ) : C ⥤ Type u :=
  F ⋙ SSet.evaluation.obj (op ⦋n⦌)

/-- The values of a constant simplicial presheaf are Kan complexes. -/
theorem kanComplex_constantSimplicialPresheaf (P : C ⥤ Type u) (c : C) :
    ((constantSimplicialPresheaf P).obj c).KanComplex :=
  kanComplex_const (P.obj c)

end Constant

section Components

private abbrev Const (A : Type u) : SSet.{u} := (SimplicialObject.const (Type u)).obj A

/-- A simplex of a constant simplicial set is its first vertex. -/
private theorem const_app_eq {K : SSet.{u}} {A : Type u} (f : K ⟶ Const A)
    (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    f.app n x = f.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x) :=
  (f.naturality_apply (SimplexCategory.const ⦋0⦌ n.unop 0).op x).symm

private theorem const_ext {K : SSet.{u}} {A : Type u} {f g : K ⟶ Const A}
    (h : ∀ x : K _⦋0⦌, (f.app (op ⦋0⦌) x : A) = g.app (op ⦋0⦌) x) : f = g := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rw [const_app_eq f, const_app_eq g]
  exact h _

/-- The function on components given by a map to a constant simplicial set. -/
private def componentsDesc {K : SSet.{u}} {A : Type u} (f : K ⟶ Const A) : π₀ K → A :=
  π₀.lift (fun x ↦ (f.app (op ⦋0⦌) x : A)) fun x y e ↦ by
    have h₀ := f.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op e.edge
    have h₁ := f.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op e.edge
    exact ((congrArg (f.app (op ⦋0⦌)) e.src_eq).symm.trans h₀).trans
      (h₁.symm.trans (congrArg (f.app (op ⦋0⦌)) e.tgt_eq))

/-- The map to a constant simplicial set given by a function on components. -/
private def ofComponents {K : SSet.{u}} {A : Type u} (g : π₀ K → A) : K ⟶ Const A :=
  componentLabel K ≫ (SimplicialObject.const (Type u)).map (↾g)

private theorem ofComponents_vertex {K : SSet.{u}} {A : Type u} (g : π₀ K → A) (x : K _⦋0⦌) :
    ((ofComponents g).app (op ⦋0⦌) x : A) = g (π₀.mk x) := by
  change g (π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)) = _
  rw [SimplexCategory.const_eq_id, op_id, K.map_id]
  rfl

variable {C : Type u} [Category.{v} C]

/-- A map of simplicial presheaves which is bijective on components of every value identifies
the maps to any presheaf of sets. -/
theorem bijective_precomp_constantSimplicialPresheaf {Q R : C ⥤ SSet.{u}} (a : Q ⟶ R)
    (ha : ∀ c, Function.Bijective (mapπ₀ (a.app c))) (P : C ⥤ Type u) :
    Function.Bijective fun φ : R ⟶ constantSimplicialPresheaf P ↦ a ≫ φ := by
  constructor
  · intro α β h
    apply NatTrans.ext
    funext c
    apply const_ext
    intro x
    obtain ⟨y, hy⟩ := (ha c).2 (π₀.mk x)
    obtain ⟨y, rfl⟩ := π₀.mk_surjective y
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h c) (op ⦋0⦌)) y
    exact (congrArg (componentsDesc (A := P.obj c) (α.app c)) hy.symm).trans
      (hc.trans (congrArg (componentsDesc (A := P.obj c) (β.app c)) hy))
  · intro φ
    let e (c : C) := Equiv.ofBijective _ (ha c)
    let g (c : C) : π₀ (R.obj c) → P.obj c :=
      componentsDesc (A := P.obj c) (φ.app c) ∘ (e c).symm
    have hg (c : C) (y : (Q.obj c) _⦋0⦌) :
        g c (π₀.mk ((a.app c).app _ y)) = (φ.app c).app (op ⦋0⦌) y :=
      congrArg (componentsDesc (A := P.obj c) (φ.app c)) ((e c).symm_apply_apply (π₀.mk y))
    refine ⟨{ app c := ofComponents (g c), naturality c d f := ?_ }, ?_⟩
    · apply const_ext (A := P.obj d)
      intro x
      change ((ofComponents (g d)).app (op ⦋0⦌) ((R.map f).app _ x) : P.obj d) =
        P.map f ((ofComponents (g c)).app (op ⦋0⦌) x)
      rw [ofComponents_vertex, ofComponents_vertex]
      obtain ⟨y, hy⟩ := (ha c).2 (π₀.mk x)
      obtain ⟨y, rfl⟩ := π₀.mk_surjective y
      rw [← hy]
      change g d (mapπ₀ (R.map f) (π₀.mk x)) = P.map f (g c (π₀.mk ((a.app c).app _ y)))
      rw [← hy, hg]
      have ha' := ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f) (op ⦋0⦌)) y
      have hφ := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality f) (op ⦋0⦌)) y
      exact (congrArg (fun z ↦ g d (π₀.mk z)) ha'.symm).trans ((hg d _).trans hφ)
    · apply NatTrans.ext
      funext c
      apply const_ext (A := P.obj c)
      intro y
      exact (ofComponents_vertex (g c) _).trans (hg c y)

/-- An objectwise weak equivalence identifies the maps to any presheaf of sets. -/
theorem bijective_precomp_constantSimplicialPresheaf_of_weakEquivalence {Q R : C ⥤ SSet.{u}}
    (a : Q ⟶ R) (ha : ∀ c, simplicialGeometricWeakEquivalences (a.app c)) (P : C ⥤ Type u) :
    Function.Bijective fun φ : R ⟶ constantSimplicialPresheaf P ↦ a ≫ φ :=
  bijective_precomp_constantSimplicialPresheaf a (fun c ↦ (isIso_iff_bijective _).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _ (ha c))) P

/-- The projection away from a standard simplex is a weak equivalence. -/
private theorem weakEquivalence_fst_stdSimplex (K : SSet.{u}) (d : SimplexCategory) :
    simplicialGeometricWeakEquivalences (fst K (stdSimplex.obj d)) := by
  let t : stdSimplex.{u}.obj d ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have ht := simplicialGeometricWeakEquivalences_tensor (𝟙 K) t
    (simplicialGeometricWeakEquivalences.id_mem K)
    (simplicialGeometricWeakEquivalences_stdSimplex t)
  have : IsIso (fst K (Δ[0] : SSet.{u})) := by
    refine ⟨CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K), ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact CartesianMonoidalCategory.lift_fst _ _
  have h : (𝟙 K ⊗ₘ t) ≫ fst K Δ[0] = fst K (stdSimplex.obj d) := by
    rw [CartesianMonoidalCategory.tensorHom_fst, Category.comp_id]
  rw [← h, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact ht

/-- The mapping complex into a presheaf of sets is the constant simplicial set of maps. -/
private def constantMapping (Q : C ⥤ SSet.{u}) (P : C ⥤ Type u) :
    Const (Q ⟶ constantSimplicialPresheaf P) ⟶
      simplicialPresheafMappingSpace Q (constantSimplicialPresheaf P) where
  app n := ↾fun φ ↦ presheafTensorFst Q (stdSimplex.obj n.unop) ≫ φ
  naturality _ _ _ := rfl

private theorem isIso_constantMapping (Q : C ⥤ SSet.{u}) (P : C ⥤ Type u) :
    IsIso (constantMapping Q P) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((constantMapping Q P).app n) := by
    rw [isIso_iff_bijective]
    refine bijective_precomp_constantSimplicialPresheaf_of_weakEquivalence
      (presheafTensorFst Q (stdSimplex.obj n.unop))
      (fun c ↦ weakEquivalence_fst_stdSimplex (Q.obj c) n.unop) P
  exact NatIso.isIso_of_isIso_app _

/-- Precomposition on mapping complexes into a presheaf of sets is a weak equivalence exactly
when it is a bijection on maps. -/
theorem weakEquivalence_mappingPrecomp_constantSimplicialPresheaf_iff {Q R : C ⥤ SSet.{u}}
    (f : Q ⟶ R) (P : C ⥤ Type u) :
    simplicialGeometricWeakEquivalences
        (simplicialPresheafMappingPrecomp (constantSimplicialPresheaf P) f) ↔
      Function.Bijective fun φ : R ⟶ constantSimplicialPresheaf P ↦ f ≫ φ := by
  let g : (R ⟶ constantSimplicialPresheaf P) → (Q ⟶ constantSimplicialPresheaf P) :=
    fun φ ↦ f ≫ φ
  let G := (SimplicialObject.const (Type u)).map (↾g)
  have := isIso_constantMapping Q P
  have := isIso_constantMapping R P
  have h : constantMapping R P ≫ simplicialPresheafMappingPrecomp _ f =
      G ≫ constantMapping Q P := rfl
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (constantMapping R P), h,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  constructor
  · intro hG
    have hb : Function.Bijective (mapπ₀ G) := (isIso_iff_bijective _).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _ hG)
    constructor
    · intro x y hxy
      have h : mapπ₀ G (π₀.mk x) = mapπ₀ G (π₀.mk y) := congrArg π₀.mk hxy
      exact congrArg (componentsDesc (𝟙 _)) (hb.1 h)
    · intro y
      obtain ⟨z, hz⟩ := hb.2 (π₀.mk y)
      obtain ⟨x, rfl⟩ := π₀.mk_surjective z
      exact ⟨x, congrArg (componentsDesc (𝟙 _)) hz⟩
  · intro hg
    have : IsIso (↾g) := (isIso_iff_bijective _).2 hg
    exact simplicialGeometricWeakEquivalences.of_isIso _

end Components

section Preorder

variable {B : Type u} [Preorder B]

/-- A lower set of a preorder, regarded as a sieve on `U`. -/
@[expose] def sieveOfLowerSet {S : Set B} (hS : IsLowerSet S) (U : B) : Sieve U where
  arrows V _ := V ∈ S
  downward_closed hV g := hS (leOfHom g) hV

variable (P : Bᵒᵖ ⥤ Type u) {U : B} {S : Set B} (hS : IsLowerSet S)

/-- The map from a representable presheaf given by an element. -/
private def elementHom (t : P.obj (op U)) :
    representableSimplicialPresheaf U ⟶ constantSimplicialPresheaf P where
  app V :=
    { app _ := ↾fun x ↦ P.map (homOfLE x.down.down).op t
      naturality _ _ _ := rfl }
  naturality V W f := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun g ↦ P.map g t) (Subsingleton.elim _ (_ ≫ f)) |>.trans
      (P.map_comp_apply _ f t)

/-- The map from the characteristic presheaf of a sieve given by a compatible family. -/
private def familyHom {x : Presieve.FamilyOfElements P (sieveOfLowerSet hS U).arrows}
    (hx : x.SieveCompatible) (hU : ∀ V ∈ S, V ≤ U) :
    sieveSimplicialPresheaf S hS ⟶ constantSimplicialPresheaf P where
  app V :=
    { app _ := ↾fun h ↦ x (homOfLE (hU V.unop h.down.down)) h.down.down
      naturality _ _ _ := rfl }
  naturality V W f := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro h
    exact hx (homOfLE (hU V.unop h.down.down)) f.unop h.down.down

/-- Restriction of maps to a presheaf of sets along the inclusion of a sieve is bijective exactly
when compatible families on the sieve have unique gluings. -/
theorem bijective_sieveInclusion_iff_isSheafFor (hU : ∀ V ∈ S, V ≤ U) :
    (Function.Bijective fun φ : representableSimplicialPresheaf U ⟶ constantSimplicialPresheaf P ↦
      sieveInclusion hS hU ≫ φ) ↔ Presieve.IsSheafFor P (sieveOfLowerSet hS U).arrows := by
  let identity : (representableSimplicialPresheaf U).obj (op U) _⦋0⦌ :=
    ULift.up (PLift.up (le_refl U))
  -- the element classified by a map out of the representable presheaf
  let ev (ψ : representableSimplicialPresheaf U ⟶ constantSimplicialPresheaf P) : P.obj (op U) :=
    (ψ.app (op U)).app (op ⦋0⦌) identity
  have hev (ψ) : elementHom P (ev ψ) = ψ := by
    apply NatTrans.ext
    funext V
    apply const_ext (A := P.obj V)
    intro x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ψ.naturality (homOfLE x.down.down).op) (op ⦋0⦌)) identity).symm
  have hel (t : P.obj (op U)) : ev (elementHom P t) = t :=
    P.map_id_apply (op U) t
  -- the compatible family classified by a map out of the characteristic presheaf
  let fam (φ : sieveSimplicialPresheaf S hS ⟶ constantSimplicialPresheaf P) :
      Presieve.FamilyOfElements P (sieveOfLowerSet hS U).arrows :=
    fun V _ hV ↦ (φ.app (op V)).app (op ⦋0⦌) (ULift.up (PLift.up hV))
  have hfam (φ) : (fam φ).SieveCompatible := by
    intro V W f g hf
    let x : (sieveSimplicialPresheaf S hS).obj (op V) _⦋0⦌ := ULift.up (PLift.up hf)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g.op) (op ⦋0⦌)) x
  have hglue (φ t) : (fam φ).IsAmalgamation t ↔ sieveInclusion hS hU ≫ elementHom P t = φ := by
    constructor
    · intro h
      apply NatTrans.ext
      funext V
      apply const_ext (A := P.obj V)
      intro x
      exact h (homOfLE (hU V.unop x.down.down)) x.down.down
    · rintro rfl V f hf
      exact congrArg (fun g ↦ P.map g t) (Subsingleton.elim _ _)
  constructor
  · intro h x hx
    have hx' := (Presieve.compatible_iff_sieveCompatible x).1 hx
    have hfx : fam (familyHom P hS hx' hU) = x := rfl
    obtain ⟨ψ, hψ⟩ := h.2 (familyHom P hS hx' hU)
    refine ⟨ev ψ, ?_, fun t ht ↦ ?_⟩
    · have h₁ := (hglue (familyHom P hS hx' hU) (ev ψ)).2 (by rw [hev]; exact hψ)
      rwa [hfx] at h₁
    · rw [← hfx] at ht
      have h₂ := h.1 (((hglue _ t).1 ht).trans hψ.symm)
      rw [← h₂, hel]
  · intro h
    constructor
    · intro ψ χ hψ
      obtain ⟨t, _, ht⟩ := h (fam (sieveInclusion hS hU ≫ χ))
        ((Presieve.compatible_iff_sieveCompatible _).2 (hfam _))
      have h₁ := ht (ev ψ) ((hglue _ _).2 (by rw [hev]; exact hψ))
      have h₂ := ht (ev χ) ((hglue _ _).2 (by rw [hev]))
      rw [← hev ψ, ← hev χ, h₁, h₂]
    · intro φ
      obtain ⟨t, ht, _⟩ := h (fam φ) ((Presieve.compatible_iff_sieveCompatible _).2 (hfam φ))
      exact ⟨elementHom P t, (hglue φ t).1 ht⟩

/-- For a presheaf of sets on a preorder, locality at a sieve in the homotopical sense is the
existence of unique gluings along the sieve. -/
theorem isLocalAtCoveringSieve_constant_iff_isSheafFor (hU : ∀ V ∈ S, V ≤ U) :
    IsLocalAtCoveringSieve (constantSimplicialPresheaf P) hS hU ↔
      Presieve.IsSheafFor P (sieveOfLowerSet hS U).arrows := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory (Bᵒᵖ)
  let a := freeDiagramToSieve S hS
  let := isCofibrant_leftAdjointFunctor_obj (nerveOfSet S)
  let : WeakEquivalence a := weakEquivalence_freeDiagramToSieve S hS
  have ha : ∀ V, simplicialGeometricWeakEquivalences (a.app V) := by
    have h : WeakEquivalence a := inferInstance
    rwa [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  have hb := bijective_precomp_constantSimplicialPresheaf_of_weakEquivalence a ha P
  rw [isLocalAtCoveringSieve_iff_of_cofibrant _ (kanComplex_constantSimplicialPresheaf P) hS hU a,
    weakEquivalence_mappingPrecomp_constantSimplicialPresheaf_iff,
    ← bijective_sieveInclusion_iff_isSheafFor P hS hU, ← hb.of_comp_iff']
  exact iff_of_eq (congrArg Function.Bijective (funext fun φ ↦ Category.assoc _ _ _))

/-- A presheaf of sets on a preorder satisfies the homotopical sheaf condition for a prescribed
coverage exactly when it has unique gluings along the covering sieves. -/
theorem isSimplicialPresheafSheaf_constant_iff_isSheafFor (covers : B → Set B → Prop) :
    IsSimplicialPresheafSheaf covers (constantSimplicialPresheaf P) ↔
      ∀ (U : B) (S : Set B) (hS : IsLowerSet S) (_ : ∀ V ∈ S, V ≤ U), covers U S →
        Presieve.IsSheafFor P (sieveOfLowerSet hS U).arrows :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun hS ↦ forall_congr' fun hU ↦
    imp_congr_right fun _ ↦ isLocalAtCoveringSieve_constant_iff_isSheafFor P hS hU

end Preorder

section Invariance

variable {B : Type u} [Preorder B] {F G : Bᵒᵖ ⥤ SSet.{u}}

/-- An objectwise weak equivalence between objectwise Kan presheaves preserves and reflects
locality at a sieve. -/
theorem isLocalAtCoveringSieve_iff_of_weakEquivalence (hF : ∀ V, (F.obj V).KanComplex)
    (hG : ∀ V, (G.obj V).KanComplex) (η : F ⟶ G)
    (hη : ∀ V, simplicialGeometricWeakEquivalences (η.app V)) {U : B} {S : Set B}
    (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U) :
    IsLocalAtCoveringSieve F hS hU ↔ IsLocalAtCoveringSieve G hS hU := by
  rw [isLocalAtCoveringSieve_iff_sectionSpaceRestriction F hF hS hU,
    isLocalAtCoveringSieve_iff_sectionSpaceRestriction G hG hS hU]
  exact (weakEquivalence_restriction_iff_homotopyInverse
    (leftFibrations_relativeNerveProjection F hF) _ _).trans
      (((relativeNerve_covariantZigzag_of_weakEquivalence hF hG η hη).sectionRestriction_iff
        (nerveOfSet (Set.Iic U)).hom (nerveOfSetMap (T := Set.Iic U) hU)).trans
          (weakEquivalence_restriction_iff_homotopyInverse
            (leftFibrations_relativeNerveProjection G hG) _ _).symm)

/-- An objectwise weak equivalence between objectwise Kan presheaves preserves and reflects the
homotopical sheaf condition. -/
theorem isSimplicialPresheafSheaf_iff_of_weakEquivalence (covers : B → Set B → Prop)
    (hF : ∀ V, (F.obj V).KanComplex) (hG : ∀ V, (G.obj V).KanComplex) (η : F ⟶ G)
    (hη : ∀ V, simplicialGeometricWeakEquivalences (η.app V)) :
    IsSimplicialPresheafSheaf covers F ↔ IsSimplicialPresheafSheaf covers G :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun hS ↦ forall_congr' fun hU ↦
    imp_congr_right fun _ ↦ isLocalAtCoveringSieve_iff_of_weakEquivalence hF hG η hη hS hU

end Invariance

section ConstantValues

/-- The degeneracies of vertices, as a map from the constant simplicial presheaf on the presheaf
of vertices. -/
private def verticesToSelf {C : Type u} [Category.{v} C] (F : C ⥤ SSet.{u}) :
    constantSimplicialPresheaf (simplicialPresheafDegree F 0) ⟶ F where
  app c :=
    { app n := ↾fun x ↦ (F.obj c).map (SimplexCategory.const n.unop ⦋0⦌ 0).op x
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        intro x
        exact (F.obj c).map_comp_apply (SimplexCategory.const m.unop ⦋0⦌ 0).op f x }
  naturality c d f := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact ((F.map f).naturality_apply (SimplexCategory.const n.unop ⦋0⦌ 0).op x).symm

private theorem isIso_verticesToSelf {C : Type u} [Category.{v} C] (F : C ⥤ SSet.{u})
    (hF : ∀ c, ∃ A : Type u, Nonempty (F.obj c ≅ (SimplicialObject.const (Type u)).obj A)) :
    IsIso (verticesToSelf F) := by
  have (c : C) : IsIso ((verticesToSelf F).app c) := by
    obtain ⟨A, ⟨e⟩⟩ := hF c
    have he (n : SimplexCategoryᵒᵖ) : IsIso (e.hom.app n) := NatIso.hom_app_isIso e n
    have (n : SimplexCategoryᵒᵖ) : IsIso (((verticesToSelf F).app c).app n) := by
      have h : ((verticesToSelf F).app c).app n ≫ e.hom.app n = e.hom.app (op ⦋0⦌) := by
        apply ConcreteCategory.hom_ext
        intro x
        exact e.hom.naturality_apply (SimplexCategory.const n.unop ⦋0⦌ 0).op x
      have : IsIso (((verticesToSelf F).app c).app n ≫ e.hom.app n) := h ▸ he _
      exact IsIso.of_isIso_comp_right _ (e.hom.app n)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The last clause of HTT Warning 7.1.3.1, on any preorder with any coverage and so on any basis
of a space. Let the values of `F` be isomorphic to constant simplicial sets. Then `F` satisfies
the homotopical sheaf condition exactly when each of its degrees has unique gluings along the
covering sieves. -/
theorem isSimplicialPresheafSheaf_iff_degreewise_isSheafFor_of_constantValues
    {B : Type u} [Preorder B] (covers : B → Set B → Prop) (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, ∃ A : Type u, Nonempty (F.obj V ≅ (SimplicialObject.const (Type u)).obj A)) :
    IsSimplicialPresheafSheaf covers F ↔
      ∀ (n : ℕ) (U : B) (S : Set B) (hS : IsLowerSet S) (_ : ∀ V ∈ S, V ≤ U), covers U S →
        Presieve.IsSheafFor (simplicialPresheafDegree F n) (sieveOfLowerSet hS U).arrows := by
  have := isIso_verticesToSelf F hF
  let P := simplicialPresheafDegree F 0
  let η : constantSimplicialPresheaf P ⟶ F := verticesToSelf F
  have hKan : ∀ V, (F.obj V).KanComplex := fun V ↦ by
    have : IsFibrant ((constantSimplicialPresheaf P).obj V) :=
      kanComplex_constantSimplicialPresheaf P V
    exact isFibrant_of_fibration (inv (η.app V))
  have key (n : ℕ) := Functor.isoWhiskerRight (asIso η) (SSet.evaluation.obj (op ⦋n⦌))
  rw [← isSimplicialPresheafSheaf_iff_of_weakEquivalence covers
    (kanComplex_constantSimplicialPresheaf P) hKan η
      fun V ↦ simplicialGeometricWeakEquivalences.of_isIso _,
    isSimplicialPresheafSheaf_constant_iff_isSheafFor]
  exact ⟨fun h n U S hS hU hc ↦ Presieve.isSheafFor_iso (key n) (h U S hS hU hc), fun h ↦ h 0⟩

end ConstantValues

section Topology

variable {X : TopCat.{u}}

/-- A set of opens covers `U` if every point of `U` lies in one of them. For lower sets of opens
contained in `U` these are the open covering sieves of `U`. -/
@[expose] def openSieveCovers (U : TopologicalSpace.Opens X)
    (S : Set (TopologicalSpace.Opens X)) : Prop :=
  ∀ x ∈ U, ∃ V ∈ S, x ∈ V

/-- A presheaf of sets on a space is a sheaf exactly when it has unique gluings along the open
covering sieves. -/
theorem isSheaf_iff_isSheafFor_openSieveCovers (P : TopCat.Presheaf (Type u) X) :
    P.IsSheaf ↔ ∀ (U : TopologicalSpace.Opens X) (S : Set (TopologicalSpace.Opens X))
      (hS : IsLowerSet S) (_ : ∀ V ∈ S, V ≤ U), openSieveCovers U S →
        Presieve.IsSheafFor P (sieveOfLowerSet hS U).arrows := by
  rw [TopCat.Presheaf.IsSheaf, isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h U S hS hU hcov
    refine h _ fun x hx ↦ ?_
    obtain ⟨V, hV, hxV⟩ := hcov x hx
    exact ⟨V, homOfLE (hU V hV), hV, hxV⟩
  · intro h U T hT
    let S : Set (TopologicalSpace.Opens X) := {V | ∃ f : V ⟶ U, T f}
    have hS : IsLowerSet S := fun V W hWV ⟨f, hf⟩ ↦ ⟨homOfLE hWV ≫ f, T.downward_closed hf _⟩
    have hST : sieveOfLowerSet hS U = T := by
      ext V f
      exact ⟨fun ⟨g, hg⟩ ↦ Subsingleton.elim g f ▸ hg, fun hf ↦ ⟨f, hf⟩⟩
    rw [← hST]
    refine h U S hS (fun V ⟨f, _⟩ ↦ leOfHom f) fun x hx ↦ ?_
    obtain ⟨V, f, hf, hxV⟩ := hT x hx
    exact ⟨V, ⟨f, hf⟩, hxV⟩

/-- A presheaf of sets on a space, regarded as a
simplicial presheaf with constant values, satisfies the homotopical sheaf condition for all open
covering sieves exactly when it is a sheaf of sets. -/
theorem isSimplicialPresheafSheaf_constant_iff_isSheaf (P : TopCat.Presheaf (Type u) X) :
    IsSimplicialPresheafSheaf openSieveCovers (constantSimplicialPresheaf P) ↔ P.IsSheaf :=
  (isSimplicialPresheafSheaf_constant_iff_isSheafFor P _).trans
    (isSheaf_iff_isSheafFor_openSieveCovers P).symm

/-- The last clause of HTT Warning 7.1.3.1 for presheaves on all opens. Let `F` be a simplicial
presheaf on a space whose values are isomorphic to constant simplicial sets. Then `F` satisfies
the homotopical sheaf condition exactly when it is a sheaf of sets in every degree. -/
theorem isSimplicialPresheafSheaf_iff_degreewise_isSheaf_of_constantValues
    (F : (TopologicalSpace.Opens X)ᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, ∃ A : Type u, Nonempty (F.obj V ≅ (SimplicialObject.const (Type u)).obj A)) :
    IsSimplicialPresheafSheaf openSieveCovers F ↔
      ∀ n, TopCat.Presheaf.IsSheaf (X := X) (simplicialPresheafDegree F n) :=
  (isSimplicialPresheafSheaf_iff_degreewise_isSheafFor_of_constantValues _ F hF).trans
    (forall_congr' fun _ ↦ (isSheaf_iff_isSheafFor_openSieveCovers _).symm)

end Topology

end

end HigherToposTheory
