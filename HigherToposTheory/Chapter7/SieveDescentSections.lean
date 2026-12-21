module

public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
import HigherToposTheory.Chapter3.RelativeNerveCofibrations

/-!
# Descent along a sieve and sections of the relative nerve

Let `F` be an objectwise Kan simplicial presheaf on a preorder `B`, and let `S` be a sieve of
elements below `U`. The condition of
[HTT §7.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715) asks that `F` be local
at the inclusion of the characteristic presheaf of `S` into the representable presheaf of `U`.
We express it without cofibrant replacements: sections of the relative nerve of `F` over the
nerve of `{V // V ≤ U}ᵒᵖ` restrict to sections over the nerve of `Sᵒᵖ` by a weak equivalence.

The free diagram on the nerve of `Sᵒᵖ` is projectively cofibrant. Its value at `V` is the
nerve of the elements of `S` above `V`, in the opposite order. This has the terminal object `V`
when `V ∈ S` and is empty otherwise, so the free diagram is a cofibrant replacement of the
characteristic presheaf. The mapping complexes out of free diagrams are the section spaces of
`RelativeNerve.leftAdjointMappingSpaceIso`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

namespace RelativeNerve

/-- Free diagrams on simplicial sets over the nerve are projectively cofibrant. -/
theorem isCofibrant_leftAdjointFunctor_obj {C : Type u} [SmallCategory C] (X : Over (nerve C)) :
    IsCofibrant (leftAdjointFunctor.obj X) := by
  let f : Over.mk (initial.to (nerve C)) ⟶ X := Over.homMk (initial.to X.left)
    (initial.hom_ext _ _)
  have hI : IsInitial (Over.mk (initial.to (nerve C))) :=
    IsInitial.ofUniqueHom (fun Y ↦ Over.homMk (initial.to Y.left) (initial.hom_ext _ _))
      fun Y g ↦ Over.OverMorphism.ext (initial.hom_ext _ _)
  let : PreservesColimits (leftAdjointFunctor (C := C)) := adjunction.leftAdjoint_preservesColimits
  have hf : Cofibration (leftAdjointFunctor.map f) := by
    rw [cofibration_iff, projectiveKanQuillenModelCategory_cofibrations]
    refine projectiveCofibrations_leftAdjoint_map f ((covariantCofibrations_iff f).2 ?_)
    change Mono (initial.to X.left)
    infer_instance
  exact (isCofibrant_iff_of_isInitial (leftAdjointFunctor.map f)
    (hI.isInitialObj leftAdjointFunctor)).2 hf

end RelativeNerve

open RelativeNerve

section Sieve

variable {B : Type u} [Preorder B]

/-- The nerve of the opposite of a set of elements of a preorder, over the nerve of the
opposite preorder. -/
@[expose] def nerveOfSet (S : Set B) : Over (nerve Bᵒᵖ) :=
  Over.mk (nerveMap (Subtype.mono_coe (· ∈ S)).functor.op)

/-- The inclusion of nerves induced by an inclusion of sets of elements. -/
@[expose] def nerveOfSetMap {S T : Set B} (h : S ⊆ T) :
    nerve (S : Type u)ᵒᵖ ⟶ nerve (T : Type u)ᵒᵖ :=
  nerveMap (Monotone.functor (f := Set.inclusion h) fun _ _ hab ↦ hab).op

/-- Inclusions of sets of elements lie over the nerve of the opposite preorder. -/
theorem nerveOfSetMap_hom {S T : Set B} (h : S ⊆ T) :
    nerveOfSetMap h ≫ (nerveOfSet T).hom = (nerveOfSet S).hom :=
  rfl

instance mono_nerveOfSetMap {S T : Set B} (h : S ⊆ T) : Mono (nerveOfSetMap h) := by
  have (d : SimplexCategoryᵒᵖ) : Mono ((nerveOfSetMap h).app d) := by
    rw [mono_iff_injective]
    intro x y hxy
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    have hi := congrArg (fun σ : ComposableArrows _ d.unop.len ↦ (σ.obj i).unop.1) hxy
    exact congrArg op (Subtype.ext hi)
  exact NatTrans.mono_of_mono_app _

/-- The free diagram on the nerve of `Sᵒᵖ` maps to the characteristic presheaf of the sieve
`S`. A simplex at `V` has an arrow which shows that its last vertex lies above `V`. -/
@[expose] def freeDiagramToSieve (S : Set B) (hS : IsLowerSet S) :
    leftAdjointFunctor.obj (nerveOfSet S) ⟶ sieveSimplicialPresheaf S hS where
  app V :=
    { app d := ↾fun s : LeftAdjointSimplex (nerveOfSet S) V d ↦
        ULift.up (PLift.up (by
          obtain ⟨x, σ, h, f⟩ := s
          subst h
          exact hS (leOfHom f.unop) (x.obj (Fin.last _)).unop.2))
      naturality _ _ _ := by ext x; rfl }
  naturality _ _ _ := by ext d x; rfl

/-- The elements of `S` above `V`, in the opposite order. -/
private abbrev AboveInSieve (S : Set B) (V : Bᵒᵖ) :=
  ObjectProperty.FullSubcategory fun W : (S : Type u)ᵒᵖ ↦ V.unop ≤ W.unop.1

/-- The value of the free diagram at `V` is the nerve of the elements of `S` above `V`. -/
private def freeDiagramValueIso (S : Set B) (V : Bᵒᵖ) :
    (leftAdjointFunctor.obj (nerveOfSet S)).obj V ≅ nerve (AboveInSieve S V) where
  hom :=
    { app d := ↾fun s : LeftAdjointSimplex (nerveOfSet S) V d ↦
        ObjectProperty.lift _ s.simplex fun i ↦ by
          obtain ⟨x, σ, h, f⟩ := s
          subst h
          exact (leOfHom f.unop).trans (leOfHom (x.map (homOfLE (Fin.le_last i))).unop)
      naturality _ _ _ := rfl }
  inv :=
    { app d := ↾fun τ : ComposableArrows (AboveInSieve S V) d.unop.len ↦
        (⟨τ ⋙ ObjectProperty.ι _, _, rfl, (homOfLE (τ.obj (Fin.last _)).2).op⟩ :
          LeftAdjointSimplex (nerveOfSet S) V d)
      naturality _ _ _ := rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, σ, h, f⟩
    subst h
    rfl
  inv_hom_id := rfl

/-- The free diagram on the nerve of `Sᵒᵖ` is objectwise equivalent to the characteristic
presheaf of `S`. -/
theorem weakEquivalence_freeDiagramToSieve (S : Set B) (hS : IsLowerSet S) :
    WeakEquivalence (freeDiagramToSieve S hS) := by
  rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  intro V
  by_cases hV : V.unop ∈ S
  · have hT : IsTerminal (⟨op ⟨V.unop, hV⟩, le_rfl⟩ : AboveInSieve S V) :=
      IsTerminal.ofUniqueHom (fun W ↦ ObjectProperty.homMk (homOfLE W.2).op)
        fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
    have hN := (isWeaklyContractible_iff_of_iso (freeDiagramValueIso S V)).2
      (isWeaklyContractible_nerve_of_isTerminal hT)
    let e : (sieveSimplicialPresheaf S hS).obj V ≅ (Δ[0] : SSet.{u}) :=
      { hom := stdSimplex.isTerminalObj₀.from _
        inv := { app _ := ↾fun _ ↦ ULift.up (PLift.up hV)
                 naturality _ _ _ := by ext x; rfl }
        hom_inv_id := by ext n x; rfl
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    let : IsIso e.hom := e.isIso_hom
    have h : (freeDiagramToSieve S hS).app V ≫ e.hom = stdSimplex.isTerminalObj₀.from _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ e.hom).1
      (h.symm ▸ hN)
  · let g : (sieveSimplicialPresheaf S hS).obj V ⟶
        (leftAdjointFunctor.obj (nerveOfSet S)).obj V :=
      { app _ := ↾fun x ↦ (hV x.down.down).elim
        naturality _ _ _ := by ext x; exact (hV x.down.down).elim }
    have : IsIso ((freeDiagramToSieve S hS).app V) := by
      refine ⟨g, ?_, ?_⟩
      · ext d x
        exact (hV (((freeDiagramToSieve S hS).app V).app d x).down.down).elim
      · ext d x
        exact (hV x.down.down).elim
    exact simplicialGeometricWeakEquivalences.of_isIso _

/-- The simplex of a point in each degree. -/
private def pointSimplex (d : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj d :=
  stdSimplex.objMk (OrderHom.const _ 0)

private theorem eq_pointSimplex {d : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj d) :
    x = pointSimplex d :=
  stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- The free diagram on the vertex `U` is the representable presheaf of `U`. -/
private def freeVertexIso (U : B) :
    leftAdjointFunctor.obj (Over.mk (nervePoint.{u, u} (op U))) ≅
      representableSimplicialPresheaf U where
  hom :=
    { app V :=
        { app d := ↾fun s : LeftAdjointSimplex (Over.mk (nervePoint.{u, u} (op U))) V d ↦
            ULift.up (PLift.up (by
              obtain ⟨x, σ, h, f⟩ := s
              subst h
              exact leOfHom f.unop))
          naturality _ _ _ := by ext x; rfl }
      naturality _ _ _ := by ext d x; rfl }
  inv :=
    { app V :=
        { app d := ↾fun x ↦
            (⟨pointSimplex d, (Functor.const _).obj (op U), rfl, (homOfLE x.down.down).op⟩ :
              LeftAdjointSimplex (Over.mk (nervePoint.{u, u} (op U))) V d)
          naturality _ _ _ := by ext x; rfl }
      naturality _ _ _ := by ext d x; rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext V
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, σ, h, f⟩
    subst h
    obtain rfl := eq_pointSimplex x
    rfl
  inv_hom_id := by ext V d x; rfl

/-- Over any preorder the representable characteristic presheaf is projectively cofibrant.
`isProjectivelyCofibrant_representableSimplicialPresheaf` proves this when `B` has meets. -/
theorem isCofibrant_representableSimplicialPresheaf (U : B) :
    IsCofibrant (representableSimplicialPresheaf U) := by
  let := isCofibrant_leftAdjointFunctor_obj (Over.mk (nervePoint.{u, u} (op U)))
  exact isCofibrant_of_cofibration (freeVertexIso U).hom

/-- Let `F` be objectwise Kan and let `S` be a sieve of elements below `U`. Then `F` is local
at `S` exactly when sections of the relative nerve of `F` over the nerve of `{V // V ≤ U}ᵒᵖ`
restrict to sections over the nerve of `Sᵒᵖ` by a weak equivalence. -/
theorem isLocalAtCoveringSieve_iff_sectionSpaceRestriction (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) {U : B} {S : Set B} (hS : IsLowerSet S)
    (hU : ∀ V ∈ S, V ≤ U) :
    IsLocalAtCoveringSieve F hS hU ↔ simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (nerveOfSetMap (T := Set.Iic U) hU) (relativeNerveProjection F)
        (nerveOfSet (Set.Iic U)).hom) := by
  let k : nerveOfSet S ⟶ nerveOfSet (Set.Iic U) := Over.homMk (nerveOfSetMap hU) rfl
  let a := freeDiagramToSieve S hS
  let b : leftAdjointFunctor.obj (nerveOfSet (Set.Iic U)) ⟶ representableSimplicialPresheaf U :=
    freeDiagramToSieve (Set.Iic U) (IsLowerSet.Iic U)
  let := isCofibrant_leftAdjointFunctor_obj (nerveOfSet S)
  let := isCofibrant_leftAdjointFunctor_obj (nerveOfSet (Set.Iic U))
  let := isCofibrant_representableSimplicialPresheaf U
  let : WeakEquivalence a := weakEquivalence_freeDiagramToSieve S hS
  let : WeakEquivalence b := weakEquivalence_freeDiagramToSieve (Set.Iic U) (IsLowerSet.Iic U)
  have hb := weakEquivalence_mappingPrecomp hF b
  have hk : a ≫ sieveInclusion hS hU = leftAdjointFunctor.map k ≫ b := by
    ext V d x
    rfl
  rw [isLocalAtCoveringSieve_iff_of_cofibrant F hF hS hU a, hk,
    simplicialPresheafMappingPrecomp_comp]
  refine Iff.trans ⟨fun h ↦ ?_,
      fun h ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ hb h⟩
    (simplicialGeometricWeakEquivalences_sectionSpaceRestriction_iff
      (nerveOfSetMap (T := Set.Iic U) hU) (nerveOfSet (Set.Iic U)).hom F).symm
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ hb h

/-- The projective sheaf condition for a prescribed coverage says that sections of the relative
nerve restrict by weak equivalences along all covering sieves. -/
theorem isSimplicialPresheafSheaf_iff_sectionSpaceRestriction (covers : B → Set B → Prop)
    (F : Bᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex) :
    IsSimplicialPresheafSheaf covers F ↔
      ∀ (U : B) (S : Set B) (_ : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U), covers U S →
        simplicialGeometricWeakEquivalences
          (sectionSpaceRestriction (nerveOfSetMap (T := Set.Iic U) hU)
            (relativeNerveProjection F) (nerveOfSet (Set.Iic U)).hom) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun hS ↦ forall_congr' fun hU ↦
    imp_congr_right fun _ ↦ isLocalAtCoveringSieve_iff_sectionSpaceRestriction F hF hS hU

end Sieve

end

end HigherToposTheory
