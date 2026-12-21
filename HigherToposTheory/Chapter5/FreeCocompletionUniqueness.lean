module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.CoherentHomotopyFibers
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# Uniqueness of free cocompletions

[HTT Remark 5.3.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=430),
April 2017, printed p. 412.

Let `j : C ⟶ P` have the universal property `IsFreeCocompletion 𝒦 R`. Functors out of `C`
carrying `R` to colimit diagrams have contractible spaces of extensions to functors out of `P`
preserving the colimits indexed by `𝒦`. Two maps with the property are therefore related by an
equivalence of their targets, and the space of such comparisons is contractible. Conversely the
property is transported along equivalences of `P` and homotopies of `j`, so it determines `j`
exactly up to equivalence.

Everything here assumes that a map with the property is given. Its existence is Proposition
5.3.6.2, which is not proved here. The shapes of the diagrams in `R` need not belong to `𝒦`: that
composition with `j` carries `R` to colimit diagrams is already part of the property.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (exists_coherentCylinder_of_functionSpaceIsoClass_eq
  functionSpaceIsoClass_eq_of_coherentCylinder mono_rightConeInclusion)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

/-- Homotopy of functors is isomorphism of the corresponding vertices of the internal Hom. -/
theorem areHomotopic_iff_nonempty_iso {C D : SSet.{v}} (f g : C ⟶ D) :
    AreHomotopic f g ↔ Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv C D f) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv C D g)) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  rfl

/-- Carrying a collection of diagrams to colimit diagrams only depends on the functor up to
homotopy. -/
theorem CarriesToColimits.of_areHomotopic {C D : SSet.{v}} [D.Quasicategory]
    {R : DiagramCollection C} {f g : C ⟶ D} (h : AreHomotopic f g) (hf : CarriesToColimits R f) :
    CarriesToColimits R g :=
  fun _ p hp ↦ (isColimitDiagram_comp_iff_of_areHomotopic h p).1 (hf p hp)

/-- Preservation of colimits only depends on the functor up to homotopy. -/
theorem PreservesColimitsIndexedBy.of_areHomotopic {𝒦 : ObjectProperty SSet.{v}}
    {C D : SSet.{v}} [D.Quasicategory] {f g : C ⟶ D} (h : AreHomotopic f g)
    (hf : PreservesColimitsIndexedBy 𝒦 f) : PreservesColimitsIndexedBy 𝒦 g :=
  fun _ hK p hp ↦ (isColimitDiagram_comp_iff_of_areHomotopic h p).1 (hf hK p hp)

theorem PreservesColimitsIndexedBy.comp {𝒦 : ObjectProperty SSet.{v}} {C D E : SSet.{v}}
    {f : C ⟶ D} {g : D ⟶ E} (hf : PreservesColimitsIndexedBy 𝒦 f)
    (hg : PreservesColimitsIndexedBy 𝒦 g) : PreservesColimitsIndexedBy 𝒦 (f ≫ g) :=
  fun K hK p hp ↦ (congrArg (IsColimitDiagram (K := K)) (Category.assoc p f g)).mp
    (hg hK _ (hf hK p hp))

private theorem saturated {C D : SSet.{v}} {p : (C ⟶ D) → Prop}
    (h : ∀ {f g : C ⟶ D}, AreHomotopic f g → p f → p g)
    {x y : ((ihom C).obj D).HomotopyCategory} (e : x ≅ y)
    (hy : p ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv y))) :
    p ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)) := by
  refine h ((areHomotopic_iff_nonempty_iso _ _).2 ?_) hy
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨e.symm⟩

/-! ### Categorical equivalences and colimits -/

private theorem exists_homotopyInverse {P P' : SSet.{v}} [P.Quasicategory] [P'.Quasicategory]
    {e : P ⟶ P'} (he : categoricalEquivalences e) :
    ∃ s : P' ⟶ P, AreHomotopic (e ≫ s) (𝟙 P) ∧ AreHomotopic (s ≫ e) (𝟙 P') := by
  obtain ⟨s, h, h'⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h'⟩

/-- A categorical equivalence preserves all colimits. -/
theorem PreservesColimitsIndexedBy.of_categoricalEquivalences (𝒦 : ObjectProperty SSet.{v})
    {P P' : SSet.{v}} [P.Quasicategory] [P'.Quasicategory] {e : P ⟶ P'}
    (he : categoricalEquivalences e) : PreservesColimitsIndexedBy 𝒦 e :=
  fun _ _ q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq

/-- Precomposition with a categorical equivalence detects preservation of colimits. -/
theorem preservesColimitsIndexedBy_comp_iff {𝒦 : ObjectProperty SSet.{v}}
    {P P' D : SSet.{v}} [P.Quasicategory] [P'.Quasicategory] [D.Quasicategory] {e : P ⟶ P'}
    (he : categoricalEquivalences e) (f : P' ⟶ D) :
    PreservesColimitsIndexedBy 𝒦 (e ≫ f) ↔ PreservesColimitsIndexedBy 𝒦 f := by
  refine ⟨fun h K hK q hq ↦ ?_,
    fun h ↦ (PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦 he).comp h⟩
  obtain ⟨s, _, hs⟩ := exists_homotopyInverse he
  have hq' : IsColimitDiagram (q ≫ s) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences he _).1
      ((congrArg (IsColimitDiagram (K := K)) (Category.assoc q s e)).mpr
        ((isColimitDiagram_comp_iff_of_areHomotopic hs q).2
          ((congrArg (IsColimitDiagram (K := K)) (Category.comp_id q)).mpr hq)))
  have h' := h hK _ hq'
  have hh : AreHomotopic (s ≫ e ≫ f) f := by
    have := hs.comp_right f
    rwa [Category.assoc, Category.id_comp] at this
  exact (isColimitDiagram_comp_iff_of_areHomotopic hh q).1
    ((congrArg (IsColimitDiagram (K := K)) (Category.assoc q s (e ≫ f))).mp h')

/-- Existence of colimits is invariant under categorical equivalence. The colimit diagram
extends the given diagram strictly. -/
theorem AdmitsColimitsIndexedBy.of_categoricalEquivalences {𝒦 : ObjectProperty SSet.{v}}
    {P P' : SSet.{v}} [P.Quasicategory] [P'.Quasicategory] {e : P ⟶ P'}
    (he : categoricalEquivalences e) (hP : AdmitsColimitsIndexedBy 𝒦 P) :
    AdmitsColimitsIndexedBy 𝒦 P' := by
  intro K hK d
  obtain ⟨B, _, s, r, t, _, _, hr, ht⟩ := he.exists_brownFactorization
  obtain ⟨b⟩ := ((ht (initial.to K) (inferInstanceAs (Mono _))).sq_hasLift
    (CommSq.mk (show initial.to B ≫ t = initial.to K ≫ d from initial.hom_ext _ _))).exists_lift
  obtain ⟨c, hc, hcol⟩ := hP hK (b.l ≫ r)
  obtain ⟨l⟩ := ((hr (simplicialRightConeDiagram.app K) (mono_rightConeInclusion K)).sq_hasLift
    (CommSq.mk (show b.l ≫ r = simplicialRightConeDiagram.app K ≫ c from hc.symm))).exists_lift
  refine ⟨l.l ≫ t, by rw [← Category.assoc, l.fac_left, b.fac_right], ?_⟩
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms ht) _).2
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalence_of_rlp_monomorphisms hr) _).1
          ((congrArg (IsColimitDiagram (K := K)) l.fac_right).mpr hcol))

/-! ### The space of extensions -/

/-- The space of extensions of `g : C ⟶ D` along `j : C ⟶ P`: pairs of a functor `f : P ⟶ D`
preserving the colimits indexed by `𝒦` and a coherent isomorphism in `Fun(C, D)` from `j ≫ f`
to `g`. -/
def extensionSpace (𝒦 : ObjectProperty SSet.{v}) {C P D : SSet.{v}} (j : C ⟶ P) (g : C ⟶ D) :
    SSet.{v} :=
  coherentFiber ((functorsPreservingColimits 𝒦 P D).ι ≫ (pre j).app D)
    (functionSpaceVertexEquiv C D g)

namespace IsFreeCocompletion

variable {𝒦 : ObjectProperty SSet.{v}} {C P : SSet.{v}} {R : DiagramCollection C} {j : C ⟶ P}

/-- Following `j` by a functor that preserves the colimits indexed by `𝒦` carries `R` to colimit
diagrams. The shapes of `R` need not belong to `𝒦`. -/
theorem carriesToColimits_comp (h : IsFreeCocompletion 𝒦 R j) {D : SSet.{v}} [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy 𝒦 D) {f : P ⟶ D} (hf : PreservesColimitsIndexedBy 𝒦 f) :
    CarriesToColimits R (j ≫ f) := by
  obtain ⟨r, hr, _⟩ := h.equivalence D hD
  have h' := mem_of_factorization r hr
    ((functionSpaceVertexEquiv_mem_functorsPreservingColimits f).2 hf)
  rwa [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at h'

/-- A functor carrying `R` to colimit diagrams has a contractible space of extensions to a
functor preserving the colimits indexed by `𝒦`. -/
theorem extensionSpace_contractibleKan (h : IsFreeCocompletion 𝒦 R j) {D : SSet.{v}}
    [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D) {g : C ⟶ D}
    (hg : CarriesToColimits R g) :
    (extensionSpace 𝒦 j g).KanComplex ∧
      trivialKanFibrations (terminal.from (extensionSpace 𝒦 j g)) := by
  obtain ⟨r, hr, hw⟩ := h.equivalence D hD
  let : (functorsPreservingColimits 𝒦 P D : SSet.{v}).Quasicategory :=
    fullSubcategory_quasicategory _
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine coherentFiber_contractibleKan hw hr ?_
  change CarriesToColimits R ((functionSpaceVertexEquiv C D).symm (functionSpaceVertexEquiv C D g))
  rwa [Equiv.symm_apply_apply]

/-- Every functor carrying `R` to colimit diagrams extends along `j`, up to homotopy, to a
functor preserving the colimits indexed by `𝒦`. -/
theorem exists_extension (h : IsFreeCocompletion 𝒦 R j) {D : SSet.{v}} [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy 𝒦 D) {g : C ⟶ D} (hg : CarriesToColimits R g) :
    ∃ f : P ⟶ D, PreservesColimitsIndexedBy 𝒦 f ∧ AreHomotopic (j ≫ f) g := by
  have hc := (h.extensionSpace_contractibleKan hD hg).2
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hc
  obtain ⟨a, ha⟩ := coherentFiber.exists_iso hc
  obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv P D).surjective a.val
  refine ⟨f, (functionSpaceVertexEquiv_mem_functorsPreservingColimits f).1 (hf ▸ a.property),
    (areHomotopic_iff_nonempty_iso _ _).2 ?_⟩
  rw [← functionSpaceVertexEquiv_pre, hf]
  exact ha

/-- Functors preserving the colimits indexed by `𝒦` are homotopic if their composites with `j`
are. -/
theorem areHomotopic_of_comp (h : IsFreeCocompletion 𝒦 R j) {D : SSet.{v}} [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy 𝒦 D) {f f' : P ⟶ D} (hf : PreservesColimitsIndexedBy 𝒦 f)
    (hf' : PreservesColimitsIndexedBy 𝒦 f') (hff : AreHomotopic (j ≫ f) (j ≫ f')) :
    AreHomotopic f f' := by
  have hc := (h.extensionSpace_contractibleKan hD (h.carriesToColimits_comp hD hf')).2
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hc
  let A := functorsPreservingColimits 𝒦 P D
  let a : (A : SSet.{v}) _⦋0⦌ := ⟨functionSpaceVertexEquiv P D f,
    (functionSpaceVertexEquiv_mem_functorsPreservingColimits f).2 hf⟩
  let a' : (A : SSet.{v}) _⦋0⦌ := ⟨functionSpaceVertexEquiv P D f',
    (functionSpaceVertexEquiv_mem_functorsPreservingColimits f').2 hf'⟩
  obtain ⟨d⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hff
  rw [← functionSpaceVertexEquiv_pre] at d
  obtain ⟨i⟩ := coherentFiber.nonempty_iso hc (a := a) (a' := a') d
    (eqToIso (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre j f')))
  exact (areHomotopic_iff_nonempty_iso _ _).2 ⟨(mapHomotopyCategory A.ι).mapIso i⟩

/-! ### Uniqueness -/

/-- Any comparison between two free cocompletions with the same data is a categorical
equivalence. -/
theorem categoricalEquivalences_of_comparison (h : IsFreeCocompletion 𝒦 R j) {P' : SSet.{v}}
    {j' : C ⟶ P'} (h' : IsFreeCocompletion 𝒦 R j') {e : P ⟶ P'}
    (he : PreservesColimitsIndexedBy 𝒦 e) (hj : AreHomotopic (j ≫ e) j') :
    categoricalEquivalences e := by
  let : P.Quasicategory := h.quasicategory
  let : P'.Quasicategory := h'.quasicategory
  obtain ⟨s, hs, hj'⟩ := h'.exists_extension h.admits h.carriesToColimits
  refine (categoricalEquivalences_iff_exists_inverse e).2 ⟨s, ?_, ?_⟩
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply h.areHomotopic_of_comp h.admits (he.comp hs) (.id 𝒦 P)
    rw [← Category.assoc, Category.comp_id]
    exact (hj.comp_right s).trans hj'
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply h'.areHomotopic_of_comp h'.admits (hs.comp he) (.id 𝒦 P')
    rw [← Category.assoc, Category.comp_id]
    exact (hj'.comp_right e).trans hj

/-- If `j` and `j'` have the same universal property, some functor preserving the colimits
indexed by `𝒦` carries `j` to `j'` up to homotopy, and it is a categorical equivalence. -/
theorem exists_comparison (h : IsFreeCocompletion 𝒦 R j) {P' : SSet.{v}} {j' : C ⟶ P'}
    (h' : IsFreeCocompletion 𝒦 R j') :
    ∃ e : P ⟶ P', PreservesColimitsIndexedBy 𝒦 e ∧ categoricalEquivalences e ∧
      AreHomotopic (j ≫ e) j' := by
  let : P'.Quasicategory := h'.quasicategory
  obtain ⟨e, he, hj⟩ := h.exists_extension h'.admits h'.carriesToColimits
  exact ⟨e, he, h.categoricalEquivalences_of_comparison h' he hj, hj⟩

/-- Two comparisons between free cocompletions with the same data are homotopic. -/
theorem comparison_unique (h : IsFreeCocompletion 𝒦 R j) {P' : SSet.{v}} {j' : C ⟶ P'}
    (h' : IsFreeCocompletion 𝒦 R j') {e e' : P ⟶ P'} (he : PreservesColimitsIndexedBy 𝒦 e)
    (he' : PreservesColimitsIndexedBy 𝒦 e') (hj : AreHomotopic (j ≫ e) j')
    (hj' : AreHomotopic (j ≫ e') j') : AreHomotopic e e' := by
  let : P'.Quasicategory := h'.quasicategory
  exact h.areHomotopic_of_comp h'.admits he he' (hj.trans hj'.symm)

/-- The space of comparisons between two free cocompletions with the same data, each with its
coherent isomorphism from `j ≫ e` to `j'`, is a contractible Kan complex. -/
theorem comparisonSpace_contractibleKan (h : IsFreeCocompletion 𝒦 R j) {P' : SSet.{v}}
    {j' : C ⟶ P'} (h' : IsFreeCocompletion 𝒦 R j') :
    (extensionSpace 𝒦 j j').KanComplex ∧
      trivialKanFibrations (terminal.from (extensionSpace 𝒦 j j')) := by
  let : P'.Quasicategory := h'.quasicategory
  exact h.extensionSpace_contractibleKan h'.admits h'.carriesToColimits

/-! ### Transport -/

/-- The universal property is transported along a categorical equivalence of the target. -/
theorem comp_categoricalEquivalences (h : IsFreeCocompletion 𝒦 R j) {P' : SSet.{v}}
    [P'.Quasicategory] {e : P ⟶ P'} (he : categoricalEquivalences e) :
    IsFreeCocompletion 𝒦 R (j ≫ e) := by
  let : P.Quasicategory := h.quasicategory
  refine ⟨inferInstance, h.admits.of_categoricalEquivalences he, fun D _ hD ↦ ?_⟩
  obtain ⟨r, hr, hw⟩ := h.equivalence D hD
  let A := functorsPreservingColimits 𝒦 P' D
  let B := functorsPreservingColimits 𝒦 P D
  let ρ : (A : SSet.{v}) ⟶ B := Subcomplex.lift (A.ι ≫ (pre e).app D)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv P' D).surjective x.val
      have hx := x.property
      rw [← hf, functionSpaceVertexEquiv_mem_functorsPreservingColimits] at hx
      change PreservesColimitsIndexedBy 𝒦
        ((functionSpaceVertexEquiv P D).symm (((pre e).app D).app _ x.val))
      rw [← hf, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact (preservesColimitsIndexedBy_comp_iff he f).2 hx)
  have hρ : ρ ≫ B.ι = A.ι ≫ (pre e).app D := Subcomplex.lift_ι _ _
  have hρw : categoricalEquivalences ρ := by
    refine categoricalEquivalence_of_fullSubcategory_square _ _ ((pre e).app D)
      ((SSet.categoricalEquivalences_iff_pre e).1 he D) ρ hρ (fun x hx ↦ ?_)
      (saturated PreservesColimitsIndexedBy.of_areHomotopic)
    obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv P' D).surjective x
    rw [functionSpaceVertexEquiv_pre] at hx
    change PreservesColimitsIndexedBy 𝒦 ((functionSpaceVertexEquiv P D).symm
      (functionSpaceVertexEquiv P D (e ≫ f))) at hx
    rw [Equiv.symm_apply_apply] at hx
    change PreservesColimitsIndexedBy 𝒦 ((functionSpaceVertexEquiv P' D).symm
      (functionSpaceVertexEquiv P' D f))
    rw [Equiv.symm_apply_apply]
    exact (preservesColimitsIndexedBy_comp_iff he f).1 hx
  refine ⟨ρ ≫ r, ?_, categoricalEquivalences.comp_mem _ _ hρw hw⟩
  rw [Category.assoc, hr, ← Category.assoc, hρ, Category.assoc, pre_map]
  rfl

/-- The universal property is invariant under homotopy of the map `j`. -/
theorem of_areHomotopic (h : IsFreeCocompletion 𝒦 R j) {j' : C ⟶ P} (hj : AreHomotopic j j') :
    IsFreeCocompletion 𝒦 R j' := by
  let : P.Quasicategory := h.quasicategory
  refine ⟨h.quasicategory, h.admits, fun D _ hD ↦ ?_⟩
  obtain ⟨r, hr, hw⟩ := h.equivalence D hD
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hj)
  let U := C ⊗ coherentIso.{v}
  let i (v : coherentIso.{v} _⦋0⦌) : C ⟶ U := lift (𝟙 C) (SSet.const v)
  let F := functorsCarryingToColimits R D
  let W : ((ihom U).obj D).Subcomplex := fullSubcategory _ fun x ↦
    CarriesToColimits R (i coherentIso.x₀ ≫
      (functionSpaceVertexEquiv U D).symm (HomotopyCategory.objEquiv x))
  have hi (k : U ⟶ D) : AreHomotopic (i coherentIso.x₀ ≫ k) (i coherentIso.x₁ ≫ k) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder k rfl rfl)
  have hW (k : U ⟶ D) : functionSpaceVertexEquiv U D k ∈ W.obj (op ⦋0⦌) ↔
      CarriesToColimits R (i coherentIso.x₀ ≫ k) := by
    rw [mem_fullSubcategory_obj_zero]
    exact iff_of_eq (congrArg (fun k ↦ CarriesToColimits R (i coherentIso.x₀ ≫ k))
      (Equiv.symm_apply_apply _ k))
  have key (v : coherentIso.{v} _⦋0⦌) (hv : ∀ k : U ⟶ D,
      CarriesToColimits R (i coherentIso.x₀ ≫ k) ↔ CarriesToColimits R (i v ≫ k)) :
      ∃ ρ : (W : SSet.{v}) ⟶ F, ρ ≫ F.ι = W.ι ≫ (pre (i v)).app D ∧
        categoricalEquivalences ρ := by
    let ρ : (W : SSet.{v}) ⟶ F := Subcomplex.lift (W.ι ≫ (pre (i v)).app D)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        obtain ⟨k, hk⟩ := (functionSpaceVertexEquiv U D).surjective x.val
        have hx := x.property
        rw [← hk, hW, hv] at hx
        change CarriesToColimits R
          ((functionSpaceVertexEquiv C D).symm (((pre (i v)).app D).app _ x.val))
        rw [← hk, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
        exact hx)
    have hρ : ρ ≫ F.ι = W.ι ≫ (pre (i v)).app D := Subcomplex.lift_ι _ _
    refine ⟨ρ, hρ, categoricalEquivalence_of_fullSubcategory_square _ _ ((pre (i v)).app D)
      ((SSet.categoricalEquivalences_iff_pre (i v)).1
        (coherentIso.categoricalEquivalence_cylinder_endpoint C v) D) ρ hρ (fun x hx ↦ ?_)
      (saturated CarriesToColimits.of_areHomotopic)⟩
    obtain ⟨k, rfl⟩ := (functionSpaceVertexEquiv U D).surjective x
    rw [functionSpaceVertexEquiv_pre] at hx
    change CarriesToColimits R ((functionSpaceVertexEquiv C D).symm
      (functionSpaceVertexEquiv C D (i v ≫ k))) at hx
    rw [Equiv.symm_apply_apply] at hx
    exact (mem_fullSubcategory_obj_zero _ _).1 ((hW k).2 ((hv k).2 hx))
  obtain ⟨ρ₀, hρ₀, hw₀⟩ := key coherentIso.x₀ fun _ ↦ Iff.rfl
  obtain ⟨ρ₁, hρ₁, hw₁⟩ := key coherentIso.x₁ fun k ↦
    ⟨.of_areHomotopic (hi k), .of_areHomotopic (hi k).symm⟩
  let A := functorsPreservingColimits 𝒦 P D
  let σ : (A : SSet.{v}) ⟶ W := Subcomplex.lift (A.ι ≫ (pre H).app D)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv P D).surjective x.val
      have hx := x.property
      rw [← hf, functionSpaceVertexEquiv_mem_functorsPreservingColimits] at hx
      change CarriesToColimits R (i coherentIso.x₀ ≫
        (functionSpaceVertexEquiv U D).symm (((pre H).app D).app _ x.val))
      rw [← hf, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, ← Category.assoc,
        show i coherentIso.x₀ ≫ H = j from h₀]
      exact h.carriesToColimits_comp hD hx)
  have hσ : σ ≫ W.ι = A.ι ≫ (pre H).app D := Subcomplex.lift_ι _ _
  have comp (v : coherentIso.{v} _⦋0⦌) {ρ : (W : SSet.{v}) ⟶ F}
      (hρ : ρ ≫ F.ι = W.ι ≫ (pre (i v)).app D) :
      (σ ≫ ρ) ≫ F.ι = A.ι ≫ (pre (i v ≫ H)).app D := by
    rw [Category.assoc, hρ, ← Category.assoc, hσ, Category.assoc, pre_map]
    rfl
  have hσw : categoricalEquivalences σ := by
    apply categoricalEquivalences.of_postcomp σ ρ₀ hw₀
    have : σ ≫ ρ₀ = r := by
      apply (cancel_mono F.ι).1
      rw [comp _ hρ₀, hr, show i coherentIso.x₀ ≫ H = j from h₀]
    exact this ▸ hw
  refine ⟨σ ≫ ρ₁, ?_, categoricalEquivalences.comp_mem _ _ hσw hw₁⟩
  rw [comp _ hρ₁, show i coherentIso.x₁ ≫ H = j' from h₁]

/-- **HTT Remark 5.3.6.3**, the characterization up to equivalence. If `j : C ⟶ P` has the
universal property, then a map `j' : C ⟶ P'` to a quasicategory has it exactly when `j'` is
homotopic to `j ≫ e` for a categorical equivalence `e : P ⟶ P'`. That some `j` has the property
for given `𝒦` and `R` is Proposition 5.3.6.2, which is not proved here. -/
theorem iff_exists_categoricalEquivalence (h : IsFreeCocompletion 𝒦 R j) {P' : SSet.{v}}
    [P'.Quasicategory] (j' : C ⟶ P') : IsFreeCocompletion 𝒦 R j' ↔
      ∃ e : P ⟶ P', categoricalEquivalences e ∧ AreHomotopic (j ≫ e) j' :=
  ⟨fun h' ↦ (h.exists_comparison h').imp fun _ he ↦ he.2,
    fun ⟨_, he, hj⟩ ↦ (h.comp_categoricalEquivalences he).of_areHomotopic hj⟩

end IsFreeCocompletion

end

end HigherToposTheory
