module

public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import all LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Fibers of functors over the free-living isomorphism

For a map `φ : A ⟶ F` and a vertex `g` of `F`, `coherentFiber φ g` is the simplicial set of
pairs of a simplex of `A` and a family of free-living isomorphisms in `F` from its image to `g`.
If `A` and `F` are quasicategories and `φ` is a categorical equivalence onto a full subcategory
containing `g`, this simplicial set is a contractible Kan complex.
The proof extends the object over a monomorphism in `A` first and the family of isomorphisms
afterwards, by lifting against the restriction to the two endpoints.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- Pairs of an object of `A` and a coherent isomorphism in `F` from its image to `g`. -/
abbrev coherentFiber {A F : SSet.{u}} (φ : A ⟶ F) (g : F _⦋0⦌) : SSet.{u} :=
  pullback (pullback.snd φ (coherentIsoEvaluation F coherentIso.x₀) ≫
    coherentIsoEvaluation F coherentIso.x₁) (SSet.const g : (Δ[0] : SSet.{u}) ⟶ F)

namespace coherentFiber

variable {A F : SSet.{u}} (φ : A ⟶ F) (g : F _⦋0⦌)

/-- The object of `A` in a pair. -/
def object : coherentFiber φ g ⟶ A :=
  pullback.fst _ _ ≫ pullback.fst φ (coherentIsoEvaluation F coherentIso.x₀)

/-- The coherent isomorphism in a pair. -/
def family : coherentFiber φ g ⟶ (ihom coherentIso.{u}).obj F :=
  pullback.fst _ _ ≫ pullback.snd φ (coherentIsoEvaluation F coherentIso.x₀)

theorem family_source :
    family φ g ≫ coherentIsoEvaluation F coherentIso.x₀ = object φ g ≫ φ := by
  rw [family, object, Category.assoc, Category.assoc, pullback.condition]

theorem family_target : family φ g ≫ coherentIsoEvaluation F coherentIso.x₁ = SSet.const g := by
  rw [family, Category.assoc, pullback.condition, SSet.comp_const]

variable {φ g}

/-- A family of objects with coherent isomorphisms from the images to `g`. -/
def mk {T : SSet.{u}} (a : T ⟶ A) (h : T ⟶ (ihom coherentIso.{u}).obj F)
    (h₀ : h ≫ coherentIsoEvaluation F coherentIso.x₀ = a ≫ φ)
    (h₁ : h ≫ coherentIsoEvaluation F coherentIso.x₁ = SSet.const g) : T ⟶ coherentFiber φ g :=
  pullback.lift (pullback.lift a h h₀.symm) (stdSimplex.isTerminalObj₀.from T) (by
    rw [← Category.assoc, pullback.lift_snd, h₁, SSet.comp_const])

@[reassoc (attr := simp)]
theorem mk_object {T : SSet.{u}} (a : T ⟶ A) (h : T ⟶ (ihom coherentIso.{u}).obj F)
    (h₀ : h ≫ coherentIsoEvaluation F coherentIso.x₀ = a ≫ φ)
    (h₁ : h ≫ coherentIsoEvaluation F coherentIso.x₁ = SSet.const g) :
    mk a h h₀ h₁ ≫ object φ g = a := by
  rw [mk, object, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem mk_family {T : SSet.{u}} (a : T ⟶ A) (h : T ⟶ (ihom coherentIso.{u}).obj F)
    (h₀ : h ≫ coherentIsoEvaluation F coherentIso.x₀ = a ≫ φ)
    (h₁ : h ≫ coherentIsoEvaluation F coherentIso.x₁ = SSet.const g) :
    mk a h h₀ h₁ ≫ family φ g = h := by
  rw [mk, family, ← Category.assoc, pullback.lift_fst, pullback.lift_snd]

theorem hom_ext {T : SSet.{u}} {x y : T ⟶ coherentFiber φ g}
    (h₀ : x ≫ object φ g = y ≫ object φ g) (h₁ : x ≫ family φ g = y ≫ family φ g) : x = y := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [object, Category.assoc] using h₀
    · simpa only [family, Category.assoc] using h₁
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end coherentFiber

/-! ### The two endpoints of the free-living isomorphism -/

private def endpoints : endpointPair.{u} ⟶ coherentIso.{u} where
  app d := ↾fun b ↦ if b.down then
      (SSet.const (X := endpointPair) coherentIso.x₁).app d b
    else (SSet.const (X := endpointPair) coherentIso.x₀).app d b
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b⟩
    cases b
    · exact ConcreteCategory.congr_hom
        ((SSet.const (X := endpointPair) coherentIso.x₀).naturality f) ⟨false⟩
    · exact ConcreteCategory.congr_hom
        ((SSet.const (X := endpointPair) coherentIso.x₁).naturality f) ⟨true⟩

private instance : Mono endpoints.{u} := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).2
  have h₀ : ¬ (WalkingIso.equivBool WalkingIso.zero.{u} =
      WalkingIso.equivBool WalkingIso.one.{u}) :=
    fun h ↦ nomatch WalkingIso.equivBool.injective h
  rintro ⟨a⟩ ⟨b⟩ h
  have h' := congrArg (fun t : coherentIso.{u} _⦋n⦌ ↦ WalkingIso.equivBool (t.obj 0)) h
  cases a <;> cases b
  · rfl
  · exact (h₀ h').elim
  · exact (h₀ h'.symm).elim
  · rfl

private theorem endpoint_restriction {T X : SSet.{u}} (h : T ⟶ (ihom coherentIso.{u}).obj X) :
    h ≫ (pre endpoints).app X = curry (assembleDiscreteEndpoints
      (h ≫ coherentIsoEvaluation X coherentIso.x₀)
      (h ≫ coherentIsoEvaluation X coherentIso.x₁)) := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_pre_app, comp_coherentIsoEvaluation, comp_coherentIsoEvaluation]
  apply discreteEndpoint_hom_ext
  · rw [discreteEndpoint_assemble_false, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [discreteEndpoint_assemble_true, ← Category.assoc, ← Category.assoc]
    congr 1

private theorem curry_assemble_precomp {T U X : SSet.{u}} (i : T ⟶ U) (l r : U ⟶ X) :
    i ≫ curry (assembleDiscreteEndpoints l r) =
      curry (assembleDiscreteEndpoints (i ≫ l) (i ≫ r)) := by
  rw [← curry_natural_left]
  congr 1

private theorem curry_assemble_injective {T X : SSet.{u}} {l r l' r' : T ⟶ X}
    (h : curry (assembleDiscreteEndpoints l r) = curry (assembleDiscreteEndpoints l' r')) :
    l = l' ∧ r = r' := by
  have h' := curry_injective h
  exact ⟨congrArg (discreteEndpoint false T ≫ ·) h', congrArg (discreteEndpoint true T ≫ ·) h'⟩

/-- An isomorphism between vertices, from a coherent isomorphism. -/
theorem nonempty_iso_of_coherentIso {X : SSet.{u}} (w : coherentIso.{u} ⟶ X) :
    Nonempty (HomotopyCategory.mk (w.app (op ⦋0⦌) coherentIso.x₀) ≅
      HomotopyCategory.mk (w.app (op ⦋0⦌) coherentIso.x₁)) := by
  let e := coherentIso.invStructHom.map w
  refine ⟨⟨HomotopyCategory.homMk (coherentIso.hom.map w), HomotopyCategory.homMk e.inv, ?_, ?_⟩⟩
  · simpa using HomotopyCategory.homMk_comp_homMk e.homInvId
  · simpa using HomotopyCategory.homMk_comp_homMk e.invHomId

private theorem const_vertex {T X : SSet.{u}} (x : X _⦋0⦌) (t : T _⦋0⦌) :
    (SSet.const x : T ⟶ X).app (op ⦋0⦌) t = x := by
  have h := SSet.yonedaEquiv_comp (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T) (SSet.const x : T ⟶ X)
  rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  exact h.symm

/-- The coherent isomorphism at a vertex of the parameter of a family. -/
private def slice {T X : SSet.{u}} (h : T ⟶ (ihom coherentIso.{u}).obj X) (t : T _⦋0⦌) :
    coherentIso.{u} ⟶ X :=
  lift (𝟙 _) (SSet.const t) ≫ uncurry h

private theorem slice_vertex {T X : SSet.{u}} (h : T ⟶ (ihom coherentIso.{u}).obj X) (t : T _⦋0⦌)
    (v : coherentIso.{u} _⦋0⦌) : (slice h t).app (op ⦋0⦌) v = (uncurry h).app (op ⦋0⦌) (v, t) :=
  congrArg (fun z ↦ (uncurry h).app (op ⦋0⦌) (v, z)) (const_vertex t v)

private theorem slice_evaluation {T X : SSet.{u}} (h : T ⟶ (ihom coherentIso.{u}).obj X)
    (t : T _⦋0⦌) (v : coherentIso.{u} _⦋0⦌) :
    (slice h t).app (op ⦋0⦌) v = (h ≫ coherentIsoEvaluation X v).app (op ⦋0⦌) t := by
  rw [slice_vertex, comp_coherentIsoEvaluation]
  exact (congrArg (fun z ↦ (uncurry h).app (op ⦋0⦌) (z, t)) (const_vertex (T := T) v t)).symm

private theorem pointFamily_evaluation {X : SSet.{u}} (w : coherentIso.{u} ⟶ X)
    (v : coherentIso.{u} _⦋0⦌) :
    (curry (fst coherentIso.{u} Δ[0] ≫ w) : (Δ[0] : SSet.{u}) ⟶ _) ≫ coherentIsoEvaluation X v =
      SSet.const (w.app (op ⦋0⦌) v) := by
  rw [comp_coherentIsoEvaluation, uncurry_curry, ← SSet.const_comp, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-! ### Contractibility -/

private theorem rlp_evaluation (X : SSet.{u}) [X.Quasicategory] (v : coherentIso.{u} _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (coherentIsoEvaluation X v) := by
  let p : (Δ[0] : SSet.{u}) ⟶ coherentIso := SSet.const v
  have hp : categoricalAnodyneExtensions p := by
    refine ⟨stdSimplex.isTerminalObj₀.mono_from _, ?_⟩
    apply categoricalEquivalences.of_postcomp p (terminal.from coherentIso)
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
    let : IsIso (p ≫ terminal.from coherentIso) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact categoricalEquivalences.of_isIso _
  have key {T : SSet.{u}} (h : T ⟶ (ihom coherentIso.{u}).obj X) :
      h ≫ (pre p).app X = curry (snd (Δ[0] : SSet.{u}) T ≫ h ≫ coherentIsoEvaluation X v) := by
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, comp_coherentIsoEvaluation, ← Category.assoc,
      ← Category.assoc]
    congr 1
  intro K L i hi
  constructor
  intro a b sq
  obtain ⟨l⟩ := ((hp.rlp_pre (Q := X) i hi).sq_hasLift (CommSq.mk
    (show a ≫ (pre p).app X = i ≫ curry (snd (Δ[0] : SSet.{u}) L ≫ b) by
      rw [key, sq.w, ← curry_natural_left,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]))).exists_lift
  refine CommSq.HasLift.mk' ⟨l.l, l.fac_left, ?_⟩
  have h := congrArg (lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫ ·)
    (curry_injective ((key l.l).symm.trans l.fac_right))
  simpa only [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp] using h

private theorem isoClass_eq_of_family {T X : SSet.{u}} [X.Quasicategory]
    (h : T ⟶ (ihom coherentIso.{u}).obj X) :
    functionSpaceIsoClass (h ≫ coherentIsoEvaluation X coherentIso.x₀) =
      functionSpaceIsoClass (h ≫ coherentIsoEvaluation X coherentIso.x₁) :=
  (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy _ _).2 ⟨h, rfl, rfl⟩

/-- Maps in the same isomorphism class are categorical equivalences together. -/
theorem categoricalEquivalences_of_isoClass_eq {X Y : SSet.{u}} [Y.Quasicategory] {f f' : X ⟶ Y}
    (h : functionSpaceIsoClass f = functionSpaceIsoClass f') (hf : categoricalEquivalences f) :
    categoricalEquivalences f' := by
  intro Q _
  have he : (hoFunctor ⋙ isomorphismClasses).map ((pre f).app Q) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre f').app Q) := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨g, rfl⟩ : ∃ g : Y ⟶ Q, functionSpaceIsoClass g = x :=
      functionSpaceIsoClass_surjective _ _ x
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass]
    exact ((post_functionSpaceIsoClass f g).symm.trans (congrArg _ h)).trans
      (post_functionSpaceIsoClass f' g)
  exact he ▸ hf Q

section Path

variable {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (r : A ⟶ B)

private abbrev Path := pullback r (coherentIsoEvaluation B coherentIso.x₀)
private abbrev pathTarget : Path r ⟶ B :=
  pullback.snd r (coherentIsoEvaluation B coherentIso.x₀) ≫ coherentIsoEvaluation B coherentIso.x₁

private theorem categoricalFibrations_pathTarget : categoricalFibrations (pathTarget r) := by
  intro K L i hi
  constructor
  intro u b sq
  have hA : categoricalFibrations (terminal.from A) :=
    (quasicategory_iff_categoricalFibrations_terminal_from A).1 inferInstance
  let v := u ≫ pullback.fst r (coherentIsoEvaluation B coherentIso.x₀)
  let h := u ≫ pullback.snd r (coherentIsoEvaluation B coherentIso.x₀)
  have hv : h ≫ coherentIsoEvaluation B coherentIso.x₀ = v ≫ r := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨a⟩ := ((hA i hi).sq_hasLift
    (CommSq.mk (show v ≫ terminal.from A = i ≫ terminal.from L from
      terminal.hom_ext _ _))).exists_lift
  have hE : categoricalFibrations ((pre endpoints).app B) :=
    categoricalFibrations_of_quasicategoryIsofibrations (quasicategoryIsofibrations_pre_of_mono _ B)
  have hw : h ≫ (pre endpoints).app B = i ≫ curry (assembleDiscreteEndpoints (a.l ≫ r) b) := by
    have hb : i ≫ b = h ≫ coherentIsoEvaluation B coherentIso.x₁ := by
      rw [← sq.w, Category.assoc]
    rw [endpoint_restriction, curry_assemble_precomp, hv, ← Category.assoc, a.fac_left, hb]
  obtain ⟨l⟩ := ((hE i hi).sq_hasLift (CommSq.mk hw)).exists_lift
  have hl := curry_assemble_injective ((endpoint_restriction l.l).symm.trans l.fac_right)
  refine CommSq.HasLift.mk' ⟨pullback.lift a.l l.l hl.1.symm, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, a.fac_left]
    · rw [Category.assoc, pullback.lift_snd, l.fac_left]
  · rw [← Category.assoc, pullback.lift_snd]
    exact hl.2

private theorem rlp_pathTarget (hr : categoricalEquivalences r) :
    (monomorphisms SSet.{u}).rlp (pathTarget r) := by
  rw [← categoricalFibrations_inf_categoricalEquivalences]
  refine ⟨categoricalFibrations_pathTarget r, ?_⟩
  have hf : categoricalEquivalences (pullback.fst r (coherentIsoEvaluation B coherentIso.x₀)) :=
    categoricalEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback
        (IsPullback.of_hasPullback r (coherentIsoEvaluation B coherentIso.x₀)).flip
        (rlp_evaluation B _))
  apply categoricalEquivalences_of_isoClass_eq (isoClass_eq_of_family (pullback.snd _ _))
  rw [← pullback.condition]
  exact categoricalEquivalences.comp_mem _ _ hf hr

private theorem rlp_coherentFiber (hr : categoricalEquivalences r) (g : B _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (terminal.from (coherentFiber r g)) := by
  have h := (monomorphisms SSet.{u}).rlp.of_isPullback
    (IsPullback.of_hasPullback (pathTarget r) (SSet.const g : (Δ[0] : SSet.{u}) ⟶ B))
      (rlp_pathTarget r hr)
  rw [show terminal.from (coherentFiber r g) = pullback.snd (pathTarget r) (SSet.const g) ≫
    terminal.from (Δ[0] : SSet.{u}) from terminal.hom_ext _ _]
  let : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ h (rlp_of_isIso _ _)

end Path

/-! ### Full subcategories -/

section FullSubcategory

variable {A F : SSet.{u}} {Q : ObjectProperty F.HomotopyCategory}

private theorem family_lift {T : SSet.{u}} (h : T ⟶ (ihom coherentIso.{u}).obj F) {g : F _⦋0⦌}
    (hg : Q (HomotopyCategory.mk g))
    (h₀ : ∀ t : T _⦋0⦌, Q (HomotopyCategory.mk
      ((h ≫ coherentIsoEvaluation F coherentIso.x₀).app (op ⦋0⦌) t)))
    (h₁ : h ≫ coherentIsoEvaluation F coherentIso.x₁ = SSet.const g) :
    ∃ h' : T ⟶ (ihom coherentIso.{u}).obj (fullSubcategory F Q : SSet.{u}),
      h' ≫ (ihom coherentIso.{u}).map (fullSubcategory F Q).ι = h := by
  have hr : Subcomplex.range (uncurry h) ≤ fullSubcategory F Q := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨j, t⟩
    have ht : (slice h t).app (op ⦋0⦌) coherentIso.x₁ = g := by
      rw [slice_evaluation, h₁, const_vertex]
    have hj : j = coherentIso.x₀ ∨ j = coherentIso.x₁ := by
      have hCases : ∀ w : WalkingIso.{u}, w = WalkingIso.zero ∨ w = WalkingIso.one := by
        rintro ⟨⟨b⟩⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (hCases (nerveEquiv j)).imp (fun h ↦ nerveEquiv.injective h)
        (fun h ↦ nerveEquiv.injective h)
    change Q (HomotopyCategory.mk ((uncurry h).app (op ⦋0⦌) (j, t)))
    rw [← slice_vertex]
    rcases hj with rfl | rfl
    · rw [slice_evaluation]
      exact h₀ t
    · exact ht.symm ▸ hg
  refine ⟨curry (Subcomplex.lift (uncurry h) hr), ?_⟩
  rw [← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]

private theorem evaluation_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (v : coherentIso.{u} _⦋0⦌) :
    (ihom coherentIso.{u}).map f ≫ coherentIsoEvaluation Y v = coherentIsoEvaluation X v ≫ f := by
  rw [comp_coherentIsoEvaluation, ← Category.id_comp ((ihom coherentIso.{u}).map f),
    uncurry_natural_right, ← Category.id_comp (coherentIsoEvaluation X v),
    comp_coherentIsoEvaluation, Category.assoc, Category.assoc]

/-- If `φ` corestricts to a categorical equivalence onto a full subcategory which contains `g`,
then the objects of `A` with a coherent isomorphism from their image to `g` form a contractible
Kan complex. The full subcategory need not be closed under isomorphism, because both ends of
every isomorphism in the fiber already lie in it. -/
theorem coherentFiber_contractibleKan [A.Quasicategory] [F.Quasicategory]
    {r : A ⟶ (fullSubcategory F Q : SSet.{u})} (hr : categoricalEquivalences r) {φ : A ⟶ F}
    (hφ : r ≫ (fullSubcategory F Q).ι = φ) {g : F _⦋0⦌} (hg : Q (HomotopyCategory.mk g)) :
    (coherentFiber φ g).KanComplex ∧
      (monomorphisms SSet.{u}).rlp (terminal.from (coherentFiber φ g)) := by
  let B := fullSubcategory F Q
  let : (B : SSet.{u}).Quasicategory := fullSubcategory_quasicategory Q
  let gB : (B : SSet.{u}) _⦋0⦌ := ⟨g, (mem_fullSubcategory_obj_zero Q g).2 hg⟩
  have hgB : (SSet.const gB : coherentFiber φ g ⟶ B) ≫ B.ι = SSet.const g := SSet.const_comp _ _
  have hs (t : (coherentFiber φ g) _⦋0⦌) : Q (HomotopyCategory.mk
      ((coherentFiber.family φ g ≫ coherentIsoEvaluation F coherentIso.x₀).app (op ⦋0⦌) t)) := by
    have e : coherentFiber.object φ g ≫ φ = (coherentFiber.object φ g ≫ r) ≫ B.ι := by
      rw [Category.assoc, hφ]
    rw [coherentFiber.family_source, e]
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((coherentFiber.object φ g ≫ r).app (op ⦋0⦌) t).property
  obtain ⟨h, hh⟩ := family_lift (coherentFiber.family φ g) hg hs (coherentFiber.family_target φ g)
  have h₀ : h ≫ coherentIsoEvaluation (B : SSet.{u}) coherentIso.x₀ =
      coherentFiber.object φ g ≫ r := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, ← evaluation_naturality, ← Category.assoc, hh,
      coherentFiber.family_source, Category.assoc, hφ]
  have h₁ : h ≫ coherentIsoEvaluation (B : SSet.{u}) coherentIso.x₁ = SSet.const gB := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, ← evaluation_naturality, ← Category.assoc, hh,
      coherentFiber.family_target, hgB]
  let n : coherentFiber φ g ⟶ coherentFiber r gB :=
    coherentFiber.mk (coherentFiber.object φ g) h h₀ h₁
  let m : coherentFiber r gB ⟶ coherentFiber φ g :=
    coherentFiber.mk (coherentFiber.object r gB)
      (coherentFiber.family r gB ≫ (ihom coherentIso.{u}).map B.ι)
      (by rw [Category.assoc, evaluation_naturality, ← Category.assoc,
        coherentFiber.family_source, Category.assoc, hφ])
      (by rw [Category.assoc, evaluation_naturality, ← Category.assoc,
        coherentFiber.family_target, SSet.const_comp]; rfl)
  have hnm : n ≫ m = 𝟙 _ := by
    apply coherentFiber.hom_ext
    · rw [Category.assoc, coherentFiber.mk_object, coherentFiber.mk_object, Category.id_comp]
    · rw [Category.assoc, coherentFiber.mk_family, ← Category.assoc, coherentFiber.mk_family, hh,
        Category.id_comp]
  have hrlp : (monomorphisms SSet.{u}).rlp (terminal.from (coherentFiber φ g)) := by
    intro K L i hi
    constructor
    intro a b sq
    obtain ⟨l⟩ := ((rlp_coherentFiber r hr gB i hi).sq_hasLift
      (CommSq.mk (show (a ≫ n) ≫ terminal.from _ = i ≫ terminal.from _ from
        terminal.hom_ext _ _))).exists_lift
    refine CommSq.HasLift.mk' ⟨l.l ≫ m, ?_, terminal.hom_ext _ _⟩
    rw [← Category.assoc, l.fac_left, Category.assoc, hnm, Category.comp_id]
  exact ⟨(SSet.modelCategoryQuillen.fibration_iff _).2 fun _ _ j hj ↦
    hrlp j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj), hrlp⟩

end FullSubcategory

section Vertices

variable {A F : SSet.{u}} {φ : A ⟶ F} {g : F _⦋0⦌}

/-- A contractible fiber contains an object whose image is isomorphic to `g`. -/
theorem coherentFiber.exists_iso
    (h : (monomorphisms SSet.{u}).rlp (terminal.from (coherentFiber φ g))) :
    ∃ a : A _⦋0⦌, Nonempty (HomotopyCategory.mk (φ.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk g) := by
  obtain ⟨z⟩ := ((h (initial.to (Δ[0] : SSet.{u})) (inferInstanceAs (Mono _))).sq_hasLift
    (CommSq.mk (show initial.to _ ≫ terminal.from (coherentFiber φ g) = initial.to _ ≫
      terminal.from _ from terminal.hom_ext _ _))).exists_lift
  let x := SSet.yonedaEquiv z.l
  refine ⟨(coherentFiber.object φ g).app _ x, ?_⟩
  obtain ⟨e⟩ := nonempty_iso_of_coherentIso (slice (coherentFiber.family φ g) x)
  rw [slice_evaluation, slice_evaluation, coherentFiber.family_source,
    coherentFiber.family_target, const_vertex] at e
  exact ⟨e⟩

/-- Objects whose images are isomorphic to `g` are isomorphic if the fiber is contractible. -/
theorem coherentFiber.nonempty_iso [F.Quasicategory]
    (h : (monomorphisms SSet.{u}).rlp (terminal.from (coherentFiber φ g))) {a a' : A _⦋0⦌}
    (e : HomotopyCategory.mk (φ.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk g)
    (e' : HomotopyCategory.mk (φ.app (op ⦋0⦌) a') ≅ HomotopyCategory.mk g) :
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk a') := by
  have point (b : A _⦋0⦌) (d : HomotopyCategory.mk (φ.app (op ⦋0⦌) b) ≅ HomotopyCategory.mk g) :
      ∃ z : (Δ[0] : SSet.{u}) ⟶ coherentFiber φ g, z ≫ coherentFiber.object φ g = SSet.const b := by
    obtain ⟨w, h₀, h₁⟩ := exists_coherentIso_of_isomorphic_vertices d
    refine ⟨coherentFiber.mk (SSet.const b) (curry (fst coherentIso.{u} Δ[0] ≫ w)) ?_ ?_,
      coherentFiber.mk_object _ _ _ _⟩
    · rw [pointFamily_evaluation, h₀, SSet.const_comp]
    · rw [pointFamily_evaluation, h₁]
  obtain ⟨z, hz⟩ := point a e
  obtain ⟨z', hz'⟩ := point a' e'
  have hm : Mono (endpoints.{u} ▷ (Δ[0] : SSet.{u})) := ⟨fun f f' hf ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono endpoints.{u}).1
      simpa using congrArg (· ≫ fst _ _) hf
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨l⟩ := ((h (endpoints.{u} ▷ (Δ[0] : SSet.{u})) hm).sq_hasLift
    (CommSq.mk (show assembleDiscreteEndpoints z z' ≫ terminal.from (coherentFiber φ g) =
      endpoints ▷ _ ≫ terminal.from _ from terminal.hom_ext _ _))).exists_lift
  let i : coherentIso.{u} ⟶ coherentIso ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  let w : coherentIso.{u} ⟶ A := i ≫ l.l ≫ coherentFiber.object φ g
  have hw (v : coherentIso.{u} _⦋0⦌) (b : A _⦋0⦌) (y : (Δ[0] : SSet.{u}) ⟶ coherentFiber φ g)
      (hy : lift (SSet.const v) (𝟙 _) ≫ l.l = y)
      (hb : y ≫ coherentFiber.object φ g = SSet.const b) : w.app (op ⦋0⦌) v = b := by
    have hc : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ i = lift (SSet.const v) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [i]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, ← hb, ← hy]
    change _ ≫ i ≫ _ ≫ _ = _
    rw [← Category.assoc, hc, Category.assoc]
  obtain ⟨d⟩ := nonempty_iso_of_coherentIso w
  rw [hw coherentIso.x₀ a z (congrArg (discreteEndpoint false _ ≫ ·) l.fac_left) hz,
    hw coherentIso.x₁ a' z' (congrArg (discreteEndpoint true _ ≫ ·) l.fac_left) hz'] at d
  exact ⟨d⟩

end Vertices

end

end HigherToposTheory
