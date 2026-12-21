module

public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCriterion
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Smallness of idempotent completions

[HTT Remark 5.1.4.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=342)
(April 2017, printed p. 324).
The comparison uses the full subcategory of the literal presheaf category
from Proposition 5.1.4.2. The equivalence classes are bounded by split
idempotents on the image of the original homotopy category.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev Lift (C : SSet.{u}) := (SSet.uliftFunctor.{u+1,u}).obj C

/-- Two exhibited idempotent completions are equivalent by a comparison
whose restriction agrees with the given map up to equivalence of functors. -/
theorem IsIdempotentCompletion.exists_comparison {C D E : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {f : C ⟶ D} {j : C ⟶ E} (hf : IsIdempotentCompletion f)
    (hj : IsIdempotentCompletion j) :
    ∃ g : D ⟶ E, categoricalEquivalences g ∧
      functionSpaceIsoClass (f ≫ g) = functionSpaceIsoClass j := by
  have restr {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory] {k : C ⟶ A}
      (hk : IsIdempotentCompletion k) (hB : IsIdempotentComplete B) :
      Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((pre k).app B)) := by
    let : (hoFunctor.map ((pre k).app B)).toFunctor.IsEquivalence :=
      isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (isCategoricalEquivalence_pre_idempotentCompletion k hk.isFullyFaithful
        hk.isIdempotentComplete hB hk.retractDense).categoricalEquivalences
    exact isomorphismClasses.bijective_map_of_isEquivalence _
  have extend {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory] {k : C ⟶ A}
      (hk : IsIdempotentCompletion k) (hB : IsIdempotentComplete B) (l : C ⟶ B) :
      ∃ g : A ⟶ B, functionSpaceIsoClass (k ≫ g) = functionSpaceIsoClass l := by
    obtain ⟨z, hz⟩ := (restr hk hB).surjective (functionSpaceIsoClass l)
    obtain ⟨g, rfl⟩ := functionSpaceIsoClass_surjective A B z
    exact ⟨g, (pre_functionSpaceIsoClass k g).symm.trans hz⟩
  obtain ⟨g, hg⟩ := extend hf hj.isIdempotentComplete j
  obtain ⟨k, hk⟩ := extend hj hf.isIdempotentComplete f
  refine ⟨g, (categoricalEquivalences_iff_exists_inverse g).2 ⟨k, ?_, ?_⟩, hg⟩
  · apply (restr hf hf.isIdempotentComplete).injective
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, Category.comp_id, ← Category.assoc,
      ← post_functionSpaceIsoClass, hg, post_functionSpaceIsoClass, hk]
  · apply (restr hj hj.isIdempotentComplete).injective
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, Category.comp_id, ← Category.assoc,
      ← post_functionSpaceIsoClass, hk, post_functionSpaceIsoClass, hg]

private theorem small_completionMappingSpace (C : SSet.{u})
    (x y : (idempotentCompletion C : SSet.{u+1}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  let i := (idempotentCompletion C).ι
  let x' := i.app (op ⦋0⦌) x
  let y' := i.app (op ⦋0⦌) y
  let f := LeanFormalizations.Quasicategories.rightMappingSpaceMap i x y
  let : IsIso f := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  let e := rightMappingSpaceIso x y ≪≫ asIso f
  refine ⟨_, ?_, rightMappingSpace_kanComplex _ _, 𝟙 _,
    simplicialGeometricWeakEquivalences.id_mem _⟩
  rintro ⟨⟨n⟩⟩
  let T := (Δ[n] : SSet.{u+1})
  let e' := ((e.app (op ⦋n⦌)).toEquiv.trans SSet.yonedaEquiv.symm).trans
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x' y')
  exact @small_of_injective _ _ (small_fixed_presheaf_cones C y' n (SSet.const x'))
    e' e'.injective

private theorem small_hom_of_degreewiseSmall {C : SSet.{v}} [C.Quasicategory]
    (h : FunctorToTypes.Small.{u} C) (x y : C.HomotopyCategory) : Small.{u} (x ⟶ y) := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  let := h (op ⦋1⦌)
  let : Small.{u} (SSet.Edge x y) := small_of_injective (f := fun e => e.edge) (fun _ _ hEq => SSet.Edge.ext hEq)
  exact small_of_surjective (f := HomotopyCategory.homMk)
    fun a => LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom a

private def sameIdempotentIso {A : Type*} [Category A] {x y z : A}
    (r : Retract x z) (s : Retract y z) (h : r.r ≫ r.i = s.r ≫ s.i) : x ≅ y where
  hom := r.i ≫ s.r
  inv := s.i ≫ r.r
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc s.r, ← h]
    simp only [Category.assoc, r.retract_assoc, r.retract]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc r.r, h]
    simp only [Category.assoc, s.retract_assoc, s.retract]

/-- The original homotopy category of the source bounds the equivalence
classes of any exhibited completion. Each class is the image of a split
idempotent pulled back along the fully faithful homotopy functor. -/
theorem IsIdempotentCompletion.small_isomorphismClasses {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} (hf : IsIdempotentCompletion f)
    (hC : FunctorToTypes.Small.{u} C) :
    Small.{u} ((hoFunctor ⋙ isomorphismClasses).obj D) := by
  let F := mapHomotopyCategory f
  let := hC (op ⦋0⦌)
  obtain ⟨hF⟩ := hf.isFullyFaithful.ordinary
  let : Small.{u} (C.HomotopyCategory) :=
    small_of_injective (f := HomotopyCategory.objEquiv) HomotopyCategory.objEquiv.injective
  let I := Σ x : C.HomotopyCategory, {e : x ⟶ x // e ≫ e = e}
  let (x : C.HomotopyCategory) : Small.{u} (x ⟶ x) := small_hom_of_degreewiseSmall hC x x
  let : Small.{u} I := inferInstanceAs (Small.{u} (Σ x : C.HomotopyCategory, {e : x ⟶ x // e ≫ e = e}))
  let J := {p : I // ∃ y : D.HomotopyCategory, ∃ r : Retract y (F.obj p.1), r.r ≫ r.i = F.map p.2.val}
  let rep (p : J) := p.property.choose
  apply small_of_surjective (f := fun p : J => Quotient.mk (isIsomorphicSetoid _) (rep p))
  apply Quotient.ind
  intro y
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨x, ⟨r⟩⟩ := hf.retractDense y
  change Retract (HomotopyCategory.mk y) (F.obj (HomotopyCategory.mk x)) at r
  let e : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x := hF.preimage (r.r ≫ r.i)
  have he : F.map e = r.r ≫ r.i := hF.map_preimage _
  have hIdem : e ≫ e = e := by
    apply hF.map_injective
    change F.map (e ≫ e) = F.map e
    simp only [F.map_comp, he, Category.assoc, r.retract_assoc]
  let j : J := ⟨⟨HomotopyCategory.mk x, e, hIdem⟩, _, r, he.symm⟩
  obtain ⟨s, hs⟩ := j.property.choose_spec
  exact ⟨j, Quotient.sound ⟨sameIdempotentIso s r (hs.trans he)⟩⟩

private theorem essentiallySmall_of_smallClasses {D : SSet.{v}} [D.Quasicategory]
    (hD : Small.{u} ((hoFunctor ⋙ isomorphismClasses).obj D))
    (hmap : ∀ x y : D _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    IsEssentiallySmallQuasicategory.{u} D := by
  let q : D _⦋0⦌ → (hoFunctor ⋙ isomorphismClasses).obj D :=
    fun x => Quotient.mk _ (HomotopyCategory.mk x)
  have hq : Function.Surjective q := by
    apply Quotient.ind
    intro y
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact ⟨y, rfl⟩
  let rep := Function.surjInv hq
  let V := Set.range rep
  let P : ObjectProperty D.HomotopyCategory := fun x => HomotopyCategory.objEquiv x ∈ V
  let B := fullSubcategory D P
  have hB : IsEssentiallySmallQuasicategory.{u} B :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall D).1 hmap V (small_range rep)
  have hEss : (mapHomotopyCategory B.ι).EssSurj := ⟨by
    intro z
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    let b : B.toSSet _⦋0⦌ := ⟨rep (q y),
      (mem_fullSubcategory_obj_zero P _).2 ⟨q y, rfl⟩⟩
    exact ⟨HomotopyCategory.mk b, Quotient.exact (Function.rightInverse_surjInv hq (q y))⟩⟩
  have hι : SimplicialMap.IsCategoricalEquivalence B.ι :=
    (SimplicialMap.isGeometricEquivalence_iff B.ι).2
      ⟨isFullyFaithful_fullSubcategory_ι P, hEss⟩
  obtain ⟨K, hs, hk, f, hf⟩ := hB
  exact ⟨K, hs, hk, f ≫ B.ι, categoricalEquivalences.comp_mem _ _ hf hι.categoricalEquivalences⟩

/-- **HTT Remark 5.1.4.10.** The given idempotent completion of a small
quasicategory is locally and essentially small in the source universe. -/
theorem IsIdempotentCompletion.locallySmall_and_essentiallySmall
    (C : SSet.{u}) [C.Quasicategory] {D : SSet.{u+1}} [D.Quasicategory]
    {f : (SSet.uliftFunctor.{u+1,u}).obj C ⟶ D} (hf : IsIdempotentCompletion f) :
    (∀ x y : D _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) ∧
      IsEssentiallySmallQuasicategory.{u} D := by
  let : (Lift C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  have hj := printedYonedaToIdempotentCompletion_isIdempotentCompletion C
  have hs : FunctorToTypes.Small.{u} (Lift C) := fun d =>
    small_of_injective (f := ULift.down) ULift.down_injective
  have hB := essentiallySmall_of_smallClasses (hj.small_isomorphismClasses hs)
    (small_completionMappingSpace C)
  obtain ⟨g, hg, _⟩ := hf.exists_comparison hj
  obtain ⟨k, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse g).1 hg
  have hk := (categoricalEquivalences_iff_exists_inverse k).2 ⟨g, h₂, h₁⟩
  obtain ⟨K, hsK, hq, l, hl⟩ := hB
  have hD : IsEssentiallySmallQuasicategory.{u} D :=
    ⟨K, hsK, hq, l ≫ k, categoricalEquivalences.comp_mem _ _ hl hk⟩
  exact ⟨essentiallySmall_rightMappingSpace hD, hD⟩

end

end HigherToposTheory
