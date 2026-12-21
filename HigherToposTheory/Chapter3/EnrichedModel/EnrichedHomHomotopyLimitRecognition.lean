module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomHomotopyLimits

/-!
# Recognition of an original enriched homotopy limit

[HTT Corollary A.3.2.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=887),
April 2017, printed p. 869. The original comparison on each enriched Hom
detects a homotopy limit when a supplied composite cone already presents it.
The source uses this criterion in Proposition 2.2.3.11 and Theorem 3.2.0.1.
-/

public section

open CategoryTheory Category Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

private theorem enrichedWeakEquivalences_of_comp_of_hom
    [ModelCategory V] [(weakEquivalences V).IsMonoidal]
    {B C E : Enr (V := V)} (β : B ⟶ C) (α : C ⟶ E)
    (hβα : enrichedWeakEquivalences V (β ≫ α))
    (hα : ∀ x y, WeakEquivalence (α.map x y)) :
    enrichedWeakEquivalences V α := by
  refine ⟨hα, ⟨fun z ↦ ?_⟩⟩
  obtain ⟨b, ⟨e⟩⟩ := hβα.2.mem_essImage z
  exact ⟨ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) C)
    (β.obj (show (B : Type w) from b)), ⟨e⟩⟩

section Comparison

variable [HasInitial V] [IsLocallyPresentable.{w} V]
  [∀ K : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft K)]
  [∀ K : V, PreservesColimit (Functor.empty.{0} V) (tensorRight K)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal] [ModelCategory (Enr (V := V))]

/-- HTT Corollary A.3.2.28 in the model of A.3.2.4. The original cone
extended by `β` exhibits a homotopy limit. Then the original cone exhibits
a homotopy limit if and only if its actual Hom cones do. -/
theorem isHomotopyLimit_iff_originalHomCones
    {I : Type w} {S T : I → V} {g : ∀ k, S k ⟶ T k}
    (F : MorphismProperty V) [IsSmall.{w} F]
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hF : F.rlp = fibrations V)
    (hcof : weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T g)) =
      cofibrations (Enr (V := V)))
    (hweak : weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V)
    {J : Type w} [SmallCategory J] [HasLimitsOfShape J V]
    {D : J ⥤ Enr (V := V)} (c : Cone D) {B : Enr (V := V)} (β : B ⟶ c.pt) :
    letI := hasLimitsOfShape_enrichedCat (J := J) (V := V)
    IsHomotopyLimit (c.extend β) →
      (IsHomotopyLimit c ↔ ∀ x y : c.pt, IsHomotopyLimit (originalHomCone c x y)) := by
  let := hasLimitsOfShape_enrichedCat (J := J) (V := V)
  intro hβα
  refine ⟨fun hc x y ↦ originalHomCone_isHomotopyLimit hV hcof hweak c x y hc, ?_⟩
  intro hHom
  obtain ⟨R, hR⟩ := hβα
  let c' := (Cone.postcompose R.hom).obj c
  let α := R.comparison c
  have hcomp : R.comparison (c.extend β) = β ≫ α := by
    apply limit.hom_ext
    intro j
    simp only [α, InjectiveFibrantReplacement.comparison, assoc, limit.lift_π]
    change (β ≫ c.π.app j) ≫ R.hom.app j = β ≫ c.π.app j ≫ R.hom.app j
    exact assoc _ _ _
  have hI : (ofHoms g).rlp = trivialFibrations V := by
    rw [← rlp_weakSaturation.{w}, hV, cofibrations_rlp]
  let i := (limit.isLimit R.diagram).conePointUniqueUpToIso (limitEnrichedIsLimit R.diagram)
  let a := limitEnrichedLift R.diagram c'
  have ha : α ≫ i.hom = a := by
    apply (limitEnrichedIsLimit R.diagram).hom_ext
    intro j
    rw [assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
    exact (limit.lift_π c' j).trans ((limitEnrichedIsLimit R.diagram).fac c' j).symm
  have hcomp' : enrichedWeakEquivalences V (β ≫ a) := by
    rw [← hweak, ← ha, ← assoc, ← hcomp]
    let : WeakEquivalence (R.comparison (c.extend β)) := hR
    exact mem_weakEquivalences _
  have hmap (x y : c.pt) : WeakEquivalence (a.map x y) := by
    let RH : InjectiveFibrantReplacement (limitHomDiagram D (coneObject c x) (coneObject c y)) :=
      { diagram := limitHomDiagram R.diagram (coneObject c' x) (coneObject c' y)
        hom := imageLimitHom D R.hom (coneObject c x) (coneObject c y)
        weakEquivalence := fun j ↦ by
          have h := R.weakEquivalence j
          rw [hweak] at h
          exact (weakEquivalence_iff _).1 (h.1 (coneObject c x |>.val j) (coneObject c y |>.val j))
        fibrant := limitHomDiagram_injectivelyFibrant hV hcof hweak R.fibrant
          (coneObject c' x) (coneObject c' y) }
    have h := (isHomotopyLimit_iff_of_injectiveReplacement hI hF (originalHomCone c x y) RH).1
      (hHom x y)
    exact h
  have hα := enrichedWeakEquivalences_of_comp_of_hom β a hcomp' hmap
  rw [← hweak, ← ha] at hα
  exact ⟨R, (weakEquivalence_iff _).2
    ((weakEquivalences (Enr (V := V))).cancel_right_of_respectsIso α i.hom |>.1 hα)⟩

end Comparison

section OriginalModel

variable [ModelCategory V] [HasLimitsOfSize.{w, w} V] [IsLocallyPresentable.{w} V]
  [∀ K : V, PreservesColimitsOfSize.{w, w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w, w} (tensorRight K)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w, w}]

/-- The original model of A.3.2.4 on small enriched categories satisfies
the Hom-cone recognition criterion of HTT Corollary A.3.2.28. -/
theorem exists_enrichedModelCategory_with_homotopyLimitRecognition
    {I : Type w} {S T : I → V} (g : ∀ k, S k ⟶ T k)
    (F : MorphismProperty V) [IsSmall.{w} F]
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hF : F.rlp = fibrations V)
    (hcofibrant : ∀ K : V, IsCofibrant K)
    (hpush : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom → Cofibration (P □ Q).hom)
    (hleft : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence P.hom → WeakEquivalence (P □ Q).hom)
    (hright : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence Q.hom → WeakEquivalence (P □ Q).hom) :
    letI := weakEquivalences_isMonoidal_of_pushoutProduct hcofibrant hleft hright
    ∃ M : ModelCategory (Enr (V := V)), letI := M
      cofibrations (Enr (V := V)) = weakSaturation.{w} (sourceCofibrationGenerators g) ∧
      weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V ∧
      ∀ {J : Type w} [SmallCategory J] {D : J ⥤ Enr (V := V)}
          (c : Cone D) {B : Enr (V := V)} (β : B ⟶ c.pt),
        letI := hasLimitsOfShape_enrichedCat (J := J) (V := V)
        IsHomotopyLimit (c.extend β) →
          (IsHomotopyLimit c ↔ ∀ x y : c.pt, IsHomotopyLimit (originalHomCone c x y)) := by
  let := weakEquivalences_isMonoidal_of_pushoutProduct hcofibrant hleft hright
  obtain ⟨_, _, M, _, hcof, hweak, _⟩ := exists_enrichedModelCategory g F hV hF
    hcofibrant hpush hleft hright
  let := M
  refine ⟨M, hcof, hweak, ?_⟩
  intro J _ D c B β
  exact isHomotopyLimit_iff_originalHomCones F hV hF hcof.symm hweak c β

end OriginalModel

end

end HigherToposTheory.EnrichedModel
