module

public import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness

/-!
# Freely adjoining colimits: the universal property

[HTT Notation 5.3.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=430)
and [Example 5.3.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=431),
April 2017, printed pp. 412 and 413.

A collection of shapes is a predicate on simplicial sets and a collection of diagrams is a
set of right cones, each with its own shape. `IsFreeCocompletion` records conditions (1) and
(2) of Proposition 5.3.6.2 for a given map `j : C ⟶ P`. No existence is asserted.

All simplicial sets in the property lie in one universe `v`, so its targets range over
the quasicategories in `SSet.{v}`. For presheaves on a simplicial set in universe `u` the
colimit shapes stay `u`-small, while `v` can be `max (u + 1) w` for every `w`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Functors compatible with a collection of diagrams or shapes -/

/-- A collection of diagrams in `C`, each defined on the right cone of its own shape. -/
abbrev DiagramCollection (C : SSet.{v}) :=
  Set (Σ K : SSet.{v}, simplicialRightCone K ⟶ C)

/-- A functor carries each diagram of the collection to a colimit diagram. -/
def CarriesToColimits {C D : SSet.{v}} (R : DiagramCollection C) (f : C ⟶ D) : Prop :=
  ∀ ⦃K : SSet.{v}⦄ (p : simplicialRightCone K ⟶ C), ⟨K, p⟩ ∈ R → IsColimitDiagram (p ≫ f)

/-- Every diagram indexed by a shape in the collection extends to a colimit diagram. -/
def AdmitsColimitsIndexedBy (𝒦 : ObjectProperty SSet.{v}) (C : SSet.{v}) : Prop :=
  ∀ ⦃K : SSet.{v}⦄, 𝒦 K → ∀ d : K ⟶ C, ∃ q : simplicialRightCone K ⟶ C,
    simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q

/-- The functor preserves the colimit diagrams indexed by shapes in the collection. -/
def PreservesColimitsIndexedBy (𝒦 : ObjectProperty SSet.{v}) {C D : SSet.{v}} (f : C ⟶ D) : Prop :=
  ∀ ⦃K : SSet.{v}⦄, 𝒦 K → ∀ q : simplicialRightCone K ⟶ C,
    IsColimitDiagram q → IsColimitDiagram (q ≫ f)

/-- The full subcategory of `Fun(C, D)` on the functors carrying every diagram of `R` to a
colimit diagram. -/
def functorsCarryingToColimits {C : SSet.{v}} (R : DiagramCollection C) (D : SSet.{v}) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ fun x ↦ CarriesToColimits R
    ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x))

/-- The full subcategory of `Fun(C, D)` on the functors preserving the colimits indexed by
shapes in `𝒦`. -/
def functorsPreservingColimits (𝒦 : ObjectProperty SSet.{v}) (C D : SSet.{v}) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ fun x ↦ PreservesColimitsIndexedBy 𝒦
    ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x))

@[simp]
theorem functionSpaceVertexEquiv_mem_functorsCarryingToColimits {C D : SSet.{v}}
    {R : DiagramCollection C} (f : C ⟶ D) :
    functionSpaceVertexEquiv C D f ∈ (functorsCarryingToColimits R D).obj (op ⦋0⦌) ↔
      CarriesToColimits R f := by
  rw [functorsCarryingToColimits, mem_fullSubcategory_obj_zero]
  exact iff_of_eq (congrArg (CarriesToColimits R) (Equiv.symm_apply_apply _ f))

@[simp]
theorem functionSpaceVertexEquiv_mem_functorsPreservingColimits {C D : SSet.{v}}
    {𝒦 : ObjectProperty SSet.{v}} (f : C ⟶ D) :
    functionSpaceVertexEquiv C D f ∈ (functorsPreservingColimits 𝒦 C D).obj (op ⦋0⦌) ↔
      PreservesColimitsIndexedBy 𝒦 f := by
  rw [functorsPreservingColimits, mem_fullSubcategory_obj_zero]
  exact iff_of_eq (congrArg (PreservesColimitsIndexedBy 𝒦) (Equiv.symm_apply_apply _ f))

theorem PreservesColimitsIndexedBy.id (𝒦 : ObjectProperty SSet.{v}) (C : SSet.{v}) :
    PreservesColimitsIndexedBy 𝒦 (𝟙 C) := fun K _ q hq ↦
  (congrArg (IsColimitDiagram (K := K)) (Category.comp_id q)).mpr hq

/-- Every functor carries the empty collection to colimit diagrams. -/
theorem functorsCarryingToColimits_empty (C D : SSet.{v}) :
    functorsCarryingToColimits (∅ : DiagramCollection C) D = ⊤ := by
  apply le_antisymm le_top
  intro d x _
  exact fun _ _ _ h ↦ h.elim

/-- A functor that carries `R` to colimit diagrams indexed by shapes in `𝒦` can be followed
by any functor preserving these colimits. -/
theorem CarriesToColimits.comp {𝒦 : ObjectProperty SSet.{v}} {C P D : SSet.{v}}
    {R : DiagramCollection C} (hR : ∀ x ∈ R, 𝒦 x.1) {j : C ⟶ P} (hj : CarriesToColimits R j)
    {f : P ⟶ D} (hf : PreservesColimitsIndexedBy 𝒦 f) : CarriesToColimits R (j ≫ f) :=
  fun K p hp ↦ (congrArg (IsColimitDiagram (K := K)) (Category.assoc p j f)).mp
    (hf (hR _ hp) _ (hj p hp))

/-! ### The universal property -/

private theorem mem_of_factorization {X Y : SSet.{v}} {A : X.Subcomplex} {B : Y.Subcomplex}
    {g : X ⟶ Y} (r : (A : SSet.{v}) ⟶ B) (h : r ≫ B.ι = A.ι ≫ g) {x : X _⦋0⦌}
    (hx : x ∈ A.obj (op ⦋0⦌)) : g.app (op ⦋0⦌) x ∈ B.obj (op ⦋0⦌) := by
  have he : (r.app (op ⦋0⦌) ⟨x, hx⟩).val = g.app (op ⦋0⦌) x :=
    congrArg (fun k : (A : SSet.{v}) ⟶ Y ↦ k.app (op ⦋0⦌) ⟨x, hx⟩) h
  exact he ▸ (r.app (op ⦋0⦌) ⟨x, hx⟩).property

/-- The map `j : C ⟶ P` freely adjoins to `C` the colimits indexed by `𝒦`, subject to the
relation that the diagrams in `R` become colimit diagrams. Composition with `j` must take each
`𝒦`-colimit-preserving functor to one carrying `R` to colimit diagrams, and must be an
equivalence between these full subcategories. These are conditions (1) and (2) of HTT
Proposition 5.3.6.2, for the targets `D` in the universe of `C`.

The shapes in `𝒦` should be small relative to the universe `v`. If `𝒦` contains every simplicial
set in `SSet.{v}`, few quasicategories in `SSet.{v}` admit the colimits, and the property is weaker
than the printed one. In that case lift `C`, `R` and `𝒦` to a larger universe first. -/
structure IsFreeCocompletion (𝒦 : ObjectProperty SSet.{v}) {C P : SSet.{v}}
    (R : DiagramCollection C) (j : C ⟶ P) : Prop where
  /-- The target is a quasicategory. -/
  quasicategory : P.Quasicategory
  /-- The target admits the adjoined colimits. -/
  admits : AdmitsColimitsIndexedBy 𝒦 P
  /-- Composition with `j` restricts to an equivalence of functor categories. -/
  equivalence (D : SSet.{v}) [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    ∃ r : (functorsPreservingColimits 𝒦 P D : SSet.{v}) ⟶ functorsCarryingToColimits R D,
      r ≫ (functorsCarryingToColimits R D).ι =
        (functorsPreservingColimits 𝒦 P D).ι ≫ (pre j).app D ∧
      categoricalEquivalences r

/-- Composition with a map carrying `R` to colimit diagrams, between the full subcategories in
the universal property. -/
def freeCocompletionRestriction {𝒦 : ObjectProperty SSet.{v}} {C P : SSet.{v}}
    {R : DiagramCollection C} (hR : ∀ x ∈ R, 𝒦 x.1) {j : C ⟶ P} (hj : CarriesToColimits R j)
    (D : SSet.{v}) :
    (functorsPreservingColimits 𝒦 P D : SSet.{v}) ⟶ functorsCarryingToColimits R D :=
  Subcomplex.lift ((functorsPreservingColimits 𝒦 P D).ι ≫ (pre j).app D)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv P D).surjective x.val
      have hx := x.property
      rw [← hf, functionSpaceVertexEquiv_mem_functorsPreservingColimits] at hx
      change CarriesToColimits R
        ((functionSpaceVertexEquiv C D).symm (((pre j).app D).app _ x.val))
      rw [← hf, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact hj.comp hR hx)

@[reassoc (attr := simp)]
theorem freeCocompletionRestriction_ι {𝒦 : ObjectProperty SSet.{v}} {C P : SSet.{v}}
    {R : DiagramCollection C} (hR : ∀ x ∈ R, 𝒦 x.1) {j : C ⟶ P} (hj : CarriesToColimits R j)
    (D : SSet.{v}) :
    freeCocompletionRestriction hR hj D ≫ (functorsCarryingToColimits R D).ι =
      (functorsPreservingColimits 𝒦 P D).ι ≫ (pre j).app D :=
  Subcomplex.lift_ι _ _

namespace IsFreeCocompletion

variable {𝒦 : ObjectProperty SSet.{v}} {C P : SSet.{v}} {R : DiagramCollection C} {j : C ⟶ P}

/-- The universal map itself carries `R` to colimit diagrams, by the property for the target
`P` and its identity functor. -/
theorem carriesToColimits (h : IsFreeCocompletion 𝒦 R j) : CarriesToColimits R j := by
  let : P.Quasicategory := h.quasicategory
  obtain ⟨r, hr, _⟩ := h.equivalence P h.admits
  have h' := mem_of_factorization r hr
    ((functionSpaceVertexEquiv_mem_functorsPreservingColimits (𝟙 P)).2 (.id 𝒦 P))
  rw [functionSpaceVertexEquiv_pre, Category.comp_id,
    functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at h'
  exact h'

/-- When the shapes of `R` belong to `𝒦`, the property says that `j` carries `R` to colimit
diagrams and that the actual restriction maps are equivalences. -/
theorem iff_restriction (hR : ∀ x ∈ R, 𝒦 x.1) :
    IsFreeCocompletion 𝒦 R j ↔ P.Quasicategory ∧ AdmitsColimitsIndexedBy 𝒦 P ∧
      ∃ hj : CarriesToColimits R j, ∀ (D : SSet.{v}) [D.Quasicategory],
        AdmitsColimitsIndexedBy 𝒦 D →
          categoricalEquivalences (freeCocompletionRestriction hR hj D) := by
  constructor
  · intro h
    refine ⟨h.quasicategory, h.admits, h.carriesToColimits, fun D _ hD ↦ ?_⟩
    obtain ⟨r, hr, hw⟩ := h.equivalence D hD
    have he : freeCocompletionRestriction hR h.carriesToColimits D = r := by
      apply (cancel_mono (functorsCarryingToColimits R D).ι).1
      rw [freeCocompletionRestriction_ι, hr]
    exact he ▸ hw
  · rintro ⟨hP, hA, hj, h⟩
    exact ⟨hP, hA, fun D _ hD ↦ ⟨_, freeCocompletionRestriction_ι hR hj D, h D hD⟩⟩

/-- With no relations, the property says that composition with `j` is an equivalence onto the
whole functor category. -/
theorem empty_iff : IsFreeCocompletion 𝒦 (∅ : DiagramCollection C) j ↔
    P.Quasicategory ∧ AdmitsColimitsIndexedBy 𝒦 P ∧ ∀ (D : SSet.{v}) [D.Quasicategory],
      AdmitsColimitsIndexedBy 𝒦 D →
        categoricalEquivalences ((functorsPreservingColimits 𝒦 P D).ι ≫ (pre j).app D) := by
  have hι (D : SSet.{v}) : IsIso (functorsCarryingToColimits (∅ : DiagramCollection C) D).ι := by
    rw [functorsCarryingToColimits_empty]
    exact (Subcomplex.topIso _).isIso_hom
  rw [iff_restriction (R := (∅ : DiagramCollection C)) (fun _ h ↦ (Set.notMem_empty _ h).elim)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨?_, fun h ↦ ⟨fun _ _ h ↦ (Set.notMem_empty _ h).elim, ?_⟩⟩
  · rintro ⟨hj, h⟩ D _ hD
    have := hι D
    rw [← freeCocompletionRestriction_ι (fun _ h ↦ (Set.notMem_empty _ h).elim) hj D]
    exact categoricalEquivalences.comp_mem _ _ (h D hD) (categoricalEquivalences.of_isIso _)
  · intro D _ hD
    have := hι D
    have h' := h D hD
    rw [← freeCocompletionRestriction_ι (R := (∅ : DiagramCollection C))
      (fun _ h ↦ (Set.notMem_empty _ h).elim) (fun _ _ h ↦ (Set.notMem_empty _ h).elim) D] at h'
    exact (categoricalEquivalences.cancel_right_of_respectsIso _ _).1 h'

end IsFreeCocompletion

/-! ### Presheaves -/

/-- The collection of `u`-small simplicial sets inside the ambient universe. -/
def smallShapes : ObjectProperty SSet.{v} := fun K ↦ FunctorToTypes.Small.{u} K

private theorem isFullyFaithful_comp {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf hg ⊢
  intro x y
  let a := f.app (op ⦋0⦌) x
  let b := f.app (op ⦋0⦌) y
  let : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := hf x y
  let : IsIso (homotopyHomMap g (x := a) (y := b) rfl rfl) := hg a b
  change IsIso (homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl)
  rw [← homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
  infer_instance

private theorem small_of_small {K : SSet.{max (u + 1) w}} (hK : smallShapes.{u, max (u + 1) w} K) :
    FunctorToTypes.Small.{u + 1} K := fun d ↦ by
  let : Small.{u} (K.obj d) := hK d
  exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)

/-- The lifted presheaves admit all colimits of small shape. A diagram there descends along the
degreewise shrink of its shape, and its colimit is computed pointwise in spaces. -/
theorem admitsColimitsIndexedBy_presheaves (A : SSet.{u}) :
    AdmitsColimitsIndexedBy smallShapes.{u, max (u + 1) w}
      (PresheafAmbient.presheaves.{u, w} A) := by
  intro K hK d
  let F := SSet.uliftFunctor.{w, u + 1}
  let : FunctorToTypes.Small.{u + 1} K := small_of_small.{u, w} hK
  let J := FunctorToTypes.shrink.{u + 1} K
  let e : F.obj J ≅ K := IndAmbient.shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun n ↦
    let : Small.{u} (K.obj n) := hK n
    small_of_injective ((e.app n).toEquiv.injective.comp ULift.up_injective)
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, w}
  obtain ⟨c, hc, hcol⟩ : ∃ c : simplicialRightCone J ⟶ printedPresheaves A,
      simplicialRightConeDiagram.app J ≫ c = ff.preimage (e.hom ≫ d) ∧ IsColimitDiagram c :=
    exists_colimitDiagram_functorSpaces _
  have hc' : simplicialRightConeDiagram.app (F.obj J) ≫ IndAmbient.liftCone.{u + 1, w} c =
      e.hom ≫ d :=
    (IndAmbient.liftCone_diagram.{u + 1, w} c).trans
      ((congrArg F.map hc).trans (ff.map_preimage _))
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u + 1, w} c, ?_,
    ((isCofinal_of_isIso e.inv).isColimitDiagram_reindex_iff _).2
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w} c).2 hcol)⟩
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc, hc', e.inv_hom_id_assoc]

/-- **HTT Example 5.3.6.4**, conditions (1) and (2). For a simplicial set `A` in universe `u`,
the Yoneda embedding freely adjoins all `u`-small colimits. The ambient universe
`max (u + 1) w` of the targets is arbitrarily large. -/
theorem isFreeCocompletion_yoneda (A : SSet.{u}) :
    IsFreeCocompletion smallShapes.{u, max (u + 1) w} ∅ (PresheafAmbient.yoneda.{u, w} A) := by
  refine IsFreeCocompletion.empty_iff.2 ⟨inferInstance, admitsColimitsIndexedBy_presheaves A,
    fun D _ hD ↦ ?_⟩
  exact PresheafAmbient.categoricalEquivalences_yonedaRestriction.{u, w} A
    (fun {_} hK d ↦ hD hK d)

/-- **HTT Example 5.3.6.4**, condition (3). The Yoneda embedding stays fully faithful in the
common ambient universe. -/
theorem isFullyFaithful_ambientYoneda (A : SSet.{u}) :
    SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, w} A) := by
  rw [← toFullVertexImage_ι (PresheafAmbient.yoneda.{u, w} A)]
  exact isFullyFaithful_comp
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (PresheafAmbient.categoricalEquivalences_yonedaCorestriction.{u, w} A))).1
    (isFullyFaithful_fullSubcategory_ι _)

/-- **HTT Example 5.3.6.4** for the unlifted presheaves, with targets in universe `u + 1`. -/
theorem isFreeCocompletion_printedYonedaEmbedding (A : SSet.{u}) :
    IsFreeCocompletion smallShapes.{u, u + 1} ∅ (printedYonedaEmbedding A) := by
  refine IsFreeCocompletion.empty_iff.2 ⟨inferInstance, fun K hK d ↦ ?_, fun D _ hD ↦ ?_⟩
  · let : FunctorToTypes.Small.{u} K := hK
    exact exists_colimitDiagram_functorSpaces d
  · exact PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction A
      (fun {_} hK d ↦ hD hK d)

end

end HigherToposTheory
