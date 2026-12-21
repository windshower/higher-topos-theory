module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.SpacesLimitExistence
public import HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
public import HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct

/-!
# Points of the limit of a constant diagram of spaces

Let `Y` be a space and let `K` be a small simplicial set. The limit `A` of the constant diagram
`K ⟶ spaces` with value `Y` is a model for the space of maps from `K` to `Y`. We describe the path
components of `A` for an arbitrary limit cone, without choosing a model of the limit.

## Main results

Let `q` be a cone in `spaces` with apex `a` over the constant diagram with value `y`.

- `conePointClass`: a path component of `a` determines a homotopy class of maps from `K` to `y`.
- `conePointClass_bijective`: this is a bijection if `q` is a limit cone.
- `mapπ₀_eval_conePointClass`: the value of the class at a vertex `s` of `K` is given by the leg of
  the cone at `s`.
- `conePointClass_naturality`: the class is natural for morphisms of cones over an edge `y ⟶ y'`.
- `conePointClass_evalAtVertex_naturality`: hence for a cone of diagrams `B ⟶ spaces` over a
  constant diagram, the classes given by its values are natural along the edges of `B`.
- `exists_simplex_extension_iff_simplicialMapClass_eq_const`: a map from `∂Δ[k]` to a Kan complex
  extends to `Δ[k]` if and only if it has the class of a constant map.

The diagram has a shape `S` in the universe of `spaces`, which is identified with the universe lift
of `K`. For `K = ∂Δ[k]` one can take `S = ∂Δ[k]` by `boundaryULiftIso`.

## The construction

Points of a space `X` are arrows from the one-point space to `X`, and these form the fibre over `X`
of a left fibration `P ⟶ spaces`. Consider the sections of `P` over the cone `q`. Such a section is
determined by its value at the cone point, up to homotopy, and this value can be any point of the
apex. Over the shape it is a map from `K` to `Y`. So we say that a point `p` of the apex corresponds
to a map `g : K ⟶ Y` if some section over `q` restricts to both, up to homotopy
(`Corresponds`). If `q` is a limit cone, then a section over the shape extends to `q`, uniquely up
to homotopy, so the correspondence is bijective. This is the criterion of
[HTT Corollary 3.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234).
Evaluation and naturality follow since transport of points along an edge of `spaces` is the map
underlying the edge (`homotopy_fixedSource_transport`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open MorphismProperty Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

section Sections

variable {E B X D : SSet.{u}}

/-- Homotopies between lifts of `b` along `p`, constant in the base. -/
private def SectionHomotopic (p : E ⟶ B) (b : X ⟶ B) (t t' : X ⟶ E) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ H = t ∧ SSet.ι₁ ≫ H = t' ∧ H ≫ p = fst X Δ[1] ≫ b

private theorem sectionHomotopic_iff (p : E ⟶ B) (b : X ⟶ B) {t t' : X ⟶ E} (ht : t ≫ p = b)
    (ht' : t' ≫ p = b) : SectionHomotopic p b t t' ↔
      Nonempty (SSet.Homotopy (sectionPoint p b t ht) (sectionPoint p b t' ht')) := by
  let k : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  constructor
  · rintro ⟨H, h₀, h₁, hp⟩
    let K : Δ[0] ⊗ Δ[1] ⟶ sectionSpace p b :=
      (sectionSpaceHomEquiv p b _).symm ⟨X ◁ snd _ _ ≫ H, by
        rw [Category.assoc, hp, whiskerLeft_fst_assoc]⟩
    have hK : (sectionSpaceHomEquiv p b _ K).val = X ◁ snd _ _ ≫ H := by
      rw [Equiv.apply_symm_apply]
    refine ⟨simplicialHomotopyOfCylinder K ?_ ?_⟩ <;>
    · apply (sectionSpaceHomEquiv p b Δ[0]).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_parameter, hK, sectionPoint_val]
      first | rw [← h₀] | rw [← h₁]
      rfl
  · rintro ⟨K⟩
    let H := (X ◁ k) ≫ (sectionSpaceHomEquiv p b _ K.h).val
    have h (i : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) (j : X ⟶ X ⊗ Δ[1]) (s : X ⟶ E) (hs : s ≫ p = b)
        (hi : i ≫ K.h = sectionPoint p b s hs) (hj : j ≫ (X ◁ k) = withPoint X ≫ (X ◁ i)) :
        j ≫ H = s := by
      rw [← Category.assoc, hj, Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, hi,
        sectionPoint_val, lift_fst_assoc, Category.id_comp]
    refine ⟨H, h SSet.ι₀ SSet.ι₀ t ht K.h₀ rfl, h SSet.ι₁ SSet.ι₁ t' ht' K.h₁ rfl, ?_⟩
    rw [Category.assoc, (sectionSpaceHomEquiv p b _ K.h).property, whiskerLeft_fst_assoc]

private theorem SectionHomotopic.over {p : E ⟶ B} {b : X ⟶ B} {t t' : X ⟶ E}
    (h : SectionHomotopic p b t t') : t ≫ p = b ∧ t' ≫ p = b := by
  obtain ⟨H, rfl, rfl, hp⟩ := h
  constructor
  · rw [Category.assoc, hp, SSet.ι₀_fst_assoc]
  · rw [Category.assoc, hp, SSet.ι₁_fst_assoc]

variable {p : E ⟶ B} (hp : leftFibrations p) {b : X ⟶ B}

private theorem SectionHomotopic.refl {t : X ⟶ E} (ht : t ≫ p = b) : SectionHomotopic p b t t :=
  ⟨fst _ _ ≫ t, SSet.ι₀_fst_assoc _ _, SSet.ι₁_fst_assoc _ _, by rw [Category.assoc, ht]⟩

include hp in
private theorem SectionHomotopic.symm {t t' : X ⟶ E} (h : SectionHomotopic p b t t') :
    SectionHomotopic p b t' t := by
  let : (sectionSpace p b).KanComplex := kanComplex_sectionSpace_left hp b
  obtain ⟨h₀, h₁⟩ := h.over
  rw [sectionHomotopic_iff p b h₀ h₁, ← toKanHomotopyCategory_map_eq_iff_homotopy] at h
  rw [sectionHomotopic_iff p b h₁ h₀, ← toKanHomotopyCategory_map_eq_iff_homotopy]
  exact h.symm

include hp in
private theorem SectionHomotopic.trans {t t' t'' : X ⟶ E} (h : SectionHomotopic p b t t')
    (h' : SectionHomotopic p b t' t'') : SectionHomotopic p b t t'' := by
  let : (sectionSpace p b).KanComplex := kanComplex_sectionSpace_left hp b
  obtain ⟨h₀, h₁⟩ := h.over
  obtain ⟨_, h₂⟩ := h'.over
  rw [sectionHomotopic_iff p b h₀ h₁, ← toKanHomotopyCategory_map_eq_iff_homotopy] at h
  rw [sectionHomotopic_iff p b h₁ h₂, ← toKanHomotopyCategory_map_eq_iff_homotopy] at h'
  rw [sectionHomotopic_iff p b h₀ h₂, ← toKanHomotopyCategory_map_eq_iff_homotopy]
  exact h.trans h'

private theorem SectionHomotopic.restrict {t t' : X ⟶ E} (h : SectionHomotopic p b t t')
    (i : D ⟶ X) {b' : D ⟶ B} (hb : i ≫ b = b') : SectionHomotopic p b' (i ≫ t) (i ≫ t') := by
  subst hb
  obtain ⟨H, h₀, h₁, hp⟩ := h
  refine ⟨(i ▷ Δ[1]) ≫ H, ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, h₀]
  · rw [SSet.ι₁_comp_assoc, h₁]
  · rw [Category.assoc, hp, whiskerRight_fst_assoc]

include hp in
private theorem sectionHomotopic_of_restrict {i : D ⟶ X}
    (hi : HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b)) {t t' : X ⟶ E}
    (ht : t ≫ p = b) (ht' : t' ≫ p = b) (h : SectionHomotopic p (i ≫ b) (i ≫ t) (i ≫ t')) :
    SectionHomotopic p b t t' := by
  let : (sectionSpace p b).KanComplex := kanComplex_sectionSpace_left hp b
  let : (sectionSpace p (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hi
  rw [sectionHomotopic_iff p _ (by rw [Category.assoc, ht]) (by rw [Category.assoc, ht']),
    ← sectionPoint_restriction p b i t ht, ← sectionPoint_restriction p b i t' ht',
    ← toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp, Functor.map_comp, cancel_mono,
    toKanHomotopyCategory_map_eq_iff_homotopy, ← sectionHomotopic_iff] at h
  exact h

private theorem exists_section_of_restrict {i : D ⟶ X}
    (hi : HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b)) {s : D ⟶ E}
    (hs : s ≫ p = i ≫ b) : ∃ t : X ⟶ E, t ≫ p = b ∧ SectionHomotopic p (i ≫ b) (i ≫ t) s := by
  obtain ⟨r, -, ⟨H⟩⟩ := hi
  obtain ⟨t, ht, h⟩ := sectionPoint_surjective p b (sectionPoint p (i ≫ b) s hs ≫ r)
  refine ⟨t, ht, ?_⟩
  rw [sectionHomotopic_iff p _ (by rw [Category.assoc, ht]) hs,
    ← sectionPoint_restriction p b i t ht, h, Category.assoc]
  simpa only [Category.comp_id] using
    KanHomotopyCategory.homotopy_precomp (sectionPoint p (i ≫ b) s hs) H

end Sections

section Families

/-- Arrows out of the one-point space, that is, spaces with a point. -/
private abbrev Pointed := fixedSourceArrows (spaces.ofKan onePointSpace.{u})
private abbrev proj : Pointed.{u} ⟶ spaces.{u} := fixedSourceArrowsTarget _
private abbrev at' {T : SSet.{u + 1}} (X : KanCat.{u}) : T ⟶ spaces.{u} :=
  SSet.const (spaces.ofKan X)
/-- Points of `X`, as arrows from the one-point space to `X`. -/
private abbrev incl (X : KanCat.{u}) :
    cylinderMappingFiber (spaces.ofKan onePointSpace) (spaces.ofKan X) ⟶ Pointed :=
  cylinderToFixedSource _ _

private theorem hproj : leftFibrations proj.{u} := leftFibrations_fixedSourceArrowsTarget _

private theorem incl_mono (X : KanCat.{u}) : Mono (incl X) := by
  refine ⟨fun f g h ↦ (cancel_mono (fixedSourceTargetFiberIso _ _).inv).1 ?_⟩
  apply pullback.hom_ext
  · simpa only [incl, cylinderToFixedSource, Category.assoc] using h
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_incl {T : SSet.{u + 1}} {X : KanCat.{u}} {t : T ⟶ Pointed}
    (ht : t ≫ proj = at' X) : ∃ s, s ≫ incl X = t := by
  refine ⟨pullback.lift t (SSet.stdSimplex.isTerminalObj₀.from T) (by rw [ht, SSet.comp_const]) ≫
    (fixedSourceTargetFiberIso _ _).hom, ?_⟩
  rw [incl, cylinderToFixedSource, Category.assoc, Iso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _

private theorem incl_homotopic_iff {T : SSet.{u + 1}} {X : KanCat.{u}}
    (s s' : T ⟶ cylinderMappingFiber (spaces.ofKan onePointSpace) (spaces.ofKan X)) :
    SectionHomotopic proj (at' X) (s ≫ incl X) (s' ≫ incl X) ↔ Nonempty (SSet.Homotopy s s') := by
  have := incl_mono X
  constructor
  · rintro ⟨H, h₀, h₁, hp⟩
    obtain ⟨K, rfl⟩ := exists_incl (X := X) (hp.trans (SSet.comp_const _ _))
    exact ⟨simplicialHomotopyOfCylinder K
      ((cancel_mono (incl X)).1 ((Category.assoc _ _ _).trans h₀))
      ((cancel_mono (incl X)).1 ((Category.assoc _ _ _).trans h₁))⟩
  · rintro ⟨H⟩
    refine ⟨H.h ≫ incl X, ?_, ?_, ?_⟩
    · rw [← Category.assoc, H.h₀]
    · rw [← Category.assoc, H.h₁]
    · rw [Category.assoc, cylinderToFixedSource_target, SSet.comp_const, SSet.comp_const]

/-- The family of arrows from the one-point space to `X` given by a family of points of `X`. -/
private def family {T : SSet.{u + 1}} {X : KanCat.{u}} (g : T ⟶ lifted X) : T ⟶ Pointed :=
  (g ≫ liftedSpaceToCylinder X) ≫ incl X

private theorem family_over {T : SSet.{u + 1}} {X : KanCat.{u}} (g : T ⟶ lifted X) :
    family g ≫ proj = at' X := by
  rw [family, Category.assoc, cylinderToFixedSource_target, SSet.comp_const]

private theorem comp_family {T T' : SSet.{u + 1}} {X : KanCat.{u}} (i : T' ⟶ T) (g : T ⟶ lifted X) :
    i ≫ family g = family (i ≫ g) := by
  simp only [family, Category.assoc]

private theorem family_homotopic_iff {T : SSet.{u + 1}} {X : KanCat.{u}} (g g' : T ⟶ lifted X) :
    SectionHomotopic proj (at' X) (family g) (family g') ↔ Nonempty (SSet.Homotopy g g') := by
  let : X.obj.KanComplex := X.property
  let : (lifted X).KanComplex := inferInstance
  let := cylinderMappingFiber_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan X)
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (liftedSpaceToCylinder_inverse X)
  rw [family, family, incl_homotopic_iff, ← toKanHomotopyCategory_map_eq_iff_homotopy,
    Functor.map_comp, Functor.map_comp, cancel_mono, toKanHomotopyCategory_map_eq_iff_homotopy]

private theorem exists_family {T : SSet.{u + 1}} {X : KanCat.{u}} {t : T ⟶ Pointed}
    (ht : t ≫ proj = at' X) : ∃ g : T ⟶ lifted X, SectionHomotopic proj (at' X) t (family g) := by
  obtain ⟨s, rfl⟩ := exists_incl ht
  obtain ⟨r, -, ⟨H⟩⟩ := liftedSpaceToCylinder_inverse X
  refine ⟨s ≫ r, SectionHomotopic.symm hproj ((incl_homotopic_iff _ _).2 ?_)⟩
  simpa only [Category.comp_id, Category.assoc] using KanHomotopyCategory.homotopy_precomp s H

private theorem exists_cylinder_lift {T : SSet.{u + 1}} {b : T ⊗ Δ[1] ⟶ spaces.{u}}
    {t : T ⟶ Pointed} (ht : t ≫ proj = SSet.ι₀ ≫ b) :
    ∃ l : T ⊗ Δ[1] ⟶ Pointed, SSet.ι₀ ≫ l = t ∧ l ≫ proj = b := by
  have sq : CommSq t SSet.ι₀ proj b := ⟨ht⟩
  have := (leftAnodyneExtensions_initialCylinderEndpoint T _ hproj).sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private theorem family_transport {T : SSet.{u + 1}} {X Y : KanCat.{u}}
    (e : SSet.Edge (spaces.ofKan X) (spaces.ofKan Y)) (g : T ⟶ lifted X)
    {l : T ⊗ Δ[1] ⟶ Pointed} (hl : l ≫ proj = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (h : SectionHomotopic proj (at' X) (SSet.ι₀ ≫ l) (family g)) :
    SectionHomotopic proj (at' Y) (SSet.ι₁ ≫ l)
      (family (g ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom)) := by
  obtain ⟨s, hs⟩ := exists_incl h.over.1
  have ht : (SSet.ι₁ ≫ l) ≫ proj = at' Y := by
    rw [Category.assoc, hl, ← cylinderFamilyPrism_spacesHom e, cylinderFamilyPrism_one]
  obtain ⟨t, ht⟩ := exists_incl ht
  rw [← hs, family, incl_homotopic_iff] at h
  rw [← ht]
  refine (incl_homotopic_iff (X := Y) t
    ((g ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom) ≫ liftedSpaceToCylinder Y)).2 ?_
  obtain ⟨H⟩ := h
  exact homotopy_fixedSource_transport e g l hl s t hs.symm ht.symm H

end Families

section Cones

variable {S : SSet.{u + 1}} {A Y A' Y' : KanCat.{u}}

private abbrev point (S : SSet.{u + 1}) : Δ[0] ⟶ simplicialLeftCone S :=
  simplicialLeftConePoint.app S
private abbrev base (S : SSet.{u + 1}) : S ⟶ simplicialLeftCone S := simplicialLeftConeDiagram.app S

/-- A point `a` of the apex and a map `g` from the shape correspond to each other if some section of
`Pointed` over the cone restricts to both, up to homotopy. -/
private def Corresponds (q : simplicialLeftCone S ⟶ spaces.{u}) (a : Δ[0] ⟶ lifted A)
    (g : S ⟶ lifted Y) : Prop :=
  ∃ t : simplicialLeftCone S ⟶ Pointed, t ≫ proj = q ∧
    SectionHomotopic proj (at' A) (point S ≫ t) (family a) ∧
    SectionHomotopic proj (at' Y) (base S ≫ t) (family g)

variable {q : simplicialLeftCone S ⟶ spaces.{u}}

private theorem point_restriction (q : simplicialLeftCone S ⟶ spaces.{u}) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction (point S) proj q) :=
  (isLeftCofinal_of_leftAnodyne (leftAnodyneExtensions_simplicialJoinInl_point
    S)).hasSimplicialHomotopyInverse_restriction hproj q

private theorem base_restriction (hq : IsLimitDiagram q) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction (base S) proj q) :=
  (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
    (undercategoryToFixedSource_sectionEquivalence (a := spaces.ofKan onePointSpace) rfl)
      q (base S)).1
      ((isLimitDiagram_iff_representableSectionRestriction q).1 hq _)

private theorem exists_corresponds (hA : point S ≫ q = at' A) (hY : base S ≫ q = at' Y)
    (a : Δ[0] ⟶ lifted A) : ∃ g : S ⟶ lifted Y, Corresponds q a g := by
  obtain ⟨t, ht, h⟩ := exists_section_of_restrict (point_restriction q)
    ((family_over a).trans hA.symm)
  obtain ⟨g, hg⟩ := exists_family (X := Y) (t := base S ≫ t) (by rw [Category.assoc, ht, hY])
  exact ⟨g, t, ht, hA ▸ h, hg⟩

private theorem Corresponds.homotopic (hA : point S ≫ q = at' A) (hY : base S ≫ q = at' Y)
    {a a' : Δ[0] ⟶ lifted A} {g g' : S ⟶ lifted Y}
    (h : Corresponds q a g) (h' : Corresponds q a' g') (H : Nonempty (SSet.Homotopy a a')) :
    Nonempty (SSet.Homotopy g g') := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  obtain ⟨t', ht', h₁', h₂'⟩ := h'
  have h₃ := (h₁.trans hproj ((family_homotopic_iff a a').2 H)).trans hproj (h₁'.symm hproj)
  have h₄ := sectionHomotopic_of_restrict hproj (point_restriction q) ht ht' (hA.symm ▸ h₃)
  exact (family_homotopic_iff g g').1
    ((h₂.symm hproj).trans hproj ((h₄.restrict (base S) hY).trans hproj h₂'))

private theorem Corresponds.homotopic_point (hA : point S ≫ q = at' A) (hY : base S ≫ q = at' Y)
    (hq : IsLimitDiagram q) {a a' : Δ[0] ⟶ lifted A}
    {g g' : S ⟶ lifted Y} (h : Corresponds q a g) (h' : Corresponds q a' g')
    (H : Nonempty (SSet.Homotopy g g')) : Nonempty (SSet.Homotopy a a') := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  obtain ⟨t', ht', h₁', h₂'⟩ := h'
  have h₃ := (h₂.trans hproj ((family_homotopic_iff g g').2 H)).trans hproj (h₂'.symm hproj)
  have h₄ := sectionHomotopic_of_restrict hproj (base_restriction hq) ht ht' (hY.symm ▸ h₃)
  exact (family_homotopic_iff a a').1
    ((h₁.symm hproj).trans hproj ((h₄.restrict (point S) hA).trans hproj h₁'))

private theorem exists_corresponds_of_isLimit (hA : point S ≫ q = at' A) (hY : base S ≫ q = at' Y)
    (hq : IsLimitDiagram q) (g : S ⟶ lifted Y) :
    ∃ a : Δ[0] ⟶ lifted A, Corresponds q a g := by
  obtain ⟨t, ht, h⟩ := exists_section_of_restrict (base_restriction hq)
    ((family_over g).trans hY.symm)
  obtain ⟨a, ha⟩ := exists_family (X := A) (t := point S ≫ t) (by rw [Category.assoc, ht, hA])
  exact ⟨a, t, ht, ha, hY ▸ h⟩

private theorem const_ι₀ :
    (SSet.ι₀ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫ snd (Δ[0] : SSet.{u}) Δ[1] = SSet.stdSimplex.δ 1 := by
  rw [SSet.ι₀_snd]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  obtain rfl : i = 0 := by omega
  rfl

private theorem const_ι₁ :
    (SSet.ι₁ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫ snd (Δ[0] : SSet.{u}) Δ[1] = SSet.stdSimplex.δ 0 := by
  rw [SSet.ι₁_snd]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  obtain rfl : i = 0 := by omega
  rfl

/-- Evaluation at a vertex of the shape is composition with the leg of the cone. -/
private theorem Corresponds.evaluation {a : Δ[0] ⟶ lifted A} {g : S ⟶ lifted Y}
    (h : Corresponds q a g) (s : Δ[0] ⟶ S) (k : Δ[1] ⟶ simplicialLeftCone S)
    (h₀ : SSet.stdSimplex.δ 1 ≫ k = point S) (h₁ : SSet.stdSimplex.δ 0 ≫ k = s ≫ base S)
    (e : SSet.Edge (spaces.ofKan A) (spaces.ofKan Y)) (he : k ≫ q = SSet.yonedaEquiv.symm e.edge) :
    Nonempty (SSet.Homotopy (s ≫ g)
      (a ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom)) := by
  obtain ⟨t, ht, h₂, h₃⟩ := h
  have h₄ := family_transport e a (l := snd _ _ ≫ k ≫ t)
    (by rw [Category.assoc, Category.assoc, ht, he])
    (by rw [← Category.assoc, const_ι₀, ← Category.assoc, h₀]; exact h₂)
  rw [← Category.assoc, const_ι₁, ← Category.assoc, h₁, Category.assoc] at h₄
  rw [← family_homotopic_iff, ← comp_family]
  exact ((h₃.restrict s (SSet.comp_const _ _)).symm hproj).trans hproj h₄

/-- A morphism of cones acts by composition with the maps of apexes and of values. -/
private theorem Corresponds.naturality {a : Δ[0] ⟶ lifted A} {g : S ⟶ lifted Y}
    {q' : simplicialLeftCone S ⟶ spaces.{u}} (h : Corresponds q a g)
    (H : simplicialLeftCone S ⊗ Δ[1] ⟶ spaces.{u}) (H₀ : SSet.ι₀ ≫ H = q) (H₁ : SSet.ι₁ ≫ H = q')
    (eA : SSet.Edge (spaces.ofKan A) (spaces.ofKan A'))
    (hA : (point S ▷ Δ[1]) ≫ H = snd _ _ ≫ SSet.yonedaEquiv.symm eA.edge)
    (eY : SSet.Edge (spaces.ofKan Y) (spaces.ofKan Y'))
    (hY : (base S ▷ Δ[1]) ≫ H = snd _ _ ≫ SSet.yonedaEquiv.symm eY.edge) :
    Corresponds q' (a ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom eA).hom)
      (g ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom eY).hom) := by
  obtain ⟨t, ht, h₂, h₃⟩ := h
  obtain ⟨l, hl₀, hl⟩ := exists_cylinder_lift (ht.trans H₀.symm)
  refine ⟨SSet.ι₁ ≫ l, by rw [Category.assoc, hl, H₁], ?_, ?_⟩
  · rw [← SSet.ι₁_comp_assoc]
    refine family_transport eA a (by rw [Category.assoc, hl, hA]) ?_
    rw [SSet.ι₀_comp_assoc, hl₀]
    exact h₂
  · rw [← SSet.ι₁_comp_assoc]
    refine family_transport eY g (by rw [Category.assoc, hl, hY]) ?_
    rw [SSet.ι₀_comp_assoc, hl₀]
    exact h₃

end Cones

section Classes

private theorem uncurry_const_functionSpaceVertex {K X T : SSet.{u}} (g : K ⟶ X) :
    uncurry (SSet.const (SSet.functionSpaceVertexEquiv K X g) : T ⟶ (ihom K).obj X) =
      fst _ _ ≫ g := by
  rw [← uncurry_functionSpaceDiagramPoint g T, functionSpaceDiagramPoint,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem eval_functionSpaceVertex {K X : SSet.{u}} (g : K ⟶ X) (s : K _⦋0⦌) :
    (evalAtVertex s X).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv K X g) = g.app (op ⦋0⦌) s := by
  rw [← SSet.yonedaEquiv_const (SSet.functionSpaceVertexEquiv K X g), ← SSet.yonedaEquiv_comp,
    comp_evalAtVertex, uncurry_const_functionSpaceVertex, lift_fst_assoc, SSet.const_comp,
    SSet.yonedaEquiv_const]

/-- Evaluation of the class of a map at a vertex is the component of its value. -/
theorem mapπ₀_eval_simplicialMapClass {K X : SSet.{u}} (g : K ⟶ X) (s : K _⦋0⦌) :
    SSet.mapπ₀ (evalAtVertex s X) (simplicialMapClass g) = SSet.π₀.mk (g.app (op ⦋0⦌) s) :=
  (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (eval_functionSpaceVertex g s))

/-- For a Kan complex `X`, whether a map to `X` extends along a monomorphism depends only on its
homotopy class. -/
theorem exists_extension_iff_simplicialMapClass {B C X : SSet.{u}} (i : B ⟶ C) [Mono i]
    [X.KanComplex] (g : B ⟶ X) :
    (∃ h : C ⟶ X, i ≫ h = g) ↔ ∃ h : C ⟶ X, simplicialMapClass (i ≫ h) = simplicialMapClass g := by
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨h, congrArg _ hh⟩, fun ⟨h, hh⟩ ↦ ?_⟩
  have hp : SSet.mapπ₀ ((pre i).app X) (simplicialMapClass h) =
      SSet.π₀.mk (SSet.functionSpaceVertexEquiv B X g) :=
    ((SSet.mapπ₀_mk _ _).trans
      (congrArg SSet.π₀.mk (SSet.functionSpaceVertexEquiv_pre i h))).trans hh
  obtain ⟨v, hv⟩ := exists_vertex_of_mapπ₀_eq ((pre i).app X) _ hp
  refine ⟨(SSet.functionSpaceVertexEquiv C X).symm v,
    (SSet.functionSpaceVertexEquiv B X).injective ?_⟩
  rw [← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply, hv]

/-- A sphere in a Kan complex extends to the simplex exactly when it is homotopic to a constant
map. -/
theorem exists_simplex_extension_iff_simplicialMapClass_eq_const {X : SSet.{u}} [X.KanComplex]
    {k : ℕ} (g : (∂Δ[k] : SSet.{u}) ⟶ X) :
    (∃ h : Δ[k] ⟶ X, (SSet.boundary k).ι ≫ h = g) ↔
      ∃ x : X _⦋0⦌, simplicialMapClass g = simplicialMapClass (SSet.const x) := by
  constructor
  · rintro ⟨h, rfl⟩
    let v : (Δ[0] : SSet.{u}) ⟶ Δ[k] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
    let r := SSet.stdSimplex.isTerminalObj₀.from (Δ[k] : SSet.{u})
    have hv : IsIso (toKanHomotopyCategory.map v) :=
      isIso_toKanHomotopyCategory_map_of_anodyneExtensions
        (anodyneExtensions_vertex_of_isWeaklyContractible v (isWeaklyContractible_stdSimplex ⦋k⦌))
    have hr : toKanHomotopyCategory.map (r ≫ v) = 𝟙 _ := by
      rw [← cancel_epi (toKanHomotopyCategory.map v), ← Functor.map_comp, ← Category.assoc,
        show v ≫ r = 𝟙 _ from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp,
        Category.comp_id]
    refine ⟨h.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0),
      (simplicialMapClass_eq_iff_homotopy _ _).2
        ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 ?_)⟩
    have hc : (SSet.const (h.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) :
        (∂Δ[k] : SSet.{u}) ⟶ X) =
        (SSet.boundary k).ι ≫ (r ≫ v) ≫ h := by
      rw [SSet.comp_const, SSet.const_comp, SSet.comp_const]
    rw [hc, Functor.map_comp, Functor.map_comp, Functor.map_comp, hr, Category.id_comp]
  · rintro ⟨x, hx⟩
    refine (exists_extension_iff_simplicialMapClass _ g).2 ⟨SSet.const x, ?_⟩
    rw [SSet.comp_const, hx]

end Classes

section Points

variable {A Y : KanCat.{u}} {K : SSet.{u}} {S : SSet.{u + 1}}

/-- A vertex as a map from the point to the lifted space. -/
private abbrev vertexMap (a : A.obj _⦋0⦌) : (Δ[0] : SSet.{u + 1}) ⟶ lifted A :=
  SSet.const (ULift.up a)

private theorem yonedaEquiv_vertexMap (a : A.obj _⦋0⦌) :
    SSet.yonedaEquiv (vertexMap a) = (ULift.up a : (lifted A) _⦋0⦌) :=
  SSet.yonedaEquiv_const (X := lifted A) (ULift.up a)

private theorem vertexMap_homotopic_iff (a a' : A.obj _⦋0⦌) :
    Nonempty (SSet.Homotopy (vertexMap a) (vertexMap a')) ↔ SSet.π₀.mk a = SSet.π₀.mk a' := by
  let : A.obj.KanComplex := A.property
  let : (lifted A).KanComplex := inferInstance
  have hδ (i : Fin 2) (z : (Δ[1] : SSet.{u + 1}) ⟶ lifted A) :
      SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ z) = (lifted A).δ i (SSet.yonedaEquiv z) :=
    (SSet.yonedaEquiv_naturality (SimplexCategory.δ i) z).symm
  constructor
  · rintro ⟨H⟩
    let m : (Δ[1] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1] :=
      lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    have hm (i : Fin 2) (k : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
        (hk : k ≫ snd _ _ = SSet.stdSimplex.δ i) : SSet.stdSimplex.δ i ≫ m = k := by
      apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, lift_snd, Category.comp_id, hk]
    refine SSet.π₀.sound ⟨(SSet.yonedaEquiv (m ≫ H.h)).down, ?_, ?_⟩
    · have h := hδ 1 (m ≫ H.h)
      rw [← Category.assoc, hm 1 _ const_ι₀, H.h₀, yonedaEquiv_vertexMap] at h
      exact congrArg ULift.down h.symm
    · have h := hδ 0 (m ≫ H.h)
      rw [← Category.assoc, hm 0 _ const_ι₁, H.h₁, yonedaEquiv_vertexMap] at h
      exact congrArg ULift.down h.symm
  · intro h
    have h' := (SSet.π₀.mk_eq_mk_iff _ _).1 h
    have r := equivalence_simplicialHomotopy (Δ[0] : SSet.{u + 1}) (lifted A)
    clear h
    induction h' with
    | rel x y e =>
      obtain ⟨e⟩ := e
      let z : (Δ[1] : SSet.{u + 1}) ⟶ lifted A := SSet.yonedaEquiv.symm (ULift.up e.edge)
      have hz : SSet.yonedaEquiv z = ULift.up e.edge := Equiv.apply_symm_apply _ _
      refine ⟨simplicialHomotopyOfCylinder (snd _ _ ≫ z) ?_ ?_⟩ <;> apply SSet.yonedaEquiv.injective
      · rw [← Category.assoc, const_ι₀, hδ, hz]
        exact (congrArg ULift.up e.src_eq).trans (yonedaEquiv_vertexMap _).symm
      · rw [← Category.assoc, const_ι₁, hδ, hz]
        exact (congrArg ULift.up e.tgt_eq).trans (yonedaEquiv_vertexMap _).symm
    | refl x => exact r.refl _
    | symm x y _ h => exact r.symm h
    | trans x y z _ _ h h' => exact r.trans h h'

variable (j : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ S)

/-- A map `K ⟶ Y` as a map on the shape `S`. -/
private abbrev liftMap (g : K ⟶ Y.obj) : S ⟶ lifted Y :=
  j.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map g

private theorem liftMap_homotopic_iff (g g' : K ⟶ Y.obj) :
    Nonempty (SSet.Homotopy (liftMap j g) (liftMap j g')) ↔
      simplicialMapClass g = simplicialMapClass g' := by
  let : Y.obj.KanComplex := Y.property
  let : (lifted Y).KanComplex := inferInstance
  rw [simplicialMapClass_eq_iff_homotopy, ← homotopy_ulift_iff.{u, u + 1},
    ← toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp, Functor.map_comp, cancel_epi,
    toKanHomotopyCategory_map_eq_iff_homotopy]

private theorem exists_liftMap (g : S ⟶ lifted Y) : ∃ g', liftMap j g' = g := by
  refine ⟨fullyFaithfulSSetULift.{u, u + 1}.preimage (j.hom ≫ g), ?_⟩
  rw [liftMap, fullyFaithfulSSetULift.map_preimage, Iso.inv_hom_id_assoc]

variable {a y : spaces.{u} _⦋0⦌} (q : simplicialLeftCone S ⟶ spaces.{u})
  (ha : simplicialLeftConePoint.app S ≫ q = SSet.const a)
  (hy : simplicialLeftConeDiagram.app S ≫ q = SSet.const y)

private theorem const_vertexEquiv {T : SSet.{u + 1}} {f : T ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌}
    (h : f = SSet.const x) : f = at' (spaces.vertexEquiv x) :=
  h.trans (congrArg SSet.const (spaces.ofKan_vertexEquiv x).symm)

include ha hy in
private theorem exists_conePointClass (c : SSet.π₀ (spaces.vertexEquiv a).obj) :
    ∃ w : (simplicialMapClasses K).obj (spaces.vertexEquiv y).obj,
      ∀ (p : (spaces.vertexEquiv a).obj _⦋0⦌) (g : K ⟶ (spaces.vertexEquiv y).obj),
        SSet.π₀.mk p = c → Corresponds q (vertexMap p) (liftMap j g) →
          simplicialMapClass g = w := by
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨g, hg⟩ := exists_corresponds (const_vertexEquiv ha) (const_vertexEquiv hy) (vertexMap p)
  obtain ⟨g, rfl⟩ := exists_liftMap j g
  exact ⟨simplicialMapClass g, fun p' g' hp h ↦ (liftMap_homotopic_iff j _ _).1
    (h.homotopic (const_vertexEquiv ha) (const_vertexEquiv hy) hg
      ((vertexMap_homotopic_iff _ _).2 hp))⟩

/-- Let `q` be a cone in the infinity-category of spaces with apex `a` over the constant diagram
with value `y` on a shape `S`, which is the universe lift of a small simplicial set `K`. A component
of the space `a` determines a homotopy class of maps from `K` to the space `y`. -/
def conePointClass (c : SSet.π₀ (spaces.vertexEquiv a).obj) :
    (simplicialMapClasses K).obj (spaces.vertexEquiv y).obj :=
  (exists_conePointClass j q ha hy c).choose

private theorem conePointClass_eq {p : (spaces.vertexEquiv a).obj _⦋0⦌}
    {g : K ⟶ (spaces.vertexEquiv y).obj} (h : Corresponds q (vertexMap p) (liftMap j g)) :
    conePointClass j q ha hy (SSet.π₀.mk p) = simplicialMapClass g :=
  ((exists_conePointClass j q ha hy _).choose_spec p g rfl h).symm

private theorem exists_conePointClass_eq (p : (spaces.vertexEquiv a).obj _⦋0⦌) :
    ∃ g : K ⟶ (spaces.vertexEquiv y).obj, Corresponds q (vertexMap p) (liftMap j g) ∧
      conePointClass j q ha hy (SSet.π₀.mk p) = simplicialMapClass g := by
  obtain ⟨g, hg⟩ := exists_corresponds (const_vertexEquiv ha) (const_vertexEquiv hy) (vertexMap p)
  obtain ⟨g, rfl⟩ := exists_liftMap j g
  exact ⟨g, hg, conePointClass_eq j q ha hy hg⟩

/-- For a limit cone over a constant diagram, the components of the apex are the homotopy classes of
maps from the shape to the constant value. -/
theorem conePointClass_bijective (hq : IsLimitDiagram q) :
    Function.Bijective (conePointClass j q ha hy) := by
  have hA := const_vertexEquiv ha
  have hY := const_vertexEquiv hy
  constructor
  · intro c c' h
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨p', rfl⟩ := SSet.π₀.mk_surjective c'
    obtain ⟨g, hg, hg'⟩ := exists_conePointClass_eq j q ha hy p
    obtain ⟨g₁, hg₁, hg₁'⟩ := exists_conePointClass_eq j q ha hy p'
    exact (vertexMap_homotopic_iff _ _).1 (hg.homotopic_point hA hY hq hg₁
      ((liftMap_homotopic_iff j _ _).2 (hg'.symm.trans (h.trans hg₁'))))
  · intro w
    obtain ⟨g, rfl⟩ := simplicialMapClass_surjective _ _ w
    obtain ⟨p, hp⟩ := exists_corresponds_of_isLimit hA hY hq (liftMap j g)
    have h : vertexMap (SSet.yonedaEquiv p).down = p := by
      apply SSet.yonedaEquiv.injective
      exact SSet.yonedaEquiv_const _
    exact ⟨SSet.π₀.mk (SSet.yonedaEquiv p).down, conePointClass_eq j q ha hy (h.symm ▸ hp)⟩

/-- The edge of the left cone from the cone point to a vertex of the shape. -/
@[expose] def simplicialLeftConeLeg (s : S _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⟶ simplicialLeftCone S :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const s))

private theorem joinPoints_src :
    LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (1 : Fin 2) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  exact congrArg SSet.stdSimplex.map (by decide)

private theorem joinPoints_tgt :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  exact congrArg SSet.stdSimplex.map (by decide)

/-- A leg of the left cone starts at the cone point. -/
theorem simplicialLeftConeLeg_source (s : S _⦋0⦌) :
    SSet.stdSimplex.δ 1 ≫ simplicialLeftConeLeg s = simplicialLeftConePoint.app S := by
  rw [simplicialLeftConeLeg]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Iso.comp_inv_eq _).2 joinPoints_src.symm)).trans ?_)
  exact (simplicialJoinInl_naturality _ _).trans (Category.id_comp _)

/-- A leg of the left cone ends at its vertex of the shape. -/
theorem simplicialLeftConeLeg_target (s : S _⦋0⦌) :
    SSet.stdSimplex.δ 0 ≫ simplicialLeftConeLeg s =
      SSet.const s ≫ simplicialLeftConeDiagram.app S := by
  rw [simplicialLeftConeLeg]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Iso.comp_inv_eq _).2 joinPoints_tgt.symm)).trans ?_)
  exact simplicialJoinInr_naturality _ _

/-- The value at a vertex `s` of the class of a point is the image of the point under the leg `e` of
the cone at `s`. -/
theorem mapπ₀_eval_conePointClass (s : K _⦋0⦌) (e : SSet.Edge a y)
    (he : SSet.yonedaEquiv.symm e.edge =
      simplicialLeftConeLeg (j.hom.app (op ⦋0⦌) (ULift.up s)) ≫ q)
    (c : SSet.π₀ (spaces.vertexEquiv a).obj) :
    SSet.mapπ₀ (evalAtVertex s _) (conePointClass j q ha hy c) =
      SSet.mapπ₀ (spacesHom e).hom c := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective a
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨g, hg, hg'⟩ := exists_conePointClass_eq j q ha hy p
  have h := hg.evaluation (A := A) (Y := Y) (SSet.const (j.hom.app (op ⦋0⦌) (ULift.up s))) _
    (simplicialLeftConeLeg_source _) (simplicialLeftConeLeg_target _) e he.symm
  have h₁ : (SSet.const (j.hom.app (op ⦋0⦌) (ULift.up s)) : Δ[0] ⟶ S) ≫ liftMap (Y := Y) j g =
      vertexMap (g.app (op ⦋0⦌) s) := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    change ((SSet.uliftFunctor.{u + 1, u}).map g).app (op ⦋0⦌)
      ((j.hom ≫ j.inv).app (op ⦋0⦌) (ULift.up s)) = _
    rw [j.hom_inv_id]
    rfl
  have h₂ : vertexMap (A := A) p ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom =
      vertexMap (A := Y) ((spacesHom e).hom.app (op ⦋0⦌) p) := SSet.const_comp _ _
  rw [hg', SSet.mapπ₀_mk, mapπ₀_eval_simplicialMapClass]
  exact (vertexMap_homotopic_iff (A := Y) _ _).1 (h₁ ▸ h₂ ▸ h)

variable {a' y' : spaces.{u} _⦋0⦌} (q' : simplicialLeftCone S ⟶ spaces.{u})
  (ha' : simplicialLeftConePoint.app S ≫ q' = SSet.const a')
  (hy' : simplicialLeftConeDiagram.app S ≫ q' = SSet.const y')

/-- Let `H` be a morphism from the cone `q` over `y` to the cone `q'` over `y'`, constant on the
shape at an edge `β : y ⟶ y'`, and let `α : a ⟶ a'` be its value at the cone point. Then the class
of the image of a point `c` under `α` is the composite of the class of `c` with `β`. -/
theorem conePointClass_naturality (H : simplicialLeftCone S ⊗ Δ[1] ⟶ spaces.{u})
    (H₀ : SSet.ι₀ ≫ H = q) (H₁ : SSet.ι₁ ≫ H = q') (α : SSet.Edge a a') (β : SSet.Edge y y')
    (hα : (simplicialLeftConePoint.app S ▷ Δ[1]) ≫ H = snd _ _ ≫ SSet.yonedaEquiv.symm α.edge)
    (hβ : (simplicialLeftConeDiagram.app S ▷ Δ[1]) ≫ H = snd _ _ ≫ SSet.yonedaEquiv.symm β.edge)
    (c : SSet.π₀ (spaces.vertexEquiv a).obj) :
    conePointClass j q' ha' hy' (SSet.mapπ₀ (spacesHom α).hom c) =
      (simplicialMapClasses K).map (spacesHom β).hom (conePointClass j q ha hy c) := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective a
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  obtain ⟨A', rfl⟩ := spaces.vertexEquiv.symm.surjective a'
  obtain ⟨Y', rfl⟩ := spaces.vertexEquiv.symm.surjective y'
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨g, hg, hg'⟩ := exists_conePointClass_eq j q ha hy p
  have h := hg.naturality (A := A) (Y := Y) (A' := A') (Y' := Y') H H₀ H₁ α hα β hβ
  have h₂ : vertexMap (A := A) p ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom α).hom =
      vertexMap (A := A') ((spacesHom α).hom.app (op ⦋0⦌) p) := SSet.const_comp _ _
  have h₁ : liftMap (Y := Y) j g ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom β).hom =
      liftMap (Y := Y') j (g ≫ (spacesHom β).hom) :=
    (Category.assoc _ _ _).trans (congrArg (j.inv ≫ ·) (Functor.map_comp _ _ _).symm)
  rw [hg', simplicialMapClasses_map_class, SSet.mapπ₀_mk]
  exact conePointClass_eq j q' ha' hy' (h₁ ▸ h₂ ▸ h)

/-! ### Cones of diagrams -/

variable {B : SSet.{u + 1}} (Q : simplicialLeftCone S ⟶ (ihom B).obj spaces.{u})
  {P G : B ⟶ spaces.{u}}

/-- A map to a function space which is constant at the diagram `P` has the constant value `P b` at
each vertex `b`. -/
theorem comp_evalAtVertex_eq_const {T L : SSet.{u + 1}} {i : T ⟶ L}
    {Q : L ⟶ (ihom B).obj spaces.{u}}
    (h : i ≫ Q = SSet.const (SSet.functionSpaceVertexEquiv B spaces.{u} P)) (b : B _⦋0⦌) :
    i ≫ Q ≫ evalAtVertex b spaces.{u} = SSet.const (P.app (op ⦋0⦌) b) := by
  rw [← Category.assoc, h, SSet.const_comp, eval_functionSpaceVertex]

/-- Let `Q` be a cone of diagrams `B ⟶ spaces`, with apex `P` and constant value `G`. Then the
classes given by its values are natural along the edges of `B`. -/
theorem conePointClass_evalAtVertex_naturality
    (hP : simplicialLeftConePoint.app S ≫ Q = SSet.const (SSet.functionSpaceVertexEquiv B _ P))
    (hG : simplicialLeftConeDiagram.app S ≫ Q = SSet.const (SSet.functionSpaceVertexEquiv B _ G))
    {b b' : B _⦋0⦌} (e : SSet.Edge b b')
    (c : SSet.π₀ (spaces.vertexEquiv (P.app (op ⦋0⦌) b)).obj) :
    conePointClass j (Q ≫ evalAtVertex b' _) (comp_evalAtVertex_eq_const hP b')
        (comp_evalAtVertex_eq_const hG b') (SSet.mapπ₀ (spacesHom (e.map P)).hom c) =
      (simplicialMapClasses K).map (spacesHom (e.map G)).hom
        (conePointClass j (Q ≫ evalAtVertex b _) (comp_evalAtVertex_eq_const hP b)
          (comp_evalAtVertex_eq_const hG b) c) := by
  let z : (Δ[1] : SSet.{u + 1}) ⟶ B := SSet.yonedaEquiv.symm e.edge
  let H : simplicialLeftCone S ⊗ Δ[1] ⟶ spaces.{u} := lift (snd _ _ ≫ z) (fst _ _) ≫ uncurry Q
  have hrow {T : SSet.{u + 1}} (i : T ⟶ simplicialLeftCone S) {R : B ⟶ spaces.{u}}
      (h : i ≫ Q = SSet.const (SSet.functionSpaceVertexEquiv B _ R)) :
      (i ▷ Δ[1]) ≫ H = snd _ _ ≫ SSet.yonedaEquiv.symm (e.map R).edge := by
    have h₁ : (i ▷ Δ[1]) ≫ lift (snd _ _ ≫ z) (fst _ _) = lift (snd _ _ ≫ z) (fst _ _) ≫ B ◁ i := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h₂ : z ≫ R = SSet.yonedaEquiv.symm (e.map R).edge := by
      rw [SSet.yonedaEquiv_symm_comp]
      rfl
    rw [← Category.assoc, h₁, Category.assoc, ← uncurry_natural_left, h,
      uncurry_const_functionSpaceVertex, lift_fst_assoc, Category.assoc, h₂]
  have hend (b₀ : B _⦋0⦌) (k : simplicialLeftCone S ⟶ simplicialLeftCone S ⊗ Δ[1])
      (h₀ : k ≫ fst _ _ = 𝟙 _) (h₁ : k ≫ snd _ _ ≫ z = SSet.const b₀) :
      k ≫ H = Q ≫ evalAtVertex b₀ _ := by
    rw [comp_evalAtVertex, ← Category.assoc, comp_lift, h₀, h₁]
  refine conePointClass_naturality j _ _ _ _ _ _ H (hend b _ (SSet.ι₀_fst _) ?_)
    (hend b' _ (SSet.ι₁_fst _) ?_) _ _ (hrow _ hP) (hrow _ hG) c
  · rw [SSet.ι₀_snd_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _),
      ← SSet.stdSimplex.δ_one_eq_const, Category.assoc, e.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  · rw [SSet.ι₁_snd_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _),
      ← SSet.stdSimplex.δ_zero_eq_const, Category.assoc, e.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]

end Points

section Spheres

/-- The universe lift of the boundary of a simplex is the boundary of the simplex. -/
def boundaryULiftIso (k : ℕ) :
    (SSet.uliftFunctor.{u + 1, u}).obj (∂Δ[k] : SSet.{u}) ≅ (∂Δ[k] : SSet.{u + 1}) :=
  uliftBoundaryIso.{u} k

/-- The comparison of boundaries preserves the last vertex. -/
theorem boundaryULiftIso_hom_boundaryLastVertex (n : ℕ) :
    (boundaryULiftIso.{u} (n + 1)).hom.app (op ⦋0⦌) (ULift.up (boundaryLastVertex n)) =
      boundaryLastVertex n := by
  rfl

end Spheres

end
end HigherToposTheory
