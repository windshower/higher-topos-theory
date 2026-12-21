/-
The proof of `SimplicialMap.isCategoricalEquivalence_iff_quasicategoryReplacement_map`
follows the proof of `SSet.categoricalEquivalences_quasicategoryReplacement_map_iff` in
LeanFormalizations/Quasicategories/QuasicategoryReplacement.lean at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import HigherToposTheory.Chapter1.RealizedLiftingTests
import LeanFormalizations.Quasicategories.CoherentInnerAnodyneHoms
import LeanFormalizations.Quasicategories.InnerAnodyneVertices
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-!
# Closure properties of categorical equivalences

This module collects the basic closure properties of the categorical equivalences of
[HTT Definition 1.1.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43)
(`SimplicialMap.IsCategoricalEquivalence`, the H-enriched test on the actual coherent
realization).

* Isomorphisms are inner anodyne and hence categorical equivalences. The class has the
  two-out-of-three property; these statements are thin wrappers around the invariance of full
  faithfulness and essential surjectivity under composition with a geometric equivalence. A
  categorical equivalence also induces an equivalence of ordinary homotopy categories.
* [HTT Lemma 2.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=107)
  (printed p. 89): inner anodyne maps are categorical equivalences. Such a map is bijective
  on vertices, and the shared inner-anodyne results make each induced map of coherent homs
  a Kan anodyne extension, hence a geometric weak equivalence.
* The shared functorial quasicategory replacement `SSet.quasicategoryReplacement` has inner
  anodyne units. With two-out-of-three, a map is a categorical equivalence exactly when the
  induced map of replacements is one.
* Every arrow of the homotopy category of a standard simplex goes up in the vertex order
  (`le_of_hom_homotopyCategory_stdSimplex`). Hence the inclusion of the vertex `0` into `Δ¹` is not
  a categorical equivalence (`SimplicialMap.not_isCategoricalEquivalence_stdSimplex_δ_one`), and by
  two-out-of-three neither is `Δ¹ ⟶ Δ⁰`
  (`SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint`), a weak homotopy
  equivalence. This illustrates
  [HTT Remark 1.1.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43), which prints no
  example.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace SimplicialMap

variable {X Y Z : SSet.{u}}

/-- **HTT Lemma 2.2.5.2.** An inner anodyne map is a categorical equivalence in the sense of
HTT Definition 1.1.5.14. It is bijective on vertices, and the shared inner-anodyne results make
every induced map of coherent homs anodyne. -/
theorem isCategoricalEquivalence_of_innerAnodyneExtensions {A B : SSet.{u}}
    {i : A ⟶ B} (hi : innerAnodyneExtensions i) : SimplicialMap.IsCategoricalEquivalence i := by
  refine (SimplicialMap.isGeometricEquivalence_iff _).2 ⟨fun x y ↦ ?_, ?_⟩
  · exact Localization.inverts simplicialGeometricWeakEquivalences.Q
      simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (LeanFormalizations.Quasicategories.CoherentWeight.anodyneExtensions_realizedInnerAnodyneHom
          coherentRealizationStdSimplexIso coherentRealizationObjectsIso hi x y))
  · refine Functor.essSurj_of_surj fun d ↦ ?_
    induction d using SSet.HomotopyCategory.rec with
    | mk y =>
      obtain ⟨x, rfl⟩ := hi.bijective_app_zero.2 y
      exact ⟨SSet.HomotopyCategory.mk x, rfl⟩

namespace IsCategoricalEquivalence

/-- Every isomorphism of simplicial sets is a categorical equivalence. -/
theorem of_isIso (f : X ⟶ Y) [IsIso f] : IsCategoricalEquivalence f :=
  isCategoricalEquivalence_of_innerAnodyneExtensions
    (MorphismProperty.of_isIso innerAnodyneExtensions f)

/-- Identities are categorical equivalences. -/
theorem id (X : SSet.{u}) : IsCategoricalEquivalence (𝟙 X) :=
  of_isIso (𝟙 X)

/-- Categorical equivalences are closed under composition. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCategoricalEquivalence f)
    (hg : IsCategoricalEquivalence g) : IsCategoricalEquivalence (f ≫ g) := by
  have h := precomp_geometricEquivalence_iff f g hf
  obtain ⟨ff, es⟩ := (isGeometricEquivalence_iff g).1 hg
  exact (isGeometricEquivalence_iff (f ≫ g)).2 ⟨h.1.2 ff, h.2.2 es⟩

/-- If `f` and `f ≫ g` are categorical equivalences, then so is `g`. -/
theorem of_precomp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCategoricalEquivalence f)
    (hfg : IsCategoricalEquivalence (f ≫ g)) : IsCategoricalEquivalence g := by
  have h := precomp_geometricEquivalence_iff f g hf
  obtain ⟨ff, es⟩ := (isGeometricEquivalence_iff (f ≫ g)).1 hfg
  exact (isGeometricEquivalence_iff g).2 ⟨h.1.1 ff, h.2.1 es⟩

/-- If `g` and `f ≫ g` are categorical equivalences, then so is `f`. -/
theorem of_postcomp {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsCategoricalEquivalence g)
    (hfg : IsCategoricalEquivalence (f ≫ g)) : IsCategoricalEquivalence f := by
  have h := postcomp_geometricEquivalence_iff f g hg
  obtain ⟨ff, es⟩ := (isGeometricEquivalence_iff (f ≫ g)).1 hfg
  exact (isGeometricEquivalence_iff f).2 ⟨h.1.1 ff, h.2.1 es⟩

/-- A categorical equivalence induces an equivalence of ordinary homotopy categories. -/
theorem isEquivalence_mapHomotopyCategory {f : X ⟶ Y} (hf : IsCategoricalEquivalence f) :
    (mapHomotopyCategory f).IsEquivalence := by
  obtain ⟨ff, es⟩ := (isGeometricEquivalence_iff f).1 hf
  exact ff.isEquivalence_iff.2 es

end IsCategoricalEquivalence

/-- The unit of the shared quasicategory replacement is a categorical equivalence. -/
theorem isCategoricalEquivalence_quasicategoryReplacementUnit (X : SSet.{u}) :
    IsCategoricalEquivalence (quasicategoryReplacementUnit.app X) :=
  isCategoricalEquivalence_of_innerAnodyneExtensions
    (innerAnodyneExtensions_quasicategoryReplacementUnit X)

/-- A map of simplicial sets is a categorical equivalence exactly when the induced map of the
shared quasicategory replacements is one. -/
theorem isCategoricalEquivalence_iff_quasicategoryReplacement_map (f : X ⟶ Y) :
    IsCategoricalEquivalence f ↔ IsCategoricalEquivalence (quasicategoryReplacement.map f) := by
  have hX := isCategoricalEquivalence_quasicategoryReplacementUnit X
  have hY := isCategoricalEquivalence_quasicategoryReplacementUnit Y
  have naturality : f ≫ quasicategoryReplacementUnit.app Y =
      quasicategoryReplacementUnit.app X ≫ quasicategoryReplacement.map f :=
    quasicategoryReplacementUnit.naturality f
  constructor
  · intro hf
    apply hX.of_precomp
    rw [← naturality]
    exact hf.comp hY
  · intro hf
    apply hY.of_postcomp
    rw [naturality]
    exact hX.comp hf

end SimplicialMap

/-! ### `Δ¹ ⟶ Δ⁰` is not a categorical equivalence -/

/-- Every arrow of the homotopy category of `Δ[n]` goes up in the vertex order: an arrow from `a`
to `b` forces `a ≤ b` as vertices of `Δ[n]`. -/
theorem le_of_hom_homotopyCategory_stdSimplex {n : ℕ}
    {a b : (Δ[n] : SSet.{u}).HomotopyCategory} (φ : a ⟶ b) :
    SSet.HomotopyCategory.objEquiv a 0 ≤ SSet.HomotopyCategory.objEquiv b 0 := by
  induction φ using SSet.HomotopyCategory.hom_rec with
  | @homMk x y e => exact stdSimplex_le_of_edge e
  | comp _ _ hf hg => exact hf.trans hg

namespace SimplicialMap

/-- The inclusion `Δ⁰ ⟶ Δ¹` of the vertex `0` is not a categorical equivalence in the sense of
HTT Definition 1.1.5.14. In the homotopy category of `Δ¹` every arrow goes up in the vertex order
(`le_of_hom_homotopyCategory_stdSimplex`), so the vertex `1` is not isomorphic to `0` and lies
outside the essential image of the induced functor. -/
theorem not_isCategoricalEquivalence_stdSimplex_δ_one :
    ¬ IsCategoricalEquivalence (stdSimplex.{u}.δ (1 : Fin 2)) := by
  intro h
  have := h.isEquivalence_mapHomotopyCategory
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (mapHomotopyCategory (stdSimplex.{u}.δ (1 : Fin 2)))
    (SSet.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 1))
  induction a using SSet.HomotopyCategory.rec with
  | mk x =>
    obtain rfl : x = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact absurd (le_of_hom_homotopyCategory_stdSimplex e.inv) (by decide)

/-- **An illustration of HTT Remark 1.1.5.16, which prints no example.** `Δ¹ ⟶ Δ⁰` is not a
categorical equivalence in the sense of HTT Definition 1.1.5.14, although it is a weak homotopy
equivalence (`simplicialGeometricWeakEquivalences_stdSimplex`). Otherwise, by two-out-of-three,
so would be the inclusion of the vertex `0`, which composes with it to the identity of `Δ⁰`
(`not_isCategoricalEquivalence_stdSimplex_δ_one`). -/
theorem not_isCategoricalEquivalence_stdSimplex_one_toPoint :
    ¬ IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := fun h ↦
  not_isCategoricalEquivalence_stdSimplex_δ_one (h.of_postcomp (by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ _) (𝟙 _)]
    exact .id _))

end SimplicialMap

end HigherToposTheory
