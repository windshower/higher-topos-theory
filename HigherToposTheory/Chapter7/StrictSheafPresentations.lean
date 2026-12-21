module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter5.StrictKanRectification
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Every sheaf of spaces is given by a strict simplicial sheaf

Let `B` be a small poset. A diagram `N(Bᵒᵖ) ⟶ spaces` is a homotopy coherent presheaf of spaces on
`B`. We show that it is equivalent, in the infinity-category of diagrams, to the diagram of a
presheaf of Kan complexes `G : Bᵒᵖ ⥤ SSet`, that is, of a strict functor. This is
`exists_strictKanDiagramNerve_areHomotopic` for the category `Bᵒᵖ`, in the indexing by an isomorphic
poset in the next universe which `StrictSheavesOfSpace` uses for sheaves. For the poset of open
subsets of a space it follows that every object of `Shv(X)` is equivalent to the object given by a
strict simplicial sheaf. So a statement about objects of `Shv(X)` which is invariant under
equivalence only has to be proved for strict simplicial sheaves.

* `exists_strictPresheafDiagram_areHomotopic`: every diagram on `Pᵒᵖ` is equivalent to the diagram
  of a presheaf of Kan complexes on `B`, for an order isomorphism `P ≃o B`.
* `isSheaf_iff_of_areHomotopic`: being a sheaf is invariant under equivalence of diagrams.
* `exists_strictSheaf_iso`: every object of `Shv(X)` is equivalent to the object given by a presheaf
  of Kan complexes on `X`. By `isSimplicialPresheafSheaf_iff_isSheaf` this presheaf is a strict
  simplicial sheaf.
* `exists_strictSheaf_edges`: the same statement with mutually inverse edges of `Shv(X)`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Diagrams of spaces on a small poset are strict up to equivalence.** Let `P` be a poset in the
next universe which is isomorphic to a small poset `B`. Every diagram `N(Pᵒᵖ) ⟶ spaces` is
equivalent, as an object of the infinity-category of such diagrams, to the diagram of a presheaf of
Kan complexes on `B`. -/
theorem exists_strictPresheafDiagram_areHomotopic {P : Type (u + 1)} [PartialOrder P] {B : Type u}
    [PartialOrder B] (φ : P ≃o B) (F : nerve Pᵒᵖ ⟶ spaces.{u}) :
    ∃ (G : Bᵒᵖ ⥤ SSet.{u}) (hG : ∀ V, (G.obj V).KanComplex),
      AreHomotopic F (strictPresheafDiagram φ G hG) := by
  obtain ⟨G, hG, h⟩ := exists_strictKanDiagramNerve_areHomotopic ((nerveOpLiftIso φ).inv ≫ F)
  refine ⟨G, hG, ?_⟩
  have h' := h.comp_left (nerveOpLiftIso φ).hom
  rwa [Iso.hom_inv_id_assoc] at h'

/-- Equivalent diagrams on the open subsets of a space are sheaves at the same time. -/
theorem isSheaf_iff_of_areHomotopic {X : Type u} [TopologicalSpace X] {C : SSet.{u}}
    [C.Quasicategory] {F G : nerve (Opens X)ᵒᵖ ⟶ C} (h : AreHomotopic F G) :
    IsSheaf F ↔ IsSheaf G :=
  forall₃_congr fun _ _ _ ↦ isLimitDiagram_iff_of_areHomotopic (h.comp_left _)

section Sheaves

variable {X : Type u} [TopologicalSpace X]

/-- **Every sheaf of spaces is given by a strict simplicial sheaf.** Let `F` be an object of
`Shv(X)`, formed on the universe lift of `X`. There is a presheaf `G` of Kan complexes on `X` whose
diagram is a sheaf and gives an object of `Shv(X)` equivalent to `F`. -/
theorem exists_strictSheaf_iso
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ (G : (Opens X)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ V, (G.obj V).KanComplex)
      (hs : IsSheaf (strictPresheafDiagramOfSpace G hG)),
      Nonempty (HomotopyCategory.mk F ≅ HomotopyCategory.mk (sheafOfDiagram _ hs)) := by
  obtain ⟨G, hG, h⟩ := exists_strictPresheafDiagram_areHomotopic
    (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr (sheafDiagram F)
  have hs := (isSheaf_iff_of_areHomotopic h).1 (isSheaf_sheafDiagram F)
  let : ((ihom (nerve (Opens (ULift.{u + 1} X))ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ spaces.{u}
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, sheafDiagram,
    Equiv.apply_symm_apply] at h
  exact ⟨G, hG, hs, h.elim fun i ↦ fullSubcategory_homotopyIso _ i⟩

/-- **Every sheaf of spaces is given by a strict simplicial sheaf**, in terms of morphisms. The
equivalence of `exists_strictSheaf_iso` is given by morphisms `e` and `e'` of `Shv(X)` which are
mutually inverse in its homotopy category. -/
theorem exists_strictSheaf_edges
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ (G : (Opens X)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ V, (G.obj V).KanComplex)
      (hs : IsSheaf (strictPresheafDiagramOfSpace G hG))
      (e : Edge F (sheafOfDiagram _ hs)) (e' : Edge (sheafOfDiagram _ hs) F),
      HomotopyCategory.homMk e ≫ HomotopyCategory.homMk e' = 𝟙 _ ∧
        HomotopyCategory.homMk e' ≫ HomotopyCategory.homMk e = 𝟙 _ := by
  obtain ⟨G, hG, hs, ⟨i⟩⟩ := exists_strictSheaf_iso F
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  obtain ⟨e', he'⟩ := exists_edge_of_homotopyCategory_hom i.inv
  exact ⟨G, hG, hs, e, e', (congrArg₂ (· ≫ ·) he he').trans i.hom_inv_id,
    (congrArg₂ (· ≫ ·) he' he).trans i.inv_hom_id⟩

end Sheaves

end HigherToposTheory
