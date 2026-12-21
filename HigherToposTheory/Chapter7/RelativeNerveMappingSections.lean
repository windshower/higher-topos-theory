module

public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
public import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
public import LeanFormalizations.Quasicategories.SectionSpaceLimits
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Mapping complexes of free diagrams and sections of the relative nerve

Let `C` be a small ordinary category, `X` a simplicial set over its nerve and `F` a
diagram of simplicial sets on `C`. The adjunction of
[HTT Remark 3.2.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214) identifies
maps from the free diagram on `X` to `F` with sections over `X` of the relative nerve
of `F`. We extend this bijection to an isomorphism of simplicial sets

`Map (leftAdjointFunctor.obj X) F ≅ sectionSpace (relativeNerveProjection F) X.hom`,

where the left side is the mapping complex used for the sheaf condition of HTT §7.1.3.
A simplex of the free diagram at `c` is a simplex of `X` with an arrow from its last
indexing vertex to `c`. A further parameter `K` is not involved in that arrow, so the free
diagram on `X × K` is the objectwise tensor of the free diagram on `X` with `K`.
Transposing with the parameters `Δ[n]` gives the isomorphism in degree `n`.

* `RelativeNerve.leftAdjointMappingSpaceIso` is the isomorphism.
* `RelativeNerve.leftAdjointMappingSpaceIso_vertex` identifies it with the adjunction on vertices.
* `RelativeNerve.leftAdjointMappingSpaceIso_precomp`, `..._restriction` and `..._postcomp`
  are the naturality statements in `X` and `F`.
* `RelativeNerve.simplicialGeometricWeakEquivalences_sectionSpaceRestriction_iff` compares
  the weak equivalence conditions for restriction of sections and for precomposition.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory SSet
open CartesianMonoidalCategory hiding lift
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

section MappingSpaces

variable {C : Type u} [Category.{v} C]

/-- Postcomposition with a map of diagrams on mapping complexes. -/
@[expose] def simplicialPresheafMappingPostcomp (P : C ⥤ SSet.{u}) {F G : C ⥤ SSet.{u}}
    (η : F ⟶ G) : simplicialPresheafMappingSpace P F ⟶ simplicialPresheafMappingSpace P G where
  app _ := TypeCat.ofHom (fun α ↦ α ≫ η)
  naturality _ _ a := by
    apply ConcreteCategory.hom_ext
    intro α
    exact Category.assoc (presheafTensorMapRight P (stdSimplex.map a.unop)) α η

/-- Projection of the objectwise tensor onto the diagram. -/
@[expose] def presheafTensorFst (P : C ⥤ SSet.{u}) (K : SSet.{u}) : presheafTensor P K ⟶ P where
  app c := fst (P.obj c) K
  naturality _ _ f := whiskerRight_fst (P.map f) K

/-- The inclusion of a diagram in its tensor with the point. -/
private def presheafTensorPoint (P : C ⥤ SSet.{u}) : P ⟶ presheafTensor P (Δ[0] : SSet.{u}) where
  app c := CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  naturality c d f := by
    apply CartesianMonoidalCategory.hom_ext
    · change (P.map f ≫ CartesianMonoidalCategory.lift _ _) ≫ fst _ _ =
        (CartesianMonoidalCategory.lift _ _ ≫ P.map f ▷ _) ≫ fst _ _
      rw [Category.assoc, Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc,
        Category.id_comp, Category.comp_id]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The vertices of the mapping complex are the maps of diagrams. A map `φ` gives the
vertex which first projects away the factor `Δ[0]`. -/
def simplicialPresheafMappingVertexEquiv (P F : C ⥤ SSet.{u}) :
    (P ⟶ F) ≃ (simplicialPresheafMappingSpace P F) _⦋0⦌ where
  toFun φ := presheafTensorFst P Δ[0] ≫ φ
  invFun α := presheafTensorPoint P ≫ α
  left_inv φ := by
    apply NatTrans.ext
    funext c
    change CartesianMonoidalCategory.lift _ _ ≫ fst _ _ ≫ φ.app c = φ.app c
    rw [lift_fst_assoc, Category.id_comp]
  right_inv α := by
    have h : presheafTensorFst P (Δ[0] : SSet.{u}) ≫ presheafTensorPoint P = 𝟙 _ := by
      apply NatTrans.ext
      funext c
      change fst (P.obj c) Δ[0] ≫ CartesianMonoidalCategory.lift _ _ = 𝟙 (P.obj c ⊗ Δ[0])
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact (congrArg (· ≫ α) h).trans (Category.id_comp (X := presheafTensor P Δ[0]) α)

/-- The vertex of a map of diagrams, written as a map out of the tensor with `Δ[0]`. -/
theorem simplicialPresheafMappingVertexEquiv_apply (P F : C ⥤ SSet.{u}) (φ : P ⟶ F) :
    simplicialPresheafMappingVertexEquiv P F φ = presheafTensorFst P Δ[0] ≫ φ := by
  rfl

end MappingSpaces

namespace RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- The product of an object of the slice with a parameter `K`, lying over the
ordinary nerve through its first factor. -/
@[expose] def overTensor (X : Over (nerve C)) (K : SSet.{u}) : Over (nerve C) :=
  Over.mk (fst X.left K ≫ X.hom)

/-- Change of the parameter in `overTensor`. -/
@[expose] def overTensorMapRight (X : Over (nerve C)) {K L : SSet.{u}} (k : K ⟶ L) :
    overTensor X K ⟶ overTensor X L :=
  Over.homMk (X.left ◁ k) (by
    change X.left ◁ k ≫ fst X.left L ≫ X.hom = fst X.left K ≫ X.hom
    rw [whiskerLeft_fst_assoc])

/-- Change of the slice object in `overTensor`. -/
@[expose] def overTensorMapLeft {X Y : Over (nerve C)} (f : X ⟶ Y) (K : SSet.{u}) :
    overTensor X K ⟶ overTensor Y K :=
  Over.homMk (f.left ▷ K) (by
    change f.left ▷ K ≫ fst Y.left K ≫ Y.hom = fst X.left K ≫ X.hom
    rw [whiskerRight_fst_assoc, Over.w])

/-- The free diagram on `X × K` is the free diagram on `X` tensored objectwise with `K`.
The base chain and the arrow out of its last vertex belong to the first factor, so
the isomorphism only regroups the coordinates of a simplex. -/
@[expose] def leftAdjointTensorIso (X : Over (nerve C)) (K : SSet.{u}) :
    leftAdjointFunctor.obj (overTensor X K) ≅ presheafTensor (leftAdjointFunctor.obj X) K where
  hom :=
    { app c :=
        { app d := ↾fun s : LeftAdjointSimplex (overTensor X K) c d ↦
            ((⟨s.simplex.1, s.base, s.over, s.hom⟩ : LeftAdjointSimplex X c d), s.simplex.2)
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  inv :=
    { app c :=
        { app d := ↾fun s : LeftAdjointSimplex X c d × K.obj d ↦
            (⟨(s.1.simplex, s.2), s.1.base, s.1.over, s.1.hom⟩ :
              LeftAdjointSimplex (overTensor X K) c d)
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `leftAdjointTensorIso` is natural in the parameter. -/
theorem leftAdjointTensorIso_hom_naturality_right (X : Over (nerve C)) {K L : SSet.{u}}
    (k : K ⟶ L) :
    leftAdjointFunctor.map (overTensorMapRight X k) ≫ (leftAdjointTensorIso X L).hom =
      (leftAdjointTensorIso X K).hom ≫ presheafTensorMapRight (leftAdjointFunctor.obj X) k :=
  rfl

/-- `leftAdjointTensorIso` is natural in the object over the ordinary nerve. -/
theorem leftAdjointTensorIso_hom_naturality_left {X Y : Over (nerve C)} (f : X ⟶ Y)
    (K : SSet.{u}) :
    leftAdjointFunctor.map (overTensorMapLeft f K) ≫ (leftAdjointTensorIso Y K).hom =
      (leftAdjointTensorIso X K).hom ≫ presheafTensorMapLeft (leftAdjointFunctor.map f) K :=
  rfl

/-- Maps into the section space are maps over the base out of `X × K`. -/
private def sectionSpaceOverHomEquiv (X : Over (nerve C)) (F : C ⥤ SSet.{u}) (K : SSet.{u}) :
    (K ⟶ sectionSpace (relativeNerveProjection F) X.hom) ≃
      (overTensor X K ⟶ relativeNerveFunctor.obj F) :=
  (sectionSpaceHomEquiv _ _ K).trans
    { toFun a := Over.homMk a.1 a.2
      invFun a := ⟨a.left, Over.w a⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Maps of diagrams out of the tensor with `K` are the same as `K`-indexed families of
sections of the relative nerve. This holds for every simplicial set `K`. -/
def tensorHomEquivSections (X : Over (nerve C)) (F : C ⥤ SSet.{u}) (K : SSet.{u}) :
    (presheafTensor (leftAdjointFunctor.obj X) K ⟶ F) ≃
      (K ⟶ sectionSpace (relativeNerveProjection F) X.hom) :=
  ((leftAdjointTensorIso X K).symm.homCongr (Iso.refl F)).trans
    ((adjunction.homEquiv (overTensor X K) F).trans (sectionSpaceOverHomEquiv X F K).symm)

/-- The family of sections attached to a map out of the tensor is the transpose of that map
under the adjunction, read on `X × K`. -/
theorem sectionSpaceHomEquiv_tensorHomEquivSections (X : Over (nerve C)) (F : C ⥤ SSet.{u})
    (K : SSet.{u}) (α : presheafTensor (leftAdjointFunctor.obj X) K ⟶ F) :
    (sectionSpaceHomEquiv (relativeNerveProjection F) X.hom K
        (tensorHomEquivSections X F K α)).val =
      (adjunction.homEquiv (overTensor X K) F ((leftAdjointTensorIso X K).hom ≫ α)).left := by
  have h : (leftAdjointTensorIso X K).symm.homCongr (Iso.refl F) α =
      (leftAdjointTensorIso X K).hom ≫ α := by
    rw [Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Iso.symm_inv]
  rw [tensorHomEquivSections, Equiv.trans_apply, h, Equiv.trans_apply]
  change ((sectionSpaceOverHomEquiv X F K) ((sectionSpaceOverHomEquiv X F K).symm _)).left = _
  rw [Equiv.apply_symm_apply]

private theorem sections_ext {X : Over (nerve C)} {F : C ⥤ SSet.{u}} {K : SSet.{u}}
    {s t : K ⟶ sectionSpace (relativeNerveProjection F) X.hom}
    (h : (sectionSpaceHomEquiv _ _ K s).val = (sectionSpaceHomEquiv _ _ K t).val) : s = t :=
  (sectionSpaceHomEquiv _ _ K).injective (Subtype.ext h)

/-- The comparison of families is natural in the parameter. -/
theorem tensorHomEquivSections_parameter (X : Over (nerve C)) (F : C ⥤ SSet.{u}) {K L : SSet.{u}}
    (k : K ⟶ L) (α : presheafTensor (leftAdjointFunctor.obj X) L ⟶ F) :
    tensorHomEquivSections X F K (presheafTensorMapRight (leftAdjointFunctor.obj X) k ≫ α) =
      k ≫ tensorHomEquivSections X F L α := by
  apply sections_ext
  rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_tensorHomEquivSections,
    sectionSpaceHomEquiv_tensorHomEquivSections, ← Category.assoc,
    ← leftAdjointTensorIso_hom_naturality_right, Category.assoc,
    adjunction.homEquiv_naturality_left]
  rfl

/-- The comparison of families is natural in the object over the ordinary nerve. -/
theorem tensorHomEquivSections_precomp {X Y : Over (nerve C)} (f : X ⟶ Y) (F : C ⥤ SSet.{u})
    (K : SSet.{u}) (α : presheafTensor (leftAdjointFunctor.obj Y) K ⟶ F) :
    tensorHomEquivSections X F K (presheafTensorMapLeft (leftAdjointFunctor.map f) K ≫ α) =
      tensorHomEquivSections Y F K α ≫
        (sectionSpaceFunctor (relativeNerveProjection F)).map f.op := by
  apply sections_ext
  refine Eq.trans ?_ (sectionSpaceHomEquiv_comp_map (relativeNerveProjection F) f _).symm
  rw [sectionSpaceHomEquiv_tensorHomEquivSections, sectionSpaceHomEquiv_tensorHomEquivSections]
  erw [← Category.assoc, ← leftAdjointTensorIso_hom_naturality_left, Category.assoc,
    adjunction.homEquiv_naturality_left]
  rfl

/-- The comparison of families is natural in the diagram. -/
theorem tensorHomEquivSections_postcomp (X : Over (nerve C)) {F G : C ⥤ SSet.{u}} (η : F ⟶ G)
    (K : SSet.{u}) (α : presheafTensor (leftAdjointFunctor.obj X) K ⟶ F) :
    tensorHomEquivSections X G K (α ≫ η) =
      tensorHomEquivSections X F K α ≫
        sectionSpacePostcompose _ _ (relativeNerveMap η) (relativeNerveMap_projection η) X.hom := by
  apply sections_ext
  rw [sectionSpaceHomEquiv_comp_postcompose, sectionSpaceHomEquiv_tensorHomEquivSections,
    sectionSpaceHomEquiv_tensorHomEquivSections, ← Category.assoc,
    adjunction.homEquiv_naturality_right]
  rfl

/-- The mapping complex out of the free diagram on `X` is the space of sections over `X`
of the relative nerve. An `n`-simplex is a map of diagrams out of the tensor with `Δ[n]`. -/
def leftAdjointMappingSpaceIso (X : Over (nerve C)) (F : C ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace (leftAdjointFunctor.obj X) F ≅
      sectionSpace (relativeNerveProjection F) X.hom :=
  NatIso.ofComponents
    (fun n ↦ ((tensorHomEquivSections X F (stdSimplex.obj n.unop)).trans SSet.yonedaEquiv).toIso)
    (fun {m n} a ↦ by
      apply ConcreteCategory.hom_ext
      intro α
      exact (congrArg SSet.yonedaEquiv
        (tensorHomEquivSections_parameter X F (stdSimplex.map a.unop) α)).trans
          (SSet.yonedaEquiv_naturality a.unop _).symm)

/-- On `n`-simplices the comparison is `tensorHomEquivSections` with parameter `Δ[n]`. -/
theorem yonedaEquiv_symm_leftAdjointMappingSpaceIso_hom (X : Over (nerve C)) (F : C ⥤ SSet.{u})
    (n : SimplexCategoryᵒᵖ)
    (α : (simplicialPresheafMappingSpace (leftAdjointFunctor.obj X) F).obj n) :
    SSet.yonedaEquiv.symm ((leftAdjointMappingSpaceIso X F).hom.app n α) =
      tensorHomEquivSections X F (stdSimplex.obj n.unop) α :=
  Equiv.symm_apply_apply _ _

/-- Naturality in `X`: precomposition with the map of free diagrams corresponds to
restriction of sections. -/
theorem leftAdjointMappingSpaceIso_precomp {X Y : Over (nerve C)} (f : X ⟶ Y) (F : C ⥤ SSet.{u}) :
    simplicialPresheafMappingPrecomp F (leftAdjointFunctor.map f) ≫
        (leftAdjointMappingSpaceIso X F).hom =
      (leftAdjointMappingSpaceIso Y F).hom ≫
        (sectionSpaceFunctor (relativeNerveProjection F)).map f.op := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro α
  exact (congrArg SSet.yonedaEquiv (tensorHomEquivSections_precomp f F _ α)).trans
    (SSet.yonedaEquiv_comp _ _)

/-- Naturality in `X`, for the restriction map of section spaces along `i`. -/
theorem leftAdjointMappingSpaceIso_restriction {A B : SSet.{u}} (i : A ⟶ B) (g : B ⟶ nerve C)
    (F : C ⥤ SSet.{u}) :
    simplicialPresheafMappingPrecomp F
        (leftAdjointFunctor.map (Over.homMk i : Over.mk (i ≫ g) ⟶ Over.mk g)) ≫
        (leftAdjointMappingSpaceIso (Over.mk (i ≫ g)) F).hom =
      (leftAdjointMappingSpaceIso (Over.mk g) F).hom ≫
        sectionSpaceRestriction i (relativeNerveProjection F) g :=
  leftAdjointMappingSpaceIso_precomp _ F

/-- Naturality in `F`: postcomposition with a map of diagrams corresponds to postcomposition of
sections with the map of relative nerves. -/
theorem leftAdjointMappingSpaceIso_postcomp (X : Over (nerve C)) {F G : C ⥤ SSet.{u}} (η : F ⟶ G) :
    simplicialPresheafMappingPostcomp (leftAdjointFunctor.obj X) η ≫
        (leftAdjointMappingSpaceIso X G).hom =
      (leftAdjointMappingSpaceIso X F).hom ≫
        sectionSpacePostcompose _ _ (relativeNerveMap η) (relativeNerveMap_projection η) X.hom := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro α
  exact (congrArg SSet.yonedaEquiv (tensorHomEquivSections_postcomp X η _ α)).trans
    (SSet.yonedaEquiv_comp _ _)

private theorem sectionSpace_fst_of_constantFamily {B E S : SSet.{u}} (p : E ⟶ S) (g : B ⟶ S)
    (s : (sectionSpace p g) _⦋0⦌) (m : B ⟶ E)
    (h : (sectionSpaceHomEquiv p g Δ[0] (SSet.yonedaEquiv.symm s)).val = fst B Δ[0] ≫ m) :
    (pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g)).app (op ⦋0⦌) s =
      functionSpaceVertexEquiv B E m := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply MonoidalClosed.uncurry_injective
  refine h.trans ?_
  rw [← uncurry_functionSpaceDiagramPoint]
  congr 1

/-- On vertices the comparison is the adjunction. The vertex of a map of diagrams `φ` goes to
the section of the relative nerve given by the transpose of `φ`, regarded as a vertex of the
function space. -/
theorem leftAdjointMappingSpaceIso_vertex (X : Over (nerve C)) (F : C ⥤ SSet.{u})
    (φ : leftAdjointFunctor.obj X ⟶ F) :
    (pullback.fst ((ihom X.left).map (relativeNerveProjection F))
        (functionSpaceDiagramPoint X.hom)).app (op ⦋0⦌)
      ((leftAdjointMappingSpaceIso X F).hom.app (op ⦋0⦌)
        (simplicialPresheafMappingVertexEquiv _ F φ)) =
      functionSpaceVertexEquiv X.left (relativeNerve F) (adjunction.homEquiv X F φ).left := by
  apply sectionSpace_fst_of_constantFamily
  rw [yonedaEquiv_symm_leftAdjointMappingSpaceIso_hom]
  refine (sectionSpaceHomEquiv_tensorHomEquivSections X F _ _).trans ?_
  let q : overTensor X Δ[0] ⟶ X := Over.homMk (fst X.left Δ[0]) rfl
  exact congrArg CommaMorphism.left (adjunction.homEquiv_naturality_left q φ)

/-- Restriction of sections along a map over the ordinary nerve is a weak equivalence
exactly when precomposition with the map of free diagrams is one. -/
theorem simplicialGeometricWeakEquivalences_sectionSpaceFunctor_map_iff {X Y : Over (nerve C)}
    (f : X ⟶ Y) (F : C ⥤ SSet.{u}) :
    simplicialGeometricWeakEquivalences
        ((sectionSpaceFunctor (relativeNerveProjection F)).map f.op) ↔
      simplicialGeometricWeakEquivalences
        (simplicialPresheafMappingPrecomp F (leftAdjointFunctor.map f)) :=
  (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (leftAdjointMappingSpaceIso Y F) (leftAdjointMappingSpaceIso X F)
      (leftAdjointMappingSpaceIso_precomp f F).symm)).symm

/-- The same criterion for the restriction map of section spaces along `i`. -/
theorem simplicialGeometricWeakEquivalences_sectionSpaceRestriction_iff {A B : SSet.{u}}
    (i : A ⟶ B) (g : B ⟶ nerve C) (F : C ⥤ SSet.{u}) :
    simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction i (relativeNerveProjection F) g) ↔
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F
        (leftAdjointFunctor.map (Over.homMk i : Over.mk (i ≫ g) ⟶ Over.mk g))) :=
  (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (leftAdjointMappingSpaceIso (Over.mk g) F)
      (leftAdjointMappingSpaceIso (Over.mk (i ≫ g)) F)
      (leftAdjointMappingSpaceIso_restriction i g F).symm)).symm

end RelativeNerve

end

end HigherToposTheory
