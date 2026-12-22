module

public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter7.SheafLimits
public import HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.SpacesPointClasses

/-!
# Components of sections of pullbacks of sheaves

Let `s` be a pullback square of spaces with corners `x ⟶ a`, `x ⟶ b`, `a ⟶ c` and `b ⟶ c`. The map
`π₀(x) ⟶ π₀(a) ×_{π₀(c)} π₀(b)` is surjective. Pullbacks of sheaves of spaces are computed on
sections, so the same holds for the sections over any open subset. We apply this to the pullback
squares of a pullback functor `Shv(X)_{/G} ⟶ Shv(X)_{/H}` along a morphism `H ⟶ G`. For a morphism
`σ : a ⟶ b` over `G`, a component of the sections of `H ×_G b` whose image in the sections of `b`
comes from the sections of `a` comes from the sections of `H ×_G a`. If `b` is the cotensor of `a`
by a sphere and `σ` the constant section, this says that a sphere in the fibre of `a` over a section
of `G` is constant as soon as the corresponding sphere of `a` is. The intended application is the
hypercompleteness of `Shv(X)` for spaces of finite covering dimension, a special case of
[HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740).

## Main results

- `IsPullbackSquare.exists_π₀_spaces`: the statement for spaces.
- `IsPullbackSquare.exists_π₀_sheafSections`: the statement for sheaves of spaces.
- `SlicePullback.exists_π₀_sheafSections`: the statement for the pullback of a morphism.
- `SlicePullback.exists_π₀_sheafSections_object`: the statement for the pullback of an object.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- **Components of a pullback of spaces.** In a pullback square of spaces with sides
`a ⟵ x ⟶ b` and `a ⟶ c ⟵ b`, components of `a` and `b` with the same image in `c` come from a
component of `x`. -/
theorem IsPullbackSquare.exists_π₀_spaces {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}}
    (hs : IsPullbackSquare s) {x a b c : spaces.{u} _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hxa : SSet.yonedaEquiv.symm xa.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s)
    (hxb : SSet.yonedaEquiv.symm xb.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s)
    (hac : SSet.yonedaEquiv.symm ac.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s)
    (hbc : SSet.yonedaEquiv.symm bc.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s)
    (y : π₀ (spaces.vertexEquiv a).obj) (z : π₀ (spaces.vertexEquiv b).obj)
    (h : mapπ₀ (spacesHom ac).hom y = mapπ₀ (spacesHom bc).hom z) :
    ∃ m : π₀ (spaces.vertexEquiv x).obj,
      mapπ₀ (spacesHom xa).hom m = y ∧ mapπ₀ (spacesHom xb).hom m = z := by
  obtain ⟨y, rfl⟩ := π₀.mk_surjective y
  obtain ⟨z, rfl⟩ := π₀.mk_surjective z
  obtain ⟨ey, rfl⟩ := exists_edge_onePointSpace _ y
  obtain ⟨ez, rfl⟩ := exists_edge_onePointSpace _ z
  obtain ⟨e₁, he₁⟩ : ∃ e : Edge (spaces.ofKan onePointSpace) c, homMk e = homMk ey ≫ homMk ac :=
    exists_edge_of_homotopyCategory_hom (homMk ey ≫ homMk ac)
  obtain ⟨e₂, he₂⟩ : ∃ e : Edge (spaces.ofKan onePointSpace) c, homMk e = homMk ez ≫ homMk bc :=
    exists_edge_of_homotopyCategory_hom (homMk ez ≫ homMk bc)
  obtain ⟨χ, h₁, h₂⟩ := hs.exists_hom hxa hxb hac hbc (homMk ey) (homMk ez) (by
    rw [← he₁, ← he₂]
    exact homMk_eq_of_π₀_mk_eq e₁ e₂ ((π₀_mk_comp he₁ PUnit.unit).trans
      (h.trans (π₀_mk_comp he₂ PUnit.unit).symm)))
  obtain ⟨m, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
  exact ⟨π₀.mk ((spacesHom m).hom.app (op ⦋0⦌) PUnit.unit),
    (π₀_mk_comp h₁.symm PUnit.unit).symm, (π₀_mk_comp h₂.symm PUnit.unit).symm⟩

variable {X : Type (u + 1)} [TopologicalSpace X]

private theorem yonedaEquiv_symm_sheafValueMap
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G) (V : Opens X) :
    SSet.yonedaEquiv.symm (sheafValueMap f V).edge =
      SSet.yonedaEquiv.symm f.edge ≫ sheafEvaluation spaces.{u} V := by
  rw [SSet.yonedaEquiv_symm_comp]
  rfl

/-- **Components of sections of a pullback of sheaves.** In a pullback square of sheaves of spaces
with sides `A ⟵ E ⟶ B` and `A ⟶ D ⟵ B`, components of `A(V)` and `B(V)` with the same image in
`D(V)` come from a component of `E(V)`. -/
theorem IsPullbackSquare.exists_π₀_sheafSections
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (hs : IsPullbackSquare s) {E A B D : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {xa : Edge E A} {xb : Edge E B} {ac : Edge A D} {bc : Edge B D}
    (hxa : SSet.yonedaEquiv.symm xa.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s)
    (hxb : SSet.yonedaEquiv.symm xb.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s)
    (hac : SSet.yonedaEquiv.symm ac.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s)
    (hbc : SSet.yonedaEquiv.symm bc.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s) {V : Opens X}
    (y : π₀ (sheafSections A V)) (z : π₀ (sheafSections B V))
    (h : mapπ₀ (sheafSectionsMap ac V) y = mapπ₀ (sheafSectionsMap bc V) z) :
    ∃ m : π₀ (sheafSections E V),
      mapπ₀ (sheafSectionsMap xa V) m = y ∧ mapπ₀ (sheafSectionsMap xb V) m = z := by
  have hsV := (isPullbackSquare_sheavesOfSpace_iff admitsFiniteColimits_op_spaces s).1 hs V
  refine hsV.exists_π₀_spaces (xa := sheafValueMap xa V) (xb := sheafValueMap xb V)
    (ac := sheafValueMap ac V) (bc := sheafValueMap bc V) ?_ ?_ ?_ ?_ y z h
  · rw [yonedaEquiv_symm_sheafValueMap, hxa, Category.assoc]
  · rw [yonedaEquiv_symm_sheafValueMap, hxb, Category.assoc]
  · rw [yonedaEquiv_symm_sheafValueMap, hac, Category.assoc]
  · rw [yonedaEquiv_symm_sheafValueMap, hbc, Category.assoc]

/-- **Components of sections of the pullback of a morphism.** Let `x ↦ H ×_G x` be a pullback
functor on slices of `Shv(X)` and `σ : a ⟶ b` a morphism over `G`. If the image in `b(V)` of a
component `c` of `(H ×_G b)(V)` is the image of a component `y` of `a(V)`, then `c` and `y` are the
images of a component of `(H ×_G a)(V)`. -/
theorem SlicePullback.exists_π₀_sheafSections
    {p₀ p₁ : (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    {e : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (P : SlicePullback p₀ p₁ e) {a b : (simplicialOvercategory p₁) _⦋0⦌} (σ : Edge a b)
    {V : Opens X}
    (y : π₀ (sheafSections ((simplicialOvercategoryProjection p₁).app (op ⦋0⦌) a) V))
    (c : π₀ (sheafSections ((simplicialOvercategoryProjection p₀).app (op ⦋0⦌)
      (P.functor.app (op ⦋0⦌) b)) V))
    (h : mapπ₀ (sheafSectionsMap (σ.map (simplicialOvercategoryProjection p₁)) V) y =
      mapπ₀ (sheafSectionsMap (P.edge b) V) c) :
    ∃ y' : π₀ (sheafSections ((simplicialOvercategoryProjection p₀).app (op ⦋0⦌)
        (P.functor.app (op ⦋0⦌) a)) V),
      mapπ₀ (sheafSectionsMap (P.edge a) V) y' = y ∧
        mapπ₀ (sheafSectionsMap ((σ.map P.functor).map
          (simplicialOvercategoryProjection p₀)) V) y' = c :=
  (P.isPullbackSquare_morphismSquare (SSet.yonedaEquiv.symm σ.edge)).exists_π₀_sheafSections
    (P.yonedaEquiv_symm_edge_source σ) (P.yonedaEquiv_symm_map_functor σ)
    (P.yonedaEquiv_symm_map_projection σ) (P.yonedaEquiv_symm_edge_target σ) y c h

/-- **Components of sections of a pullback.** Let `x ↦ H ×_G x` be the pullback functor along
`h : H ⟶ G`. Components of `H(V)` and `x(V)` with the same image in `G(V)` come from a component of
`(H ×_G x)(V)`. For a final sheaf `H` this describes the fibre of `x ⟶ G` over a section of `G`. -/
theorem SlicePullback.exists_π₀_sheafSections_object
    {H G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {h : Edge H G}
    (P : SlicePullback (SSet.const H) (SSet.const G) (SSet.yonedaEquiv.symm h.edge))
    (x : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))) _⦋0⦌) {V : Opens X}
    (y : π₀ (sheafSections H V))
    (z : π₀ (sheafSections ((simplicialOvercategoryProjection (SSet.const G)).app (op ⦋0⦌) x) V))
    (hyz : mapπ₀ (sheafSectionsMap h V) y =
      mapπ₀ (sheafSectionsMap (overVertexEdgeStruct G x) V) z) :
    ∃ m : π₀ (sheafSections ((simplicialOvercategoryProjection (SSet.const H)).app (op ⦋0⦌)
        (P.functor.app (op ⦋0⦌) x)) V),
      mapπ₀ (sheafSectionsMap (overVertexEdgeStruct H (P.functor.app (op ⦋0⦌) x)) V) m = y ∧
        mapπ₀ (sheafSectionsMap (P.edge x) V) m = z :=
  (P.isPullbackSquare_objectSquare x).exists_π₀_sheafSections
    (P.yonedaEquiv_symm_overVertexEdgeStruct_functor x) (P.objectSquare_zero x).symm
    (P.objectSquare_one x).symm (P.yonedaEquiv_symm_overVertexEdgeStruct x) y z hyz

end

end HigherToposTheory
