module

public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter7.LocalBoundaryFillers
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups

/-!
# Local surjectivity on components of sections

Let `F` and `G` be sheaves of spaces on a topological space `X`. We show that some morphisms of
sheaves are surjective on path components of sections locally on `X`:

- `IsEffectiveEpimorphism.exists_restriction_mem_range`: if `f : F ⟶ G` is an effective epimorphism,
  then every component of `G(V)` comes from `F` on a neighborhood of each point of `V`.
- `HasTrivialHomotopyGroup.exists_restriction_mem_range_constantSpheres`: let `v` be an object of
  the slice `Shv(X)_{/G}` whose `j`-th homotopy group (
  [HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676)) is trivial,
  and let `A` be the source of its cotensor by `∂Δ[j + 1]` in this slice. Then every component of
  `A(V)` is locally a constant sphere.
- `IsNConnective.exists_restriction_mem_range` and
  `IsNConnective.exists_restriction_mem_range_constantSpheres`: both statements for an
  `n`-connective morphism `F ⟶ G`, the second one in all degrees `j < n`. The case `n = ⊤` is
  allowed.

Both follow from a criterion, `exists_restriction_mem_range_of_injective_comp`. Let `g : P ⟶ Q` be a
morphism of sheaves and `x` a point. Suppose that composition with `g` is injective on classes of
morphisms from `Q` to the skyscraper sheaf at `x` whose values are the truth values. Then `g` is
surjective on components near `x`. Indeed, a morphism to this skyscraper sheaf is a compatible
family of predicates on the components of `Q(V)` for `x ∈ V`. The predicate "the component comes
from `P` near `x`" and the predicate "true" agree on the image of `P`, hence everywhere. The
injectivity is proved in `HigherToposTheory.Chapter6.MapsToDiscreteObjects`.

`IsConstantConeMorphism.conePointClass_apexEdge` describes the constant spheres in the
quasicategory of spaces: the point given by `p` corresponds to the class of the constant map at `p`.
Together with `IsConstantConeMorphism.comp` this computes them after evaluation on open subsets.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- **Local surjectivity is tested on a skyscraper sheaf.** Let `g : P ⟶ Q` be a morphism of sheaves
of spaces and let `x` be a point of `X`. If two morphisms from `Q` to the skyscraper sheaf of truth
values at `x` are equal in the homotopy category whenever their composites with `g` are, then every
component of the sections of `Q` over a neighborhood `V` of `x` comes from `P` on a smaller
neighborhood of `x`. -/
theorem exists_restriction_mem_range_of_injective_comp
    {P Q : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (g : Edge P Q) {x : X}
    (h : Function.Injective fun φ : HomotopyCategory.mk Q ⟶
      HomotopyCategory.mk (skyscraperSheaf x (ULift.{u} Prop)) ↦ homMk g ≫ φ)
    {V : Opens X} (hx : x ∈ V) (c : π₀ (sheafSections Q V)) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction Q hWV) c ∈ Set.range (mapπ₀ (sheafSectionsMap g W)) := by
  let R (V : Opens X) (c : π₀ (sheafSections Q V)) : Prop := ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
    mapπ₀ (sheafSectionsRestriction Q hWV) c ∈ Set.range (mapπ₀ (sheafSectionsMap g W))
  have hR ⦃V U : Opens X⦄ (hVU : V ≤ U) (hx : x ∈ V) (c : π₀ (sheafSections Q U)) :
      R V (mapπ₀ (sheafSectionsRestriction Q hVU) c) ↔ R U c := by
    constructor
    · rintro ⟨W, hWV, hxW, hW⟩
      rw [mapπ₀_sheafSectionsRestriction_comp] at hW
      exact ⟨W, _, hxW, hW⟩
    · rintro ⟨W, hWU, hxW, d, hd⟩
      refine ⟨W ⊓ V, inf_le_right, ⟨hxW, hx⟩,
        mapπ₀ (sheafSectionsRestriction P inf_le_left) d, ?_⟩
      rw [mapπ₀_sheafSectionsMap_restriction, hd, mapπ₀_sheafSectionsRestriction_comp,
        mapπ₀_sheafSectionsRestriction_comp]
  -- The two maps to the skyscraper sheaf.
  obtain ⟨φ, hφ⟩ := exists_edge_skyscraperSheaf Q x (ULift.{u} Prop) (fun V _ c ↦ ⟨R V c⟩)
    fun V U hVU hx c ↦ congrArg ULift.up (propext (hR hVU hx c))
  obtain ⟨ψ, hψ⟩ := exists_edge_skyscraperSheaf Q x (ULift.{u} Prop) (fun _ _ _ ↦ ⟨True⟩)
    fun _ _ _ _ _ ↦ rfl
  have hcomp : homMk g ≫ homMk φ = homMk g ≫ homMk ψ := by
    obtain ⟨φ', hφ'⟩ : ∃ e : Edge P (skyscraperSheaf x (ULift.{u} Prop)),
      homMk e = homMk g ≫ homMk φ := exists_edge_of_homotopyCategory_hom
        (x := HomotopyCategory.mk P) (y := HomotopyCategory.mk (skyscraperSheaf x _)) _
    obtain ⟨ψ', hψ'⟩ : ∃ e : Edge P (skyscraperSheaf x (ULift.{u} Prop)),
      homMk e = homMk g ≫ homMk ψ := exists_edge_of_homotopyCategory_hom
        (x := HomotopyCategory.mk P) (y := HomotopyCategory.mk (skyscraperSheaf x _)) _
    rw [← hφ', ← hψ', homMk_eq_iff_skyscraperSheaf]
    refine fun W hxW ↦ funext fun d ↦ ?_
    rw [← mapπ₀_sheafSectionsMap_comp hφ'.symm, ← mapπ₀_sheafSectionsMap_comp hψ'.symm]
    apply (skyscraperSectionsEquiv x (ULift.{u} Prop) W).injective
    refine funext fun hW ↦ (hφ W hW.down _).trans (Eq.trans ?_ (hψ W hW.down _).symm)
    refine congrArg ULift.up (eq_true ⟨W, le_refl W, hW.down, d, ?_⟩)
    rw [mapπ₀_sheafSectionsRestriction_refl]
  have hV := congrFun (homMk_eq_iff_skyscraperSheaf.1 (h hcomp) V hx) c
  have hc := (hφ V hx c).symm.trans ((congrArg (fun d ↦ skyscraperSectionsEquiv x _ V d ⟨hx⟩)
    hV).trans (hψ V hx c))
  exact of_eq_true (congrArg ULift.down hc)

/-- **Effective epimorphisms are locally surjective on components.** Let `f : F ⟶ G` be an effective
epimorphism of sheaves of spaces. Every path component of `G(V)` is, on a neighborhood `W` of any
point of `V`, the image of a path component of `F(W)`. If `G` is final, this implies
`IsEffectiveEpimorphism.exists_nonempty_sheafSections_of_isFinal`, because the sections of a final
sheaf over `X` have a component. -/
theorem IsEffectiveEpimorphism.exists_restriction_mem_range
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsEffectiveEpimorphism f) {V : Opens X} {x : X} (hx : x ∈ V)
    (c : π₀ (sheafSections G V)) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction G hWV) c ∈ Set.range (mapπ₀ (sheafSectionsMap f W)) :=
  exists_restriction_mem_range_of_injective_comp f
    (hf.injective_homMk_comp (isTruncatedObject_skyscraperSheaf x _)) hx c

/-! ### Constant spheres of spaces -/

section Spaces

open LeanFormalizations.Quasicategories (simplicialJoinStdIso)

variable {K : SSet.{u}} {S : SSet.{u + 1}} (i : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ S)

/-- **Constant spheres of spaces.** Let `κ` be a morphism from the constant cone at the space `y` to
a cone `q` on the constant diagram at `y`, indexed by the universe lift of `K`. The edge between the
cone points sends a point `p` of `y` to a point of the cone point of `q` whose class of maps `K ⟶ y`
is that of the constant map at `p`. -/
theorem IsConstantConeMorphism.conePointClass_apexEdge {y : spaces.{u} _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) S ⟶ spaces.{u}}
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) S ⟶ spaces.{u}} (h : IsConstantConeMorphism y q κ)
    (ha : simplicialLeftConePoint.app S ≫ q =
      SSet.const (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)))
    (hy : simplicialLeftConeDiagram.app S ≫ q = SSet.const y)
    (p : (spaces.vertexEquiv y).obj _⦋0⦌) :
    conePointClass i q ha hy (π₀.mk ((spacesHom h.apexEdge).hom.app _ p)) =
      simplicialMapClass (SSet.const p) := by
  let κ' := simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 S) ≫ κ
  have hl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ 1 := joinPoints_src
  have hr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ 0 := joinPoints_tgt
  have h₀ : coneEdgeι₀ S ≫ κ' = SSet.const y := by
    have h' : simplicialJoinBifunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 S) ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 S) =
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 S) := by
      rw [← Functor.map_comp, prod_comp, Category.comp_id, hl]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ κ) h').trans h.source)
  have h₁ : coneEdgeι₁ S ≫ κ' = q := by
    have h' : simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 S) ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 S) =
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 S) := by
      rw [← Functor.map_comp, prod_comp, Category.comp_id, hr]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ κ) h').trans h.target)
  have hα : coneEdgeApex S ≫ κ' = SSet.yonedaEquiv.symm h.apexEdge.edge := by
    refine Eq.trans ?_ h.yonedaEquiv_symm_apexEdge_edge.symm
    simp only [κ', coneEdgeApex, Category.assoc]
    rw [← Category.assoc (simplicialJoinInl _ S), simplicialJoinInl_naturality, Category.assoc,
      Iso.inv_hom_id_assoc]
  rw [← mapπ₀_mk]
  exact (conePointClass_coneEdge i (SSet.comp_const _ _) (SSet.comp_const _ _) ha hy κ' h₀ h₁
    h.apexEdge hα (π₀.mk p)).trans (conePointClass_const i _ _ p)

end Spaces

/-! ### Constant spheres of sheaves -/

section Spheres

variable {G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {j : ℕ}
  {v : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))) _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
    simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))}
  {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
    simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))}

/-- **Sections of the sphere cotensor are locally constant spheres.** Let `v` be an object of the
slice over a sheaf `G` whose homotopy group in degree `j` is trivial. Let `q` be a limit cone for
the cotensor of `v` by `∂Δ[j + 1]` in the slice, let `A` be the source of its cone point, and let
`κ` be any morphism from the constant cone at `v` to `q`. Then every component of `A(V)` is, near
each point of `V`, the image of a component of the source of `v` under the constant spheres given by
`κ`. Such `q` and `κ` exist by `HasTrivialHomotopyGroup.exists_isConstantConeMorphism`. -/
theorem HasTrivialHomotopyGroup.exists_restriction_mem_range_constantSpheres
    (hv : HasTrivialHomotopyGroup v j) (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    (hlim : IsLimitDiagram q) (hκ : IsConstantConeMorphism v q κ) {V : Opens X} {x : X}
    (hx : x ∈ V) (c : π₀ (sheafSections ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) V)) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ mapπ₀ (sheafSectionsRestriction _ hWV) c ∈
      Set.range (mapπ₀ (sheafSectionsMap
        (hκ.apexEdge.map (simplicialOvercategoryProjection _)) W)) :=
  exists_restriction_mem_range_of_injective_comp _
    (hv.injective_constantSpheres_comp isCartesianFibration_arrowTarget_sheavesOfSpace_spaces
      isFinal_openSubterminal_top hq hlim hκ (isTruncatedObject_skyscraperSheaf x _)) hx c

end Spheres

/-! ### Connective morphisms -/

section Connective

/-- Local surjectivity does not depend on the name of the source. -/
private theorem exists_restriction_mem_range_ofEq
    {P P' Q : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (hP : P = P') (s : Edge P Q)
    {V : Opens X} {x : X} {c : π₀ (sheafSections Q V)}
    (h : ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction Q hWV) c ∈ Set.range (mapπ₀ (sheafSectionsMap s W))) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ mapπ₀ (sheafSectionsRestriction Q hWV) c ∈
      Set.range (mapπ₀ (sheafSectionsMap (s.ofEq hP rfl) W)) := by
  subst hP
  exact h

variable {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
  {n : WithBot (WithTop ℕ)}

/-- An `n`-connective morphism with `n ≥ 0`, in particular an `∞`-connective one, is locally
surjective on path components of sections. -/
theorem IsNConnective.exists_restriction_mem_range (hf : IsNConnective n f) (hn : 0 ≤ n)
    {V : Opens X} {x : X} (hx : x ∈ V) (c : π₀ (sheafSections G V)) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction G hWV) c ∈ Set.range (mapπ₀ (sheafSectionsMap f W)) := by
  cases n with
  | bot => exact absurd hn (by simp)
  | coe n => exact hf.1.exists_restriction_mem_range hx c

/-- **Constant spheres of a connective morphism.** Let `f : F ⟶ G` be `n`-connective, for example
`∞`-connective, and let `j < n`. Let `A` be the source of the cotensor of `f` by `∂Δ[j + 1]` in the
slice over `G`. Every component of `A(V)` is, near each point of `V`, the image of a component of
`F` under the constant spheres `F ⟶ A`. -/
theorem IsNConnective.exists_restriction_mem_range_constantSpheres (hf : IsNConnective n f)
    {j : ℕ} (hj : ((j : WithTop ℕ) : WithBot (WithTop ℕ)) < n)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (overcategoryVertex f)) (hlim : IsLimitDiagram q)
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))}
    (hκ : IsConstantConeMorphism (overcategoryVertex f) q κ) {V : Opens X} {x : X} (hx : x ∈ V)
    (c : π₀ (sheafSections ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) V)) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ mapπ₀ (sheafSectionsRestriction _ hWV) c ∈
      Set.range (mapπ₀ (sheafSectionsMap
        ((hκ.apexEdge.map (simplicialOvercategoryProjection _)).ofEq
          (simplicialOvercategoryProjection_overcategoryVertex f) rfl) W)) :=
  exists_restriction_mem_range_ofEq _ _ ((hf.hasTrivialHomotopyGroup
    hj).exists_restriction_mem_range_constantSpheres hq hlim hκ hx c)

end Connective

end

end HigherToposTheory
