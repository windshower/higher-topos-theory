module

public import HigherToposTheory.Chapter5.SpacesCotensorPoints
public import HigherToposTheory.Chapter7.LocalBoundaryFillers

import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter7.SkyscraperSheaves
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Homotopy classes of maps to the sections of a sheaf of spaces

Let `K` be a simplicial set. The set of homotopy classes of maps from `K` to a Kan complex is
functorial for the morphisms of the homotopy category of `spaces`. We prove the compatibility with
composition. For `K = Δ[0]` it is the statement for path components of
`HigherToposTheory.Chapter1.SpacesComponents`, whose proof we follow. It applies to the maps of
sections given by morphisms of sheaves and by restrictions, which compose only up to homotopy.

As an application, whether maps `∂Δ[k] ⟶ F(V)` extend locally to `Δ[k]` for all `V ⊆ U` depends
only on the class of the sheaf `F` in the homotopy category of `Shv(X)`.

## Main results

- `simplicialMapClasses_map_spacesHom_comp`: composition of edges of `spaces`.
- `simplicialMapClasses_map_sheafSectionsMap_comp` and
  `simplicialMapClasses_map_sheafSectionsMap_restriction`: composition of morphisms of sheaves and
  compatibility with restriction.
- `exists_local_boundary_filler_of_homMk_comp_eq_id`: transport of local boundary fillers along an
  equivalence of sheaves.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
  TopologicalSpace
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Edges of `spaces` -/

/-- Maps joined by an edge in the mapping space are homotopic. -/
private theorem simplicialMapClass_eq_of_edge {X Y : KanCat.{u}} {f g : X ⟶ Y}
    (w : (X ⟶[SSet.{u}] Y) _⦋1⦌)
    (h₁ : (X ⟶[SSet.{u}] Y).δ 1 w = (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit)
    (h₀ : (X ⟶[SSet.{u}] Y).δ 0 w = (eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit) :
    simplicialMapClass f.hom = simplicialMapClass g.hom :=
  π₀.sound (X := (ihom X.obj).obj Y.obj) (Edge.mk w h₁ h₀)

/-- The maps of Kan complexes assigned to two comparable paths are homotopic. -/
private theorem simplicialMapClass_thickeningFunctorHom_eq {I : Type u} [LinearOrder I]
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening I) KanCat.{u})
    {i j : SimplicialThickening I} {p q : i ⟶ j} (r : p ⟶ q) :
    simplicialMapClass (thickeningFunctorHom F p).hom =
      simplicialMapClass (thickeningFunctorHom F q).hom := by
  have key (p : i ⟶ j) : (F.map i j).app (op ⦋0⦌) (nerveEquiv.symm p) =
      (eHomEquiv SSet.{u} (thickeningFunctorHom F p)).app (op ⦋0⦌) PUnit.unit := by
    rw [eHomEquiv_thickeningFunctorHom]
    rfl
  refine simplicialMapClass_eq_of_edge ((F.map i j).app (op ⦋1⦌) (ComposableArrows.mk₁ r)) ?_ ?_
  · refine (SSet.δ_naturality_apply (F.map i j) 1 _).symm.trans (Eq.trans ?_ (key p))
    exact congrArg ((F.map i j).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · refine (SSet.δ_naturality_apply (F.map i j) 0 _).symm.trans (Eq.trans ?_ (key q))
    exact congrArg ((F.map i j).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The sides of a triangle of `spaces` commute up to homotopy. -/
private theorem simplicialMapClass_triangle (σ : spaces.{u} _⦋2⦌) :
    simplicialMapClass (show σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ from
      (show σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨1⟩⟩ from simplicialNerveEdgeHom (spaces.{u}.δ 2 σ)) ≫
      (show σ.obj ⟨⟨1⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ from simplicialNerveEdgeHom (spaces.{u}.δ 0 σ))).hom =
    simplicialMapClass
      (show σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ from simplicialNerveEdgeHom (spaces.{u}.δ 1 σ)).hom := by
  let F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3))) KanCat.{u} := σ
  let α (i : Fin 3) : ULift.{u} (Fin 2) →o ULift.{u} (Fin 3) :=
    (SimplexCategory.δ (n := 1) i).toOrderHom.uliftMap
  let P : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶ ⟨⟨1⟩⟩ :=
    (SimplicialThickening.functorMap (α 2) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  let Q : (⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
    (SimplicialThickening.functorMap (α 0) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  let R : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
    (SimplicialThickening.functorMap (α 1) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  have hP : simplicialNerveEdgeHom (spaces.{u}.δ 2 σ) = thickeningFunctorHom F P :=
    thickeningFunctorHom_functor_comp (α 2) F thickenedIntervalPath
  have hQ : simplicialNerveEdgeHom (spaces.{u}.δ 0 σ) = thickeningFunctorHom F Q :=
    thickeningFunctorHom_functor_comp (α 0) F thickenedIntervalPath
  have hR : simplicialNerveEdgeHom (spaces.{u}.δ 1 σ) = thickeningFunctorHom F R :=
    thickeningFunctorHom_functor_comp (α 1) F thickenedIntervalPath
  have r : R ⟶ P ≫ Q := by
    refine ⟨⟨⟨?_⟩⟩⟩
    rintro _ ⟨k, hk, rfl⟩
    rcases hk with rfl | rfl
    · exact Or.inl ⟨ULift.up 0, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨ULift.up 1, Or.inr rfl, rfl⟩
  have h := simplicialMapClass_thickeningFunctorHom_eq F r
  rw [thickeningFunctorHom_comp] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact congrArg₂ (fun (f : F.obj ⟨⟨0⟩⟩ ⟶ F.obj ⟨⟨1⟩⟩) (g : F.obj ⟨⟨1⟩⟩ ⟶ F.obj ⟨⟨2⟩⟩) ↦
      simplicialMapClass (f ≫ g).hom) hP hQ
  · exact congrArg (fun f : F.obj ⟨⟨0⟩⟩ ⟶ F.obj ⟨⟨2⟩⟩ ↦ simplicialMapClass f.hom) hR.symm

/-- The underlying maps of the edges of a triangle commute up to homotopy. -/
theorem simplicialMapClass_spacesHom_comp {x y z : spaces.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : Edge.CompStruct e f g) :
    simplicialMapClass (spacesHom e ≫ spacesHom f).hom = simplicialMapClass (spacesHom g).hom := by
  obtain ⟨σ, d₂, d₀, d₁⟩ : ∃ σ : spaces.{u} _⦋2⦌, spaces.{u}.δ 2 σ = e.edge ∧
    spaces.{u}.δ 0 σ = f.edge ∧ spaces.{u}.δ 1 σ = g.edge := ⟨h.simplex, h.d₂, h.d₀, h.d₁⟩
  clear h
  have hx : spaces.{u}.δ 1 (spaces.{u}.δ 2 σ) = x := d₂ ▸ e.src_eq
  have hy : spaces.{u}.δ 0 (spaces.{u}.δ 2 σ) = y := d₂ ▸ e.tgt_eq
  have hz : spaces.{u}.δ 0 (spaces.{u}.δ 0 σ) = z := d₀ ▸ f.tgt_eq
  subst hx hy hz
  obtain rfl : e = Edge.mk' (spaces.{u}.δ 2 σ) := Edge.ext d₂.symm
  obtain ⟨p, rfl⟩ : ∃ p, f = Edge.mk (spaces.{u}.δ 0 σ) p rfl := ⟨d₀ ▸ f.src_eq, Edge.ext d₀.symm⟩
  obtain ⟨p, q, rfl⟩ : ∃ p q, g = Edge.mk (spaces.{u}.δ 1 σ) p q :=
    ⟨d₁ ▸ g.src_eq, d₁ ▸ g.tgt_eq, Edge.ext d₁.symm⟩
  refine Eq.trans ?_ ((simplicialMapClass_triangle σ).trans ?_)
  · refine congrArg (fun f : σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ ↦ simplicialMapClass f.hom) ?_
    exact congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
      ((Category.id_comp _).trans (Category.comp_id _))
  · refine congrArg (fun f : σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ ↦ simplicialMapClass f.hom) ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Precomposition respects homotopy classes. -/
private theorem simplicialMapClass_comp_eq {K X Y : SSet.{u}} (g : K ⟶ X) {f f' : X ⟶ Y}
    (h : simplicialMapClass f = simplicialMapClass f') :
    simplicialMapClass (g ≫ f) = simplicialMapClass (g ≫ f') := by
  have key (f : X ⟶ Y) : simplicialMapClass (g ≫ f) =
      mapπ₀ ((MonoidalClosed.pre g).app Y) (simplicialMapClass f) :=
    (congrArg π₀.mk (functionSpaceVertexEquiv_pre g f)).symm
  rw [key, key, h]

/-- **Homotopy classes and composition in `spaces`.** If the edge `g` is the composite of `e` and
`f` in the homotopy category of `spaces`, then `g` acts on homotopy classes of maps from `K` as `e`
followed by `f`. -/
theorem simplicialMapClasses_map_spacesHom_comp {x y z : spaces.{u} _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} (h : homMk e ≫ homMk f = homMk g) {K : SSet.{u}}
    (c : (simplicialMapClasses K).obj (spaces.vertexEquiv x).obj) :
    (simplicialMapClasses K).map (spacesHom f).hom
        ((simplicialMapClasses K).map (spacesHom e).hom c) =
      (simplicialMapClasses K).map (spacesHom g).hom c := by
  obtain ⟨k, rfl⟩ := simplicialMapClass_surjective _ _ c
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
  rw [simplicialMapClasses_map_class, simplicialMapClasses_map_class,
    simplicialMapClasses_map_class, Category.assoc]
  exact simplicialMapClass_comp_eq k (simplicialMapClass_spacesHom_comp t)

/-! ### Sections of sheaves -/

variable {X : Type (u + 1)} [TopologicalSpace X]
  {F G H : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {K : SSet.{u}}

/-- The action of morphisms of sheaves on homotopy classes of maps to the sections is compatible
with composition. -/
theorem simplicialMapClasses_map_sheafSectionsMap_comp {f : Edge F G} {g : Edge G H} {h : Edge F H}
    (e : homMk f ≫ homMk g = homMk h) (V : Opens X)
    (c : (simplicialMapClasses K).obj (sheafSections F V)) :
    (simplicialMapClasses K).map (sheafSectionsMap g V)
        ((simplicialMapClasses K).map (sheafSectionsMap f V) c) =
      (simplicialMapClasses K).map (sheafSectionsMap h V) c := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq e
  let t' := t.map ((sheavesOfSpace X spaces.{u}).ι ≫ evalAtVertex (posetOpVertex V) spaces.{u})
  let s : Edge.CompStruct (sheafValueMap f V) (sheafValueMap g V) (sheafValueMap h V) :=
    Edge.CompStruct.mk t'.simplex t'.d₂ t'.d₀ t'.d₁
  exact simplicialMapClasses_map_spacesHom_comp (HomotopyCategory.homMk_comp_homMk s) c

/-- The identity morphism of a sheaf acts as the identity. -/
theorem simplicialMapClasses_map_sheafSectionsMap_id (V : Opens X)
    (c : (simplicialMapClasses K).obj (sheafSections F V)) :
    (simplicialMapClasses K).map (sheafSectionsMap (Edge.id F) V) c = c := by
  have h : sheafValueMap (Edge.id F) V = Edge.id _ := by
    have key {C : SSet.{u + 1}} {x a : C _⦋0⦌} (e : Edge x x) (h : e.edge = C.σ 0 a) :
        e = Edge.id x := by
      obtain rfl : a = x := (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a).symm.trans
        ((congrArg (C.δ 1) h).symm.trans e.src_eq)
      exact Edge.ext h
    exact key _ (SSet.σ_naturality_apply
      ((sheavesOfSpace X spaces.{u}).ι ≫ evalAtVertex (posetOpVertex V) spaces.{u}) 0 F)
  change (simplicialMapClasses K).map (spacesHom (sheafValueMap (Edge.id F) V)).hom c = c
  rw [h, spacesHom_id]
  exact ConcreteCategory.congr_hom ((simplicialMapClasses K).map_id _) c

/-- The action of a morphism of sheaves on homotopy classes of maps to the sections commutes with
restriction. -/
theorem simplicialMapClasses_map_sheafSectionsMap_restriction (f : Edge F G) {V U : Opens X}
    (h : V ≤ U) (c : (simplicialMapClasses K).obj (sheafSections F U)) :
    (simplicialMapClasses K).map (sheafSectionsMap f V)
        ((simplicialMapClasses K).map (sheafSectionsRestriction F h) c) =
      (simplicialMapClasses K).map (sheafSectionsRestriction G h)
        ((simplicialMapClasses K).map (sheafSectionsMap f U) c) := by
  have nat : homMk (sheafRestriction F h) ≫ homMk (sheafValueMap f V) =
      homMk (sheafValueMap f U) ≫ homMk (sheafRestriction G h) := by
    rw [sheafValueMap_eq, sheafValueMap_eq]
    exact functionSpaceEdgeValue_naturality (diagramEdge f) (nerve.edgeMk (homOfLE h).op)
  obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (homMk (sheafRestriction F h) ≫ homMk (sheafValueMap f V))
  exact (simplicialMapClasses_map_spacesHom_comp hg.symm c).trans
    (simplicialMapClasses_map_spacesHom_comp (nat.symm.trans hg.symm) c).symm

/-- **Transport of local boundary fillers.** Let `e : F ⟶ G` and `e' : G ⟶ F` be morphisms of
sheaves of spaces with `e ∘ e'` homotopic to the identity of `G`. Let `V` be an open subset such
that every map `∂Δ[k] ⟶ F(V)` extends to `Δ[k]` near each point of `V`. Then the same holds
for `G`. -/
theorem exists_local_boundary_filler_of_homMk_comp_eq_id {e : Edge F G} {e' : Edge G F}
    (he : homMk e' ≫ homMk e = 𝟙 _) {k : ℕ} {V : Opens X}
    (hF : ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections F V), ∀ x ∈ V,
      ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections F W,
        (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction F hWV)
    (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections G V) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections G W,
      (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction G hWV := by
  obtain ⟨W, hWV, hxW, h⟩ := hF (g ≫ sheafSectionsMap e' V) x hx
  refine ⟨W, hWV, hxW, ?_⟩
  have : (sheafSections F W).KanComplex := (spaces.vertexEquiv (sheafValue F W)).property
  have : (sheafSections G W).KanComplex := (spaces.vertexEquiv (sheafValue G W)).property
  obtain ⟨y, hy⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const _).1 h
  refine (exists_simplex_extension_iff_simplicialMapClass_eq_const _).2
    ⟨(sheafSectionsMap e W).app _ y, ?_⟩
  have hid := simplicialMapClasses_map_sheafSectionsMap_comp
    (he.trans (HomotopyCategory.homMk_id G).symm) W
      (simplicialMapClass (g ≫ sheafSectionsRestriction G hWV))
  have hnat := simplicialMapClasses_map_sheafSectionsMap_restriction e' hWV (simplicialMapClass g)
  rw [simplicialMapClasses_map_sheafSectionsMap_id] at hid
  simp only [simplicialMapClasses_map_class] at hid hnat
  have hc := congrArg ((simplicialMapClasses _).map (sheafSectionsMap e W)) (hnat.trans hy)
  rw [simplicialMapClasses_map_class, simplicialMapClasses_map_class, SSet.const_comp] at hc
  exact hid.symm.trans hc

end HigherToposTheory
