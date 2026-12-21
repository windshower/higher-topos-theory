module

public import HigherToposTheory.Chapter1.CoherentRealizationComponents
public import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-!
# The homotopy category of a simplicial category as a left adjoint

[HTT Remark 1.2.3.2, printed p. 29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=47)
(April 9, 2017) records that, on the nose, taking homotopy categories is left adjoint
to viewing an ordinary category as a simplicial category with constant hom
simplicial sets. This is the step used in the proof of Proposition 1.2.3.1.

The homotopy category here is `simplicialComponentFunctor`, whose arrows are the
components of the hom simplicial sets; as in Proposition 1.2.3.1 the H-enrichment is
not used. `SimplicialFunctor.geometricComponentComparison` identifies this category
with the ordinary category underlying the H-enriched homotopy category. The
inclusion is `discreteSimplicialFunctor`, built from `discreteSimplicialCategory`;
it is full and faithful.

The bijection on homs is explicit. An ordinary functor on components sends each
simplex of a hom simplicial set to the image of its component, through the
component label `componentLabel`. A simplicial functor into a constant enrichment
takes one value on all simplices of a component, so it is read on vertices.
-/

public section

open CategoryTheory EnrichedCategory SSet Opposite
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory
noncomputable section

/-- Ordinary categories and functors, regarded as simplicial categories with
constant hom simplicial sets. -/
@[expose] def discreteSimplicialFunctor : Cat.{u, u} ⥤ SmallSimplicialCategory.{u} where
  obj := discreteSimplicialCategory
  map := discreteSimplicialMap
  map_id C := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    ext n f
    rfl)
  map_comp F G := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    ext n f
    rfl)

variable {C : SmallSimplicialCategory.{u}} {D : Cat.{u, u}}

/-- The component of a simplex of a hom simplicial set, as an arrow of the
component category. -/
private abbrev simplexClass {x y : C} {n : SimplexCategoryᵒᵖ} (σ : (x ⟶[SSet.{u}] y).obj n) :
    of.{u} x ⟶ of.{u} y :=
  (homEquiv x y).symm ((componentLabel (x ⟶[SSet.{u}] y)).app n σ)

private theorem simplexClass_restrict {x y : C} {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (σ : (x ⟶[SSet.{u}] y).obj m) :
    simplexClass ((x ⟶[SSet.{u}] y).map a σ) = simplexClass σ :=
  (componentLabel (x ⟶[SSet.{u}] y)).naturality_apply a σ

private theorem simplexClass_vertex {x y : C} (v : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    simplexClass v = homMk v := by
  change π₀.mk ((x ⟶[SSet.{u}] y).map (⦋0⦌.const ⦋0⦌ 0).op v) = π₀.mk v
  rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _), op_id]
  simp

/-- The vertex restriction used to read off the component of a simplex. -/
private abbrev toVertex (n : SimplexCategoryᵒᵖ) : n ⟶ op ⦋0⦌ := (⦋0⦌.const n.unop 0).op

private theorem simplexClass_id (x : C) (n : SimplexCategoryᵒᵖ) :
    simplexClass ((eId SSet.{u} x).app n PUnit.unit) = 𝟙 (of.{u} x) := by
  have h := (eId SSet.{u} x).naturality_apply (toVertex n) PUnit.unit
  rw [← simplexClass_restrict (toVertex n), ← h, simplexClass_vertex]
  exact homMk_id x

private theorem simplexClass_comp {x y z : C} {n : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj n) (g : (y ⟶[SSet.{u}] z).obj n) :
    simplexClass ((eComp SSet.{u} x y z).app n (f, g)) = simplexClass f ≫ simplexClass g := by
  have h := (eComp SSet.{u} x y z).naturality_apply (toVertex n)
    (show ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)).obj n from (f, g))
  rw [← simplexClass_restrict (toVertex n), ← h, ← simplexClass_restrict (toVertex n) f,
    ← simplexClass_restrict (toVertex n) g, simplexClass_vertex, simplexClass_vertex,
    simplexClass_vertex, homMk_comp]
  rfl

/-- Extend an ordinary functor on the component category to a simplicial functor
into the discrete enrichment. A simplex goes to the image of the component
containing it. -/
@[expose] def componentsToDiscreteSimplicial (G : ComponentCategory.{u} C ⥤ D) :
    C ⟶ discreteSimplicialCategory D where
  obj x := G.obj (of x)
  map x y :=
    { app n := ↾fun σ ↦
        G.map ((homEquiv x y).symm ((componentLabel (x ⟶[SSet.{u}] y)).app n σ))
      naturality m n a := by
        ext σ
        change G.map (simplexClass ((x ⟶[SSet.{u}] y).map a σ)) = _
        rw [simplexClass_restrict]
        exact (discreteSimplicialHom_restrict (C := D) (x := G.obj (of x)) (y := G.obj (of y)) a
          (G.map (simplexClass σ))).symm }
  map_id x := by
    ext n t
    change G.map (simplexClass ((eId SSet.{u} x).app n PUnit.unit)) = 𝟙 (G.obj (of x))
    rw [simplexClass_id, G.map_id]
  map_comp x y z := by
    ext n ⟨f, g⟩
    change G.map (simplexClass ((eComp SSet.{u} x y z).app n (f, g))) =
      G.map (simplexClass f) ≫ G.map (simplexClass g)
    rw [simplexClass_comp, G.map_comp]

theorem componentsToDiscreteSimplicial_obj (G : ComponentCategory.{u} C ⥤ D) (x : C) :
    (componentsToDiscreteSimplicial G).obj x = G.obj (of x) :=
  rfl

/-- On a simplex, the extension applies the ordinary functor to the component of
that simplex. -/
theorem componentsToDiscreteSimplicial_map_app (G : ComponentCategory.{u} C ⥤ D) (x y : C)
    (n : SimplexCategoryᵒᵖ) (σ : (x ⟶[SSet.{u}] y).obj n) :
    ((componentsToDiscreteSimplicial G).map x y).app n σ =
      G.map ((homEquiv x y).symm ((componentLabel (x ⟶[SSet.{u}] y)).app n σ)) :=
  rfl

/-- The object of the ordinary target category hit by a simplicial functor. -/
private abbrev imageObj (F : C ⟶ discreteSimplicialCategory D) (x : C) : D := F.obj x

/-- The vertex value of a simplicial functor into a discrete enrichment. -/
private abbrev vertexValue (F : C ⟶ discreteSimplicialCategory D) {x y : C}
    (v : (x ⟶[SSet.{u}] y) _⦋0⦌) : imageObj F x ⟶ imageObj F y :=
  (F.map x y).app (op ⦋0⦌) v

/-- A simplicial functor into a discrete enrichment takes the same value on a
simplex and on each of its restrictions. -/
private theorem map_restrict (F : C ⟶ discreteSimplicialCategory D) {x y : C}
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) (σ : (x ⟶[SSet.{u}] y).obj m) :
    (F.map x y).app n ((x ⟶[SSet.{u}] y).map a σ) = (F.map x y).app m σ :=
  ((F.map x y).naturality_apply a σ).trans
    (discreteSimplicialHom_restrict (C := D) (x := F.obj x) (y := F.obj y) a _)

private theorem vertexValue_edge (F : C ⟶ discreteSimplicialCategory D) {x y : C}
    {v w : (x ⟶[SSet.{u}] y) _⦋0⦌} (e : Edge v w) : vertexValue F v = vertexValue F w := by
  refine (congrArg (vertexValue F) e.src_eq).symm.trans (Eq.trans ?_
    (congrArg (vertexValue F) e.tgt_eq))
  exact (map_restrict F (SimplexCategory.δ 1).op e.edge).trans
    (map_restrict F (SimplexCategory.δ 0).op e.edge).symm

/-- The value of a simplicial functor into a discrete enrichment on a component of
a hom simplicial set: its common value on the vertices of that component. -/
private abbrev componentValue (F : C ⟶ discreteSimplicialCategory D) (x y : C) :
    π₀ (x ⟶[SSet.{u}] y) → @Quiver.Hom D _ (F.obj x) (F.obj y) :=
  π₀.lift (fun v ↦ (F.map x y).app (op ⦋0⦌) v) (fun _ _ e ↦ vertexValue_edge F e)

/-- A simplicial functor into a discrete enrichment, read on components of homs. A
component goes to the common value of the functor on its vertices. -/
@[expose] def discreteSimplicialToComponents (F : C ⟶ discreteSimplicialCategory D) :
    ComponentCategory.{u} C ⥤ D where
  obj := F.obj
  map {x y} c := π₀.lift (X := EnrichedCategory.Hom (V := SSet.{u}) (C := C) x y)
    (fun v ↦ (F.map x y).app (op ⦋0⦌) v) (fun _ _ e ↦ by exact vertexValue_edge F e) c
  map_id x := by
    exact (congrArg (componentValue F x x)
      (homMk_id (C := C) x).symm).trans congr($(F.map_id x).app (op ⦋0⦌) PUnit.unit)
  map_comp {x y z} c d := by
    obtain ⟨f, rfl⟩ := homMk_surjective (C := C) x y c
    obtain ⟨g, rfl⟩ := homMk_surjective (C := C) y z d
    exact (congrArg (componentValue F x z) (homMk_comp f g)).trans
      congr($(F.map_comp x y z).app (op ⦋0⦌) (f, g))

theorem discreteSimplicialToComponents_obj (F : C ⟶ discreteSimplicialCategory D) (x : C) :
    (discreteSimplicialToComponents F).obj (of x) = F.obj x :=
  rfl

/-- The component of a vertex goes to the value of the simplicial functor on that vertex. -/
theorem discreteSimplicialToComponents_map_homMk (F : C ⟶ discreteSimplicialCategory D)
    {x y : C} (v : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    (discreteSimplicialToComponents F).map (homMk v) = (F.map x y).app (op ⦋0⦌) v :=
  rfl

variable (C D) in
/-- Ordinary functors out of the component category of `C` correspond to simplicial
functors from `C` into the discrete enrichment of `D`. -/
@[expose] def simplicialComponentHomEquiv :
    (simplicialComponentFunctor.obj C ⟶ D) ≃ (C ⟶ discreteSimplicialFunctor.obj D) where
  toFun G := componentsToDiscreteSimplicial G.toFunctor
  invFun F := (discreteSimplicialToComponents F).toCatHom
  left_inv G := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun (x y : C) c ↦ ?_)
    obtain ⟨f, rfl⟩ := homMk_surjective x y c
    exact heq_of_eq (congrArg G.toFunctor.map (simplexClass_vertex f))
  right_inv F := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    ext n σ
    exact map_restrict F (toVertex n) σ

theorem simplicialComponentHomEquiv_apply (G : simplicialComponentFunctor.obj C ⟶ D) :
    simplicialComponentHomEquiv C D G = componentsToDiscreteSimplicial G.toFunctor :=
  rfl

theorem simplicialComponentHomEquiv_symm_apply (F : C ⟶ discreteSimplicialFunctor.obj D) :
    (simplicialComponentHomEquiv C D).symm F = (discreteSimplicialToComponents F).toCatHom :=
  rfl

/-- The component category is left adjoint to the discrete enrichment of ordinary categories. -/
def simplicialComponentAdjunction :
    simplicialComponentFunctor.{u} ⊣ discreteSimplicialFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := simplicialComponentHomEquiv
      homEquiv_naturality_left_symm := by
        intro C' C D f g
        apply Cat.Hom.ext
        refine CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun (x y : C') c ↦ ?_)
        obtain ⟨v, rfl⟩ := homMk_surjective x y c
        rfl
      homEquiv_naturality_right := by
        intro C D D' G H
        refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
        ext n σ
        rfl }

theorem simplicialComponentAdjunction_homEquiv :
    simplicialComponentAdjunction.homEquiv C D = simplicialComponentHomEquiv C D :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) C) D

/-- The ordinary functor recovered from a simplicial functor of discrete enrichments
by reading it on vertices. -/
private def vertexFunctor {A B : Cat.{u, u}}
    (E : discreteSimplicialCategory A ⟶ discreteSimplicialCategory B) : A ⥤ B where
  obj := imageObj E
  map {x y} f := (E.map x y).app (op ⦋0⦌) f
  map_id x := congr($(E.map_id x).app (op ⦋0⦌) PUnit.unit)
  map_comp {x y z} f g := congr($(E.map_comp x y z).app (op ⦋0⦌) (f, g))

instance : discreteSimplicialFunctor.{u}.Faithful where
  map_injective {A B} F G h := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.hext (fun x ↦ congrArg (fun E ↦ E.obj x) h) (fun x y f ↦ ?_)
    exact congr_arg_heq (fun E : discreteSimplicialCategory A ⟶ discreteSimplicialCategory B ↦
      (E.map x y).app (op ⦋0⦌) f) h

instance : discreteSimplicialFunctor.{u}.Full where
  map_surjective {A B} E := by
    refine ⟨(vertexFunctor E).toCatHom, EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)⟩
    ext n f
    exact (congrArg ((E.map x y).app (op ⦋0⦌))
      (discreteSimplicialHom_restrict (C := A) (x := x) (y := y) (toVertex n) f)).symm.trans
        (map_restrict E (toVertex n) f)

end

end HigherToposTheory
