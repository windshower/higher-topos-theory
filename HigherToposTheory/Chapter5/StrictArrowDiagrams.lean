module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter4.FilteredPointedRightCones
public import HigherToposTheory.Chapter5.StrictKanRectification
public import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences

import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
import all HigherToposTheory.Chapter4.FilteredPointedRightCones

/-!
# Strict models for diagrams of maps of spaces

Let `C` be a small category and `[1]` the poset `0 < 1`. A diagram on `N(C) × Δ[1]` with values in
the infinity-category `spaces` is a transformation of diagrams `N(C) ⟶ spaces`. We show that it is
equivalent to the transformation given by a strict functor `K : C × [1] ⥤ SSet` whose values are
Kan complexes, that is, by a natural transformation of functors `C ⥤ SSet`. If `C` is filtered, the
map induced on colimits is computed by the map of colimits of simplicial sets.

This is the case of diagrams of arrows of the rectification
`exists_strictKanDiagramNerve_areHomotopic` ([HTT Proposition
4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276)) and of the comparison of filtered
colimits `isColimitDiagram_strictKanCoconeNerve_iff_geometric`.

## Main definitions and results

- `strictKanArrowDiagram K`: the diagram on `N(C) × Δ[1]` of a functor `K` on `C × [1]`. Its ends
  are the diagrams of `K(-, 0)` and `K(-, 1)`, and its edge at `c` is the edge of
  `K(c, 0) ⟶ K(c, 1)`.
- `exists_strictKanArrowDiagram_areHomotopic`: every diagram on `N(C) × Δ[1]` is equivalent to one
  of this form.
- `strictKanArrowCone K`: for filtered `C`, a transformation of colimit cones which extends
  `strictKanArrowDiagram K`. Its edge at the cone point is the edge of the map of colimits of
  simplicial sets (`lift_apex_strictKanArrowCone`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (kanComplex_colimit_of_filtered)
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The interval in the next universe, mapped down. -/
private abbrev intervalLift : ULift.{u + 1} (Fin 2) ⥤ ULift.{u} (Fin 2) :=
  (show Monotone (fun i : ULift.{u + 1} (Fin 2) ↦ ULift.up.{u} i.down) from fun _ _ h ↦ h).functor

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- The interval, mapped to the next universe. -/
private abbrev intervalLower : ULift.{u} (Fin 2) ⥤ ULift.{u + 1} (Fin 2) :=
  (show Monotone (fun i : ULift.{u} (Fin 2) ↦ ULift.up.{u + 1} i.down) from fun _ _ h ↦ h).functor

/-- `N(C) × Δ[1]` is the nerve of `C × [1]`. Both are formed in the universe of `spaces`. -/
def nerveProdIntervalIso (C : Type u) [SmallCategory C] :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve C) ⊗ (Δ[1] : SSet.{u + 1}) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (C × ULift.{u} (Fin 2))) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun x := ULift.up (x.1.down.prod' ((stdSimplex.isoNerve 1).hom.app n x.2 ⋙ intervalLift))
      invFun x := (ULift.up (x.down ⋙ CategoryTheory.Prod.fst _ _),
        (stdSimplex.isoNerve 1).inv.app n (x.down ⋙ CategoryTheory.Prod.snd _ _ ⋙ intervalLower))
      left_inv x := Prod.ext rfl ((stdSimplex.isoNerve.{u + 1} 1).hom_inv_id_app_apply n x.2)
      right_inv x := by
        have h := (stdSimplex.isoNerve.{u + 1} 1).inv_hom_id_app_apply n
          (x.down ⋙ CategoryTheory.Prod.snd _ _ ⋙ intervalLower)
        exact congrArg (fun y : ComposableArrows (ULift.{u + 1} (Fin 2)) n.unop.len ↦
          (ULift.up ((x.down ⋙ CategoryTheory.Prod.fst _ _).prod' (y ⋙ intervalLift)) :
            ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (C × ULift.{u} (Fin 2)))).obj n)) h })
    fun _ ↦ rfl

/-- `nerveProdIntervalIso` is natural in the category. -/
theorem nerveProdIntervalIso_naturality (G : C ⥤ D) :
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap G) ▷ (Δ[1] : SSet.{u + 1}) ≫
      (nerveProdIntervalIso D).hom = (nerveProdIntervalIso C).hom ≫
        SSet.uliftFunctor.{u + 1, u}.map (nerveMap (G.prod (𝟭 (ULift.{u} (Fin 2))))) := by
  rfl

/-- The inclusion `c ↦ (c, i)` of `C` into `C × [1]`. -/
@[expose] def prodIntervalIncl (C : Type u) [SmallCategory C] (i : Fin 2) :
    C ⥤ C × ULift.{u} (Fin 2) :=
  (𝟭 C).prod' ((Functor.const C).obj (ULift.up i))

/-- The inclusion of the end `0` corresponds to `c ↦ (c, 0)`. -/
theorem ι₀_nerveProdIntervalIso :
    ι₀ ≫ (nerveProdIntervalIso C).hom =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap (prodIntervalIncl C 0)) := by
  rfl

/-- The inclusion of the end `1` corresponds to `c ↦ (c, 1)`. -/
theorem ι₁_nerveProdIntervalIso :
    ι₁ ≫ (nerveProdIntervalIso C).hom =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap (prodIntervalIncl C 1)) := by
  rfl

/-- The arrow from `(c, 0)` to `(c, 1)`. -/
@[expose] def prodIntervalArrow (c : C) :
    ((c, ULift.up 0) : C × ULift.{u} (Fin 2)) ⟶ (c, ULift.up 1) :=
  (𝟙 c, homOfLE (ULift.up_le.2 (by decide)))

/-- The vertex of the lifted nerve given by an object. -/
@[expose] def liftedNerveVertex (c : C) :
    (SSet.uliftFunctor.{u + 1, u}.obj (nerve C)) _⦋0⦌ := ULift.up (nerveEquiv.symm c)

/-- The edge of the lifted nerve given by an arrow. -/
@[expose] def liftedNerveEdge {c d : C} (f : c ⟶ d) :
    (SSet.uliftFunctor.{u + 1, u}.obj (nerve C)) _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

/-- The edge `{c} × Δ[1]` corresponds to the arrow from `(c, 0)` to `(c, 1)`. -/
theorem lift_vertex_nerveProdIntervalIso (c : C) :
    lift (SSet.const (liftedNerveVertex c)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (nerveProdIntervalIso C).hom =
        SSet.yonedaEquiv.symm (liftedNerveEdge (prodIntervalArrow c)) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  refine CategoryTheory.Prod.hom_ext (Eq.trans (b := 𝟙 c) rfl ?_) (Subsingleton.elim _ _)
  exact (congrArg (fun f : ((c, ULift.up 0) : C × ULift.{u} (Fin 2)) ⟶ (c, ULift.up 1) ↦ f.1)
    ((Category.id_comp _).trans (Category.comp_id (prodIntervalArrow c)))).symm

variable (K : C × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)

/-- The natural transformation `K(-, 0) ⟶ K(-, 1)` of a functor `K` on `C × [1]`. -/
@[expose] def prodIntervalTransformation :
    prodIntervalIncl C 0 ⋙ K ⟶ prodIntervalIncl C 1 ⋙ K where
  app c := K.map (prodIntervalArrow c)
  naturality c d f := by
    refine (K.map_comp _ _).symm.trans (Eq.trans ?_ (K.map_comp _ _))
    exact congrArg K.map (CategoryTheory.Prod.hom_ext
      ((Category.comp_id f).trans (Category.id_comp f).symm) (Subsingleton.elim _ _))

/-- The diagram of spaces on `N(C) × Δ[1]` given by a functor `K` on `C × [1]` whose values are Kan
complexes. -/
def strictKanArrowDiagram :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve C) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  (nerveProdIntervalIso C).hom ≫ strictKanDiagramNerve K hK

/-- The source of `strictKanArrowDiagram K` is the diagram of `K(-, 0)`. -/
theorem ι₀_strictKanArrowDiagram : ι₀ ≫ strictKanArrowDiagram K hK =
    strictKanDiagramNerve (prodIntervalIncl C 0 ⋙ K) fun _ ↦ hK _ := by
  rw [strictKanArrowDiagram, ← Category.assoc, ι₀_nerveProdIntervalIso,
    strictKanDiagramNerve_restrict]

/-- The target of `strictKanArrowDiagram K` is the diagram of `K(-, 1)`. -/
theorem ι₁_strictKanArrowDiagram : ι₁ ≫ strictKanArrowDiagram K hK =
    strictKanDiagramNerve (prodIntervalIncl C 1 ⋙ K) fun _ ↦ hK _ := by
  rw [strictKanArrowDiagram, ← Category.assoc, ι₁_nerveProdIntervalIso,
    strictKanDiagramNerve_restrict]

/-- `strictKanArrowDiagram` is compatible with reindexing. -/
theorem strictKanArrowDiagram_restrict (G : D ⥤ C) :
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap G) ▷ (Δ[1] : SSet.{u + 1}) ≫
      strictKanArrowDiagram K hK =
      strictKanArrowDiagram (G.prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _ := by
  rw [strictKanArrowDiagram, ← Category.assoc, nerveProdIntervalIso_naturality, Category.assoc,
    strictKanDiagramNerve_restrict]
  rfl

/-- The edge of `strictKanArrowDiagram K` at `c` is the edge of the map `K(c, 0) ⟶ K(c, 1)`. -/
theorem lift_vertex_strictKanArrowDiagram (c : C) :
    lift (SSet.const (liftedNerveVertex c)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      strictKanArrowDiagram K hK = SSet.yonedaEquiv.symm (spacesEdgeOfHom
        ((strictKanDiagram K hK).map (prodIntervalArrow c))).edge := by
  rw [strictKanArrowDiagram, ← Category.assoc, lift_vertex_nerveProdIntervalIso]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl rfl)

/-- **Transformations of diagrams of spaces are strict up to equivalence.** Every diagram on
`N(C) × Δ[1]` is equivalent to the diagram of a functor from `C × [1]` to simplicial sets whose
values are Kan complexes. -/
theorem exists_strictKanArrowDiagram_areHomotopic
    (H : SSet.uliftFunctor.{u + 1, u}.obj (nerve C) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    ∃ (K : C × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex),
      AreHomotopic H (strictKanArrowDiagram K hK) := by
  obtain ⟨K, hK, h⟩ := exists_strictKanDiagramNerve_areHomotopic ((nerveProdIntervalIso C).inv ≫ H)
  refine ⟨K, hK, ?_⟩
  have h' := h.comp_left (nerveProdIntervalIso C).hom
  rwa [Iso.hom_inv_id_assoc] at h'

/-! ### Colimits -/

/-- The colimit cocone, regarded as a diagram on the ordinary right cone, is functorial. -/
@[expose] def colimitRightCone (D : Type u) [SmallCategory D] :
    (D ⥤ SSet.{u}) ⥤ (OrdinaryRightCone D ⥤ SSet.{u}) where
  obj F := coconeExtendToRightCone (colimit.cocone F)
  map {F G} α := Join.mkNatTrans (F := coconeExtendToRightCone (colimit.cocone F))
    (F' := coconeExtendToRightCone (colimit.cocone G)) α
    { app _ := colimMap α
      naturality _ _ _ := (Category.id_comp _).trans (Category.comp_id _).symm }
    (NatTrans.ext (funext fun x ↦ ι_colimMap α x.1))
  map_id F := NatTrans.ext (funext fun x ↦ by
    cases x with
    | left x => rfl
    | right x => exact colimit.hom_ext fun j ↦
        (ι_colimMap _ j).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp α β := NatTrans.ext (funext fun x ↦ by
    cases x with
    | left x => rfl
    | right x =>
      have h : colimMap (α ≫ β) = colimMap α ≫ colimMap β := colimit.hom_ext fun j ↦ by simp
      exact h)

/-- The extension of `K` to `C^▷ × [1]` whose arrow at the cone point is the map from the colimit of
`K(-, 0)` to the colimit of `K(-, 1)`. -/
@[expose] def colimitArrowDiagram : OrdinaryRightCone C × ULift.{u} (Fin 2) ⥤ SSet.{u} :=
  CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj
    (Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ K) ⋙ colimitRightCone C)

/-- `colimitArrowDiagram K` extends `K`. -/
theorem colimitArrowDiagram_restrict :
    (OrdinaryRightCone.incl C).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ colimitArrowDiagram K = K := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun a b f ↦ heq_of_eq ?_
  change K.map ((𝟙 a.1, f.2) : a ⟶ (a.1, b.2)) ≫ K.map ((f.1, 𝟙 b.2) : (a.1, b.2) ⟶ b) = K.map f
  rw [← K.map_comp]
  exact congrArg K.map (CategoryTheory.Prod.hom_ext (Category.id_comp _) (Category.comp_id _))

/-- The ends of `colimitArrowDiagram K` are the colimit cocones of `K(-, 0)` and `K(-, 1)`. -/
theorem prodIntervalIncl_colimitArrowDiagram (i : Fin 2) :
    prodIntervalIncl (OrdinaryRightCone C) i ⋙ colimitArrowDiagram K =
      coconeExtendToRightCone (colimit.cocone (prodIntervalIncl C i ⋙ K)) := by
  let F := Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ K) ⋙ colimitRightCone C
  refine CategoryTheory.Functor.hext (fun x ↦ rfl) fun a b f ↦ heq_of_eq ?_
  change (F.map (𝟙 (ULift.up i))).app a ≫ (F.obj (ULift.up i)).map f = (F.obj (ULift.up i)).map f
  rw [F.map_id]
  exact Category.id_comp _

/-- If `C` is filtered, the values of `colimitArrowDiagram K` are Kan complexes. -/
theorem kanComplex_colimitArrowDiagram [CategoryTheory.IsFiltered C]
    (hK : ∀ a, (K.obj a).KanComplex) (a : OrdinaryRightCone C × ULift.{u} (Fin 2)) :
    ((colimitArrowDiagram K).obj a).KanComplex :=
  coconeExtendToRightCone_kanComplex
    (F := (Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ K)).obj a.2) (colimit.cocone _)
      (fun _ ↦ hK _) (kanComplex_colimit_of_filtered _ fun _ ↦ hK _) a.1

/-- The arrow of `colimitArrowDiagram K` at the cone point is the map of colimits. -/
theorem colimitArrowDiagram_map_apex :
    (colimitArrowDiagram K).map (prodIntervalArrow (OrdinaryRightCone.apex C)) =
      colimMap (prodIntervalTransformation K) := by
  let F := Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ K) ⋙ colimitRightCone C
  change (F.map (prodIntervalArrow (OrdinaryRightCone.apex C)).2).app (OrdinaryRightCone.apex C) ≫
    (F.obj (ULift.up 1)).map (𝟙 (OrdinaryRightCone.apex C)) = _
  rw [(F.obj (ULift.up 1)).map_id]
  exact Category.comp_id _

private theorem strictKanArrowDiagram_congr {K K' : C × ULift.{u} (Fin 2) ⥤ SSet.{u}} (h : K = K')
    (hK : ∀ a, (K.obj a).KanComplex) (hK' : ∀ a, (K'.obj a).KanComplex) :
    strictKanArrowDiagram K hK = strictKanArrowDiagram K' hK' := by
  subst h
  rfl

private theorem strictKanDiagramNerve_congr {F F' : C ⥤ SSet.{u}} (h : F = F')
    (hF : ∀ a, (F.obj a).KanComplex) (hF' : ∀ a, (F'.obj a).KanComplex) :
    strictKanDiagramNerve F hF = strictKanDiagramNerve F' hF' := by
  subst h
  rfl

variable [CategoryTheory.IsFiltered C]

/-- For a filtered category `C`, the transformation of cones of spaces given by
`colimitArrowDiagram K`, from the colimit cone of `K(-, 0)` to the colimit cone of `K(-, 1)`. -/
def strictKanArrowCone :
    simplicialRightCone (SSet.uliftFunctor.{u + 1, u}.obj (nerve C)) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      spaces.{u} :=
  (liftedOrdinaryRightConeIso C).inv ▷ Δ[1] ≫
    strictKanArrowDiagram (colimitArrowDiagram K) (kanComplex_colimitArrowDiagram K hK)

/-- `strictKanArrowCone K` extends `strictKanArrowDiagram K`. -/
theorem strictKanArrowCone_base :
    simplicialRightConeDiagram.app (SSet.uliftFunctor.{u + 1, u}.obj (nerve C)) ▷
      (Δ[1] : SSet.{u + 1}) ≫ strictKanArrowCone K hK = strictKanArrowDiagram K hK := by
  rw [strictKanArrowCone, ← Category.assoc, ← comp_whiskerRight, ← liftedOrdinaryRightConeIso_base,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, strictKanArrowDiagram_restrict]
  exact strictKanArrowDiagram_congr (colimitArrowDiagram_restrict K) _ _

/-- A colimit cocone of a filtered diagram of Kan complexes gives a colimit cone of spaces. -/
private theorem isColimitDiagram_colimitCone {F : C ⥤ SSet.{u}} (hF : ∀ a, (F.obj a).KanComplex) :
    IsColimitDiagram (strictKanCoconeNerve (colimit.cocone F) hF
      (kanComplex_colimit_of_filtered F hF)) := by
  refine isColimitDiagram_strictKanCoconeNerve_of_geometric _ _ _ ?_
  have h : colimit.desc F (colimit.cocone F) = 𝟙 _ := colimit.hom_ext fun j ↦ by simp
  rw [h]
  exact simplicialGeometricWeakEquivalences.id_mem _

/-- The source of `strictKanArrowCone K` is a colimit cone. -/
theorem isColimitDiagram_ι₀_strictKanArrowCone :
    IsColimitDiagram (ι₀ ≫ strictKanArrowCone K hK) := by
  have h : ι₀ ≫ strictKanArrowCone K hK = strictKanCoconeNerve
      (colimit.cocone (prodIntervalIncl C 0 ⋙ K)) (fun _ ↦ hK _)
        (kanComplex_colimit_of_filtered _ fun _ ↦ hK _) := by
    rw [strictKanArrowCone, SSet.ι₀_comp_assoc, ι₀_strictKanArrowDiagram]
    exact congrArg ((liftedOrdinaryRightConeIso C).inv ≫ ·)
      (strictKanDiagramNerve_congr (prodIntervalIncl_colimitArrowDiagram K 0) _ _)
  exact h ▸ isColimitDiagram_colimitCone _

/-- The target of `strictKanArrowCone K` is a colimit cone. -/
theorem isColimitDiagram_ι₁_strictKanArrowCone :
    IsColimitDiagram (ι₁ ≫ strictKanArrowCone K hK) := by
  have h : ι₁ ≫ strictKanArrowCone K hK = strictKanCoconeNerve
      (colimit.cocone (prodIntervalIncl C 1 ⋙ K)) (fun _ ↦ hK _)
        (kanComplex_colimit_of_filtered _ fun _ ↦ hK _) := by
    rw [strictKanArrowCone, SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
    exact congrArg ((liftedOrdinaryRightConeIso C).inv ≫ ·)
      (strictKanDiagramNerve_congr (prodIntervalIncl_colimitArrowDiagram K 1) _ _)
  exact h ▸ isColimitDiagram_colimitCone _

omit [CategoryTheory.IsFiltered C] in
/-- The cone points of the two models of the right cone correspond. -/
private theorem liftedOrdinaryRightConeIso_apex :
    (liftedOrdinaryRightConeIso C).inv.app (op ⦋0⦌)
      (simplicialRightConeVertex (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))) =
        liftedNerveVertex (OrdinaryRightCone.apex C) := by
  let e := liftedOrdinaryRightConeIso C
  suffices h : simplicialRightConeVertex _ =
      e.hom.app (op ⦋0⦌) (liftedNerveVertex (OrdinaryRightCone.apex C)) by
    rw [h]
    exact e.hom_inv_id_app_apply (op ⦋0⦌) _
  rcases simplicialJoin_vertex_mem_range _ _
    (e.hom.app (op ⦋0⦌) (liftedNerveVertex (OrdinaryRightCone.apex C))) with ⟨x, hx⟩ | ⟨y, hy⟩
  · exfalso
    have h₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (liftedOrdinaryRightConeIso_base C) (op ⦋0⦌)) x
    have h₂ := congrArg (e.inv.app (op ⦋0⦌)) (h₁.trans hx)
    have h₃ := (e.hom_inv_id_app_apply (op ⦋0⦌) _).symm.trans
      (h₂.trans (e.hom_inv_id_app_apply (op ⦋0⦌) _))
    have h₄ := congrArg (fun z : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone C) 0) ↦
      z.down.obj 0) h₃
    cases h₄
  · rw [← hy]
    refine congrArg ((simplicialJoinInr _ _).app (op ⦋0⦌)) ?_
    exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

/-- The edge of `strictKanArrowCone K` at the cone point is the edge of the map from the colimit of
`K(-, 0)` to the colimit of `K(-, 1)`, computed in simplicial sets. -/
theorem lift_apex_strictKanArrowCone :
    lift (SSet.const (simplicialRightConeVertex _)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      strictKanArrowCone K hK = SSet.yonedaEquiv.symm (spacesEdgeOfHom
        (X := ⟨_, kanComplex_colimit_of_filtered (prodIntervalIncl C 0 ⋙ K) fun _ ↦ hK _⟩)
        (Y := ⟨_, kanComplex_colimit_of_filtered (prodIntervalIncl C 1 ⋙ K) fun _ ↦ hK _⟩)
        (ObjectProperty.homMk (colimMap (prodIntervalTransformation K)))).edge := by
  rw [strictKanArrowCone, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
    liftedOrdinaryRightConeIso_apex, lift_vertex_strictKanArrowDiagram]
  refine congrArg (fun f ↦ SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge) ?_
  exact ObjectProperty.hom_ext _ (colimitArrowDiagram_map_apex K)

end

end HigherToposTheory
