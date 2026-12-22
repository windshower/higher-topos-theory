module

public import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
public import HigherToposTheory.Chapter7.LocalBoundaryFillers
public import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import all HigherToposTheory.Chapter7.LocalBoundaryFillers
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
public import HigherToposTheory.Chapter7.SpacesPointClasses
public import HigherToposTheory.Chapter7.OpenInfSheaves
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Local boundary fillers give vanishing homotopy groups of sheaves

Let `F` be a sheaf of spaces on a topological space `X`. Suppose that every map
`∂Δ[j + 1] ⟶ F(V)` extends to `Δ[j + 1]` locally on `V`. We show that the `j`-th homotopy group of
`F` ([HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676)) is trivial.
Together with `IsNConnective.exists_local_boundary_filler`, this characterizes the `n`-connective
morphisms `F ⟶ 1` of sheaves of spaces by local boundary fillers.

The proof uses the criterion `hasTrivialHomotopyGroup_of_forall_isIso`: with `a = F^{∂Δ[j + 1]}`
the cotensor and `ev : a ⟶ F` the evaluation at the last vertex, it suffices that every
monomorphism `M ⟶ a` over `F` through which the diagonal `F ⟶ a` factors is an equivalence.
Monomorphisms of sheaves which are surjective on path components of sections are equivalences,
and this surjectivity is local on `X`. Locally, a sphere in `F(V)` is filled, hence homotopic to a
constant sphere, which comes from the diagonal.

## Main results

- `IsTruncatedMorphism.mem_range_mapπ₀_of_local`: a component of the sections of `G` over `V` that
  lifts locally along a monomorphism `F ⟶ G` lifts over `V`.
- `isIso_homMk_of_surjective_mapπ₀`: a monomorphism of sheaves of spaces surjective on path
  components of sections is an equivalence.
- `hasTrivialHomotopyGroup_of_local_boundary_fillers`: local boundary fillers in degree `j + 1`
  make the `j`-th homotopy group of `F` trivial.
- `hasTrivialHomotopyGroup_overcategoryVertex_of_local_boundary_fillers`: the same for a morphism
  `F ⟶ t` to a final sheaf.
- `isNConnective_iff_local_boundary_fillers`: `F ⟶ t` is `n`-connective if and only if maps
  `∂Δ[k] ⟶ F(V)` extend to `Δ[k]` locally for every `k ≤ n`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type (u + 1)} [TopologicalSpace X]

private theorem isIso_homMk_ofEq_iff {C : SSet.{u}} {x y x' y' : C _⦋0⦌} (e : Edge x y)
    (hx : x = x') (hy : y = y') : IsIso (homMk (e.ofEq hx hy)) ↔ IsIso (homMk e) := by
  subst hx hy
  rfl

private theorem isTruncatedMorphism_ofEq_iff {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {x y x' y' : C _⦋0⦌} (e : Edge x y) (hx : x = x') (hy : y = y') :
    IsTruncatedMorphism k (e.ofEq hx hy) ↔ IsTruncatedMorphism k e := by
  subst hx hy
  rfl

/-- An edge of `spaces` is `k`-truncated exactly when its underlying map of Kan complexes is. -/
theorem isTruncatedMorphism_spaces_iff {x y : spaces.{u} _⦋0⦌} (e : Edge x y) (k : ℤ) :
    IsTruncatedMorphism k e ↔
      letI := (spaces.vertexEquiv x).property
      letI := (spaces.vertexEquiv y).property
      IsTruncatedKanMap k (spacesHom e).hom := by
  let : (spaces.vertexEquiv x).obj.KanComplex := (spaces.vertexEquiv x).property
  let : (spaces.vertexEquiv y).obj.KanComplex := (spaces.vertexEquiv y).property
  rw [← isTruncatedMorphism_spacesEdge_iff, spacesEdge_spacesHom_ofEq,
    isTruncatedMorphism_ofEq_iff]

private theorem finiteLimits_sheavesOfSpace :
    ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ p : K ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      ∃ c, IsInfinityLimit p c := fun K _ p ↦
  admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    (admitsFiniteColimits_op_sheavesOfSpace X admitsFiniteColimits_op_spaces) K p

/-- The components of a truncated morphism of sheaves are truncated maps of Kan complexes. -/
theorem IsTruncatedMorphism.isTruncatedKanMap_sheafSectionsMap
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G} {k : ℤ}
    (hf : IsTruncatedMorphism k f) (V : Opens X) :
    letI := (spaces.vertexEquiv (sheafValue F V)).property
    letI := (spaces.vertexEquiv (sheafValue G V)).property
    IsTruncatedKanMap k (sheafSectionsMap f V) := by
  have h := (isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces V).isTruncatedMorphism_map
    finiteLimits_sheavesOfSpace k f hf
  have h' : IsTruncatedMorphism k (sheafValueMap f V) := by
    unfold sheafValueMap
    exact (isTruncatedMorphism_ofEq_iff _ _ _).2 h
  exact (isTruncatedMorphism_spaces_iff _ k).1 h'

/-- **Equivalences of sheaves are detected on sections.** A morphism `f : F ⟶ G` of sheaves of
spaces is an equivalence exactly when `F(V) ⟶ G(V)` is an equivalence for every open subset `V`. -/
theorem isIso_homMk_iff_forall_isIso_sheafValueMap
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G} :
    IsIso (homMk f) ↔ ∀ V : Opens X, IsIso (homMk (sheafValueMap f V)) := by
  refine ⟨fun hf V ↦ ?_, fun hV ↦ ?_⟩
  · unfold sheafValueMap
    rw [isIso_homMk_ofEq_iff, ← SSet.mapHomotopyCategory_map_homMk]
    exact Functor.map_isIso _ (homMk f)
  have hι : IsIso (homMk (f.map (sheavesOfSpace X spaces.{u}).ι)) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2
      fun p ↦ ?_
    obtain ⟨V, rfl⟩ : ∃ V, posetOpVertex V = p := ⟨(nerveEquiv p).unop, ComposableArrows.ext₀ rfl⟩
    have h := hV V
    unfold sheafValueMap at h
    rw [isIso_homMk_ofEq_iff] at h
    exact h
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary
  have : IsIso ((mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι).map (homMk f)) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact hι
  exact ff.isIso_of_isIso_map (homMk f)

/-- **Monomorphisms of sheaves surjective on sections are equivalences.** A `(-1)`-truncated
morphism of sheaves of spaces which is surjective on the path components of the sections over every
open subset is an equivalence. -/
theorem isIso_homMk_of_surjective_mapπ₀
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsTruncatedMorphism (-1) f)
    (hs : ∀ V : Opens X, Function.Surjective (mapπ₀ (sheafSectionsMap f V))) :
    IsIso (homMk f) := by
  have hV (V : Opens X) : IsIso (homMk (sheafValueMap f V)) := by
    let : (spaces.vertexEquiv (sheafValue F V)).obj.KanComplex :=
      (spaces.vertexEquiv (sheafValue F V)).property
    let : (spaces.vertexEquiv (sheafValue G V)).obj.KanComplex :=
      (spaces.vertexEquiv (sheafValue G V)).property
    rw [← isTruncatedMorphism_neg_two_iff_isIso, isTruncatedMorphism_spaces_iff]
    exact isTruncatedKanMap_neg_two_of_neg_one_of_surjective_mapπ₀
      (hf.isTruncatedKanMap_sheafSectionsMap V) (hs V)
  exact isIso_homMk_iff_forall_isIso_sheafValueMap.2 hV

/-! ### Global sections as morphisms from a final sheaf -/

/-- The edge of a function space given by a cylinder. -/
private def functionSpaceCylinderEdge {D C : SSet.{u}} (H : D ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    {g₀ g₁ : D ⟶ C}
    (h₀ : ι₀ ≫ H = g₀) (h₁ : ι₁ ≫ H = g₁) :
    Edge (functionSpaceVertexEquiv D C g₀) (functionSpaceVertexEquiv D C g₁) :=
  Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry H))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_fst_eq, ← MonoidalClosed.curry_natural_left,
      ← h₀, (whiskerLeft_δ_eq D).1, Category.assoc])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_fst_eq, ← MonoidalClosed.curry_natural_left,
      ← h₁, (whiskerLeft_δ_eq D).2, Category.assoc])

private theorem functionSpaceCylinderEdge_map_edge {D C : SSet.{u}} (H : D ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    {g₀ g₁ : D ⟶ C} (h₀ : ι₀ ≫ H = g₀) (h₁ : ι₁ ≫ H = g₁) (x : D _⦋0⦌) :
    ((functionSpaceCylinderEdge H h₀ h₁).map (evalAtVertex x C)).edge =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ H) := by
  change (evalAtVertex x C).app _ (SSet.yonedaEquiv (MonoidalClosed.curry H)) = _
  rw [← SSet.yonedaEquiv_comp, comp_evalAtVertex, MonoidalClosed.uncurry_curry]

/-- An edge between objects of a full subcategory, from an edge of the ambient simplicial set. -/
private def fullSubcategoryEdge {C : SSet.{u}} {P : ObjectProperty C.HomotopyCategory}
    {x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌} (e : Edge x.val y.val) : Edge x y := by
  have he : e.edge ∈ (fullSubcategory C P).obj (op ⦋1⦌) := by
    intro v
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
      ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
    fin_cases i
    · have h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i; rfl
      change P (HomotopyCategory.mk (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge))
      rw [h₀]
      exact e.src_eq.symm ▸ (mem_fullSubcategory_obj_zero P x.val).1 x.property
    · have h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i; rfl
      change P (HomotopyCategory.mk (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge))
      rw [h₁]
      exact e.tgt_eq.symm ▸ (mem_fullSubcategory_obj_zero P y.val).1 y.property
  exact SSet.Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)

private theorem homMk_eq_eqToHom_of_edge {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y)
    (hy : x = y) (h : e.edge = C.σ 0 x) : homMk e = eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hy
  rw [show e = Edge.id x from Edge.ext h, HomotopyCategory.homMk_id, eqToHom_refl]

/-- **Global sections are morphisms from a final sheaf.** For every section `s` of a sheaf `G` over
`X` there is a morphism from a final sheaf to `G` whose component over `X` picks the path component
of `s`. -/
theorem exists_edge_isFinal_sheafSections_top
    (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (s : (sheafSections G ⊤) _⦋0⦌) :
    ∃ (c : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (_ : IsFinal _ c) (e : Edge c G)
      (p : (sheafSections c ⊤) _⦋0⦌), π₀.mk ((sheafSectionsMap e ⊤).app _ p) = π₀.mk s := by
  let K := nerve (Opens X)ᵒᵖ
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let g := sheafDiagram G
  let y := sheafValue G ⊤
  obtain ⟨pe, hpe⟩ := exists_edge_onePointSpace y s
  -- The constant family of the point `s`.
  let H₁ : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm pe.edge
  have h₁₀ : ι₀ ≫ H₁ = SSet.const (spaces.ofKan onePointSpace) := by
    rw [SSet.ι₀_snd_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _),
      ← SSet.stdSimplex.δ_one_eq_const, Category.assoc, pe.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have h₁₁ : ι₁ ≫ H₁ = SSet.const y := by
    rw [SSet.ι₁_snd_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _),
      ← SSet.stdSimplex.δ_zero_eq_const, Category.assoc, pe.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let e₁ := functionSpaceCylinderEdge H₁ h₁₀ h₁₁
  -- The restrictions from the whole space.
  let κ : (Functor.const (Opens X)ᵒᵖ).obj (op ⊤) ⟶ 𝟭 _ :=
    { app V := (homOfLE le_top).op
      naturality _ _ _ := Subsingleton.elim _ _ }
  let H₂ := nerveNatTransCylinder κ ≫ g
  have h₂₀ : ι₀ ≫ H₂ = SSet.const y := by
    change _ = SSet.const (g.app (op ⦋0⦌) (posetOpVertex ⊤))
    rw [← Category.assoc, ι₀_nerveNatTransCylinder, ← SSet.const_comp]
    refine congrArg (· ≫ g) ?_
    refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
    exact CategoryTheory.Functor.ext
      (F := (c : ComposableArrows (Opens X)ᵒᵖ n.len) ⋙ (Functor.const _).obj (op ⊤))
      (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have h₂₁ : ι₁ ≫ H₂ = g := by
    rw [← Category.assoc, ι₁_nerveNatTransCylinder]
    exact Category.id_comp g
  let e₂ := functionSpaceCylinderEdge H₂ h₂₀ h₂₁
  let e₃ := e₁.comp e₂
  -- The final sheaf.
  let c : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    sheafOfDiagram (SSet.const (spaces.ofKan onePointSpace.{u}))
      (isSheaf_const_of_isFinal isFinal_onePointSpace)
  have hc : IsFinal _ c := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ c).2 fun U ↦ by
    have h : (functionSpaceVertexEquiv _ _).symm c.val =
        SSet.const (spaces.ofKan onePointSpace) := Equiv.symm_apply_apply _ _
    rw [sheafEvaluation_app_vertex, h, const_app_vertex]
    exact isFinal_onePointSpace
  let E : Edge c G := fullSubcategoryEdge (e₃.ofEq rfl (Equiv.apply_symm_apply _ _))
  obtain ⟨p⟩ := nonempty_sheafSections_of_isFinal hc ⊤
  refine ⟨c, hc, E, p, ?_⟩
  let ev := evalAtVertex (posetOpVertex (⊤ : Opens X)) spaces.{u}
  have hcx : sheafValue c ⊤ = ev.app _ (functionSpaceVertexEquiv K _
      (SSet.const (spaces.ofKan onePointSpace.{u}))) := by
    rw [eval_functionSpaceVertex]
    exact congrArg (fun f : K ⟶ spaces.{u} ↦ f.app (op ⦋0⦌) (posetOpVertex ⊤))
      (Equiv.symm_apply_apply _ _)
  have hGy : sheafValue G ⊤ = ev.app _ (functionSpaceVertexEquiv K _ g) :=
    (eval_functionSpaceVertex g _).symm
  have hE := homMk_reindex (e := sheafValueMap E ⊤) (e' := e₃.map ev) hcx hGy rfl
  have h₃ : homMk (e₃.map ev) = homMk (e₁.map ev) ≫ homMk (e₂.map ev) :=
    (HomotopyCategory.homMk_comp_homMk ((Edge.compStruct e₁ e₂).map ev)).symm
  have hy₁ : ev.app _ (functionSpaceVertexEquiv K _ (SSet.const y)) = y := by
    rw [eval_functionSpaceVertex, const_app_vertex]
  have h₂ : homMk (e₂.map ev) = eqToHom (congrArg HomotopyCategory.mk (hy₁.trans hGy)) := by
    refine homMk_eq_eqToHom_of_edge _ (hy₁.trans hGy) ?_
    rw [functionSpaceCylinderEdge_map_edge, hy₁]
    have hcyl : CartesianMonoidalCategory.lift (SSet.const (posetOpVertex ⊤)) (𝟙 _) ≫
        nerveNatTransCylinder κ = SSet.const (posetOpVertex (⊤ : Opens X)) := by
      refine KSheafLocality.nerve_hom_ext_of_thin_apply fun t ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i <;> exact ComposableArrows.ext₀ rfl
    change SSet.yonedaEquiv ((CartesianMonoidalCategory.lift (SSet.const (posetOpVertex ⊤))
      (𝟙 _) ≫ nerveNatTransCylinder κ) ≫ g) = _
    rw [hcyl, SSet.const_comp]
    change spaces.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = spaces.{u}.map _ y
    rw [← SimplexCategory.eq_const_to_zero]
  have hp₁ : ev.app _ (functionSpaceVertexEquiv K _
      (SSet.const (spaces.ofKan onePointSpace.{u}))) = spaces.ofKan onePointSpace := by
    rw [eval_functionSpaceVertex, const_app_vertex]
  have h₁ := homMk_reindex (e := e₁.map ev) (e' := pe) hp₁ hy₁ (by
    rw [functionSpaceCylinderEdge_map_edge]
    change SSet.yonedaEquiv (CartesianMonoidalCategory.lift _ _ ≫
      CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm pe.edge) = _
    rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply])
  have hval : homMk (sheafValueMap E ⊤) =
      eqToHom (congrArg HomotopyCategory.mk (hcx.trans hp₁)) ≫ homMk pe := by
    rw [hE, h₃, h₂, h₁]
    simp
  have hsub : Subsingleton (π₀ (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := π₀.mk_surjective b
    rfl
  rw [← mapπ₀_mk, ← spacesπ₀_map_homMk, hval, Functor.map_comp]
  change spacesπ₀.map (homMk pe) (spacesπ₀.map
    (eqToHom (congrArg HomotopyCategory.mk (hcx.trans hp₁))) (π₀.mk p)) = _
  have hu : spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hcx.trans hp₁))) (π₀.mk p) =
      (π₀.mk (show (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj _⦋0⦌ from
        PUnit.unit)) := @Subsingleton.elim _ hsub _ _
  rw [hu, spacesπ₀_map_homMk, mapπ₀_mk, hpe]

/-! ### Points of pullbacks of sheaves -/

private theorem arrowCoherentSquare_comp {C D : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (φ : C ⟶ D) :
    arrowCoherentSquare (F ≫ (ihom (Δ[1] : SSet.{u})).map φ) = arrowCoherentSquare F ≫ φ := by
  rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, MonoidalClosed.uncurry_natural_right]
  simp only [Category.assoc]

private instance : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := by
  intro d
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Λ[2, 2] : SSet.{u + 1}).obj d)
  exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)

private theorem arrowEndpoint_postcomp_apply {C D : SSet.{u}} (i : Fin 2) (φ : C ⟶ D)
    {n : SimplexCategoryᵒᵖ} (x : ((ihom (Δ[1] : SSet.{u})).obj C).obj n) :
    (LeanFormalizations.Quasicategories.arrowEndpoint D i).app n
      (((ihom (Δ[1] : SSet.{u})).map φ).app n x) =
      φ.app n ((LeanFormalizations.Quasicategories.arrowEndpoint C i).app n x) :=
  ConcreteCategory.congr_hom
    (congr_app (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i φ) n) x

private theorem sheafValueMap_edge {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (V : Opens X) :
    (sheafValueMap f V).edge = (sheafEvaluation spaces.{u} V).app _ f.edge := rfl

/-- **Points of a pullback of sheaves.** Let `F` be a pullback square of sheaves of spaces, given as
a Cartesian edge of the arrow quasicategory. Over every open subset, the apex has a section as soon
as the two other corners have sections with images in the same path component of the base. -/
private theorem nonempty_sheafSections_of_isCartesianEdge
    {s v : ((ihom (Δ[1] : SSet.{u + 1})).obj (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) _⦋0⦌}
    (F : Edge s v)
    (hF : IsCartesianEdge (LeanFormalizations.Quasicategories.arrowEndpoint _ 1)
      (SSet.yonedaEquiv.symm F.edge)) (W : Opens X)
    (m : (sheafSections ((LeanFormalizations.Quasicategories.arrowEndpoint _ 0).app _ v) W) _⦋0⦌)
    (t : (sheafSections ((LeanFormalizations.Quasicategories.arrowEndpoint _ 1).app _ s) W) _⦋0⦌)
    (h : π₀.mk ((sheafSectionsMap (F.map (LeanFormalizations.Quasicategories.arrowEndpoint _ 1))
        W).app _ t) = π₀.mk ((sheafSectionsMap (arrowVertexEdge v) W).app _ m)) :
    Nonempty ((sheafSections ((LeanFormalizations.Quasicategories.arrowEndpoint _ 0).app _ s)
      W) _⦋0⦌) := by
  let ev := sheafEvaluation spaces.{u} W
  let FW := F.map ((ihom (Δ[1] : SSet.{u + 1})).map ev)
  have hFW : IsCartesianEdge (LeanFormalizations.Quasicategories.arrowEndpoint spaces.{u} 1)
      (SSet.yonedaEquiv.symm FW.edge) := by
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    have hc : SSet.yonedaEquiv.symm FW.edge =
        SSet.yonedaEquiv.symm F.edge ≫ (ihom (Δ[1] : SSet.{u + 1})).map ev :=
      (SSet.yonedaEquiv_symm_comp F.edge ((ihom (Δ[1] : SSet.{u + 1})).map ev)).symm
    rw [hc, arrowCoherentSquare_comp]
    exact (isLimitDiagram_sheavesOfSpace_spaces_iff _).1
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 hF) W
  have hvert (i : Fin 2)
      (x : ((ihom (Δ[1] : SSet.{u + 1})).obj (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) _⦋0⦌) :
      (LeanFormalizations.Quasicategories.arrowEndpoint spaces.{u} i).app _
        (((ihom (Δ[1] : SSet.{u + 1})).map ev).app _ x) =
        sheafValue ((LeanFormalizations.Quasicategories.arrowEndpoint _ i).app _ x) W :=
    (arrowEndpoint_postcomp_apply i ev x).trans (sheafEvaluation_app_vertex _ W)
  refine nonempty_vertex_of_isCartesianEdge_ofEq FW hFW (hvert 0 s) (hvert 1 s) (hvert 0 v)
    (hvert 1 v) (e₁ := sheafValueMap (F.map _) W) (e₂ := sheafValueMap (arrowVertexEdge v) W)
    ?_ ?_ t m h
  · rw [sheafValueMap_edge, Edge.map_edge, Edge.map_edge, Edge.map_edge]
    exact (arrowEndpoint_postcomp_apply 1 ev F.edge).symm
  · rw [sheafValueMap_edge]
    change ev.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, ← MonoidalClosed.uncurry_natural_right,
      ← SSet.yonedaEquiv_symm_comp]

/-! ### Local surjectivity -/

/-- A nonempty `(-1)`-truncated object of `spaces` is final. -/
theorem isFinal_of_isTruncatedObject_neg_one {y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject (-1) y) (hne : Nonempty ((spaces.vertexEquiv y).obj _⦋0⦌)) :
    IsFinal spaces.{u} y := by
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  let : Y.obj.KanComplex := Y.property
  change IsTruncatedObject (-1) (spaces.ofKan (KanCat.of Y.obj)) at hy
  rw [isTruncatedObject_spaces_iff, isHomotopyTruncated_neg_one_iff] at hy
  refine (isTruncatedObject_neg_two_iff_isFinal _).1 ?_
  change IsTruncatedObject (-2) (spaces.ofKan (KanCat.of Y.obj))
  rw [isTruncatedObject_spaces_iff]
  rcases hy with ⟨⟨hi⟩⟩ | h
  · obtain ⟨x⟩ := hne
    exact ((hi.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty)).app (op ⦋0⦌) x).elim
  · exact isHomotopyTruncated_neg_two_iff.2 h

/-- The sections over `V` of a `k`-truncated sheaf of spaces form a `k`-truncated space. -/
theorem isTruncatedObject_sheafValue {k : ℤ} {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hF : IsTruncatedObject k F) (V : Opens X) : IsTruncatedObject k (sheafValue F V) := by
  have h := (isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces V).isTruncatedObject_map
    finiteLimits_sheavesOfSpace k hF
  rw [sheafEvaluation_app_vertex] at h
  exact h

/-- The endpoint maps of the arrow quasicategory of sheaves of spaces. -/
local notation "shArrEnd" =>
  LeanFormalizations.Quasicategories.arrowEndpoint (sheavesOfSpace X spaces : SSet)

/-- The core of the local-to-global argument: a section of `G'` over `U₀` given by a morphism from a
final sheaf lifts along a monomorphism `f'` as soon as it lifts locally. -/
private theorem exists_lift_of_local {M' G' T : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {f' : Edge M' G'} (hf' : IsTruncatedMorphism (-1) f') (hT : IsFinal _ T) (σ : Edge T G')
    {U₀ : Opens X}
    (h : ∀ x ∈ U₀, ∃ (W : Opens X), W ≤ U₀ ∧ x ∈ W ∧ ∃ (m : (sheafSections M' W) _⦋0⦌)
      (t : (sheafSections T W) _⦋0⦌),
        π₀.mk ((sheafSectionsMap σ W).app _ t) = π₀.mk ((sheafSectionsMap f' W).app _ m)) :
    ∃ (m : (sheafSections M' U₀) _⦋0⦌) (t : (sheafSections T U₀) _⦋0⦌),
      π₀.mk ((sheafSectionsMap σ U₀).app _ t) = π₀.mk ((sheafSectionsMap f' U₀).app _ m) := by
  -- The pullback square of `f'` along `σ`.
  obtain ⟨sP, v, F, hF, hs, hv₀, hv₁, hσv, hψF⟩ : ∃ (sP v : ((ihom (Δ[1] : SSet.{u + 1})).obj
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) _⦋0⦌)
      (F : Edge sP v), IsCartesianEdge (shArrEnd 1) (SSet.yonedaEquiv.symm F.edge) ∧
        (shArrEnd 1).app _ sP = T ∧ (shArrEnd 0).app _ v = M' ∧ (shArrEnd 1).app _ v = G' ∧
          (arrowVertexEdge v).edge = f'.edge ∧ (F.map (shArrEnd 1)).edge = σ.edge := by
    let v := LeanFormalizations.Quasicategories.arrowVertexOfEdge f'
    have hv₁ : (shArrEnd 1).app _ v = G' :=
      LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one f'
    obtain ⟨F, hF₀, hF₁, hF⟩ := isCartesianFibration_arrowTarget_sheavesOfSpace_spaces.2
      (SSet.yonedaEquiv.symm σ.edge) (SSet.const v) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
          Equiv.apply_symm_apply, σ.tgt_eq, hv₁])
    have hFv : ((ihom (Δ[1] : SSet.{u + 1})).obj (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).δ 0
        (SSet.yonedaEquiv F) = v := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hF₀, SSet.yonedaEquiv_const]
    refine ⟨_, v, Edge.mk (SSet.yonedaEquiv F) rfl hFv, ?_, ?_,
      LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero _, hv₁, ?_, ?_⟩
    · change IsCartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv F))
      rwa [Equiv.symm_apply_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hF₁,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, σ.src_eq]
    · rw [arrowVertexEdge_eq_evaluatedEdge]
      exact LeanFormalizations.Quasicategories.evaluatedEdge_arrowVertexOfEdge_edge f'
    · change SSet.yonedaEquiv (F ≫ shArrEnd 1) = σ.edge
      rw [hF₁, Equiv.apply_symm_apply]
  subst hs hv₀ hv₁
  obtain rfl : arrowVertexEdge v = f' := Edge.ext hσv
  obtain rfl : F.map (shArrEnd 1) = σ := Edge.ext hψF
  let P := (shArrEnd 0).app _ sP
  -- The apex is a subterminal sheaf.
  have hmono := ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
    hF).isTruncatedMorphism_of_pullback (k := -1) (by rwa [edgeMap_target F])
  rw [edgeMap_source F] at hmono
  have hfin (U : Opens X) (hne : Nonempty ((sheafSections P U) _⦋0⦌)) :
      IsFinal spaces.{u} (sheafValue P U) := by
    have hTU : IsFinal spaces.{u} (sheafValue ((shArrEnd 1).app _ sP) U) := by
      have := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ _).1 hT U
      rw [sheafEvaluation_app_vertex] at this
      exact this
    have hmU : IsTruncatedMorphism (-1) (sheafValueMap (arrowVertexEdge sP) U) := by
      unfold sheafValueMap
      exact (isTruncatedMorphism_ofEq_iff _ _ _).2
        ((isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces U).isTruncatedMorphism_map
          finiteLimits_sheavesOfSpace (-1) _ hmono)
    exact isFinal_of_isTruncatedObject_neg_one ((isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal _).2 hTU).mono (by norm_num)) _).2 hmU) hne
  -- The sections of the apex form a covering sieve, so the apex has a section over `U₀`.
  let S : Set (Opens X) := {U | U ≤ U₀ ∧ Nonempty ((sheafSections P U) _⦋0⦌)}
  have hS : IsCoveringSieve U₀ S := by
    refine ⟨fun a b hba ha ↦ ⟨hba.trans ha.1, ha.2.map fun q ↦
      (sheafSectionsRestriction P hba).app _ q⟩, fun U hU ↦ hU.1, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hxW, m, t, hmt⟩ := h x hx
    have hne : Nonempty ((sheafSections P W) _⦋0⦌) :=
      nonempty_sheafSections_of_isCartesianEdge F hF W m t hmt
    exact Set.mem_iUnion₂.2 ⟨W, ⟨hW, hne⟩, hxW⟩
  have hl : IsLimitDiagram (posetCone (· ∈ S) U₀ ≫ sheafDiagram P) :=
    isSheaf_sheafDiagram P U₀ S hS
  have hbase (y : (nerve (posetSubBelow (· ∈ S) U₀)ᵒᵖ) _⦋0⦌) : IsTruncatedObject (-2)
      ((simplicialJoinInr _ _ ≫ posetCone (· ∈ S) U₀ ≫ sheafDiagram P).app (op ⦋0⦌) y) := by
    let V := (nerveEquiv y).unop
    have hy : (nerveMap (posetSubBelowIncl (· ∈ S) U₀)).app (op ⦋0⦌) y = posetOpVertex V.1 :=
      ComposableArrows.ext₀ rfl
    have h' : (simplicialJoinInr _ _ ≫ posetCone (· ∈ S) U₀ ≫ sheafDiagram P).app (op ⦋0⦌) y =
        sheafValue P V.1 := by
      rw [posetCone_inr_assoc]
      exact congrArg ((sheafDiagram P).app (op ⦋0⦌)) hy
    rw [h']
    exact (isTruncatedObject_neg_two_iff_isFinal _).2 (hfin V.1 V.2.2.2)
  have hap := hl.isTruncatedObject hbase
  have happ : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ posetCone (· ∈ S) U₀ ≫ sheafDiagram P) =
      sheafValue P U₀ := by
    rw [posetCone_inl_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  rw [happ] at hap
  obtain ⟨q⟩ := nonempty_vertex_of_isFinal_spaces ((isTruncatedObject_neg_two_iff_isFinal _).1 hap)
  have hsq : homMk (F.map (LeanFormalizations.Quasicategories.arrowEndpoint
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) 0)) ≫ homMk (arrowVertexEdge v) =
      homMk (arrowVertexEdge sP) ≫ homMk (F.map (LeanFormalizations.Quasicategories.arrowEndpoint
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) 1)) := by
    rw [arrowVertexEdge_eq_evaluatedEdge, arrowVertexEdge_eq_evaluatedEdge]
    exact arr_square F
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    (homMk (arrowVertexEdge sP) ≫ homMk (F.map (LeanFormalizations.Quasicategories.arrowEndpoint
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) 1)))
  refine ⟨(sheafSectionsMap (F.map _) U₀).app _ q,
    (sheafSectionsMap (arrowVertexEdge sP) U₀).app _ q, ?_⟩
  exact ((mapπ₀_mk _ _).symm.trans (congrArg _ (mapπ₀_mk _ q).symm)).trans
    ((mapπ₀_sheafSectionsMap_comp he.symm U₀ (π₀.mk q)).trans
      ((mapπ₀_sheafSectionsMap_comp (hsq.trans he.symm) U₀ (π₀.mk q)).symm.trans
        ((congrArg _ (mapπ₀_mk _ q)).trans (mapπ₀_mk _ _))))


/-- Restriction along `U ≤ U` is the identity on path components. -/
private theorem mapπ₀_sheafSectionsRestriction_refl
    (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (U : Opens X)
    (c : π₀ (sheafSections G U)) : mapπ₀ (sheafSectionsRestriction G (le_refl U)) c = c := by
  have h : sheafRestriction G (le_refl U) = Edge.id _ := by
    apply Edge.ext
    change (sheafDiagram G).app _ (nerve.edgeMk (homOfLE (le_refl U)).op).edge =
      spaces.{u}.σ 0 ((sheafDiagram G).app _ (posetOpVertex U))
    rw [← SSet.σ_naturality_apply]
    congr 1
    exact (nerve.edgeMk_edge _).trans ((congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _)).trans
      (nerve.σ₀_mk₀_eq (op U)).symm)
  change mapπ₀ (spacesHom (sheafRestriction G (le_refl U))).hom c = c
  rw [h, spacesHom_id]
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  rfl

private theorem sheafEvaluation_infSheaves (V U : Opens X) :
    infSheaves V spaces.{u} ≫ sheafEvaluation spaces.{u} U =
      sheafEvaluation spaces.{u} (U ⊓ V) := by
  change (sheavesOfSpace X spaces.{u}).ι ≫ infPre V spaces.{u} ≫ evalAtVertex _ _ = _
  rw [pre_app_comp_evalAtVertex]
  rfl

private theorem sheafSectionsMap_infSheaves (V : Opens X)
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G) (U : Opens X) :
    sheafSectionsMap (f.map (infSheaves V spaces.{u})) U = sheafSectionsMap f (U ⊓ V) := by
  have h : sheafValueMap (f.map (infSheaves V spaces.{u})) U = sheafValueMap f (U ⊓ V) := by
    apply Edge.ext
    change (sheafEvaluation spaces.{u} U).app _ ((infSheaves V spaces.{u}).app _ f.edge) =
      (sheafEvaluation spaces.{u} (U ⊓ V)).app _ f.edge
    rw [← sheafEvaluation_infSheaves V U]
    rfl
  exact congrArg (fun e ↦ (spacesHom e).hom) h

private theorem sheafSectionsRestriction_infSheaves (V : Opens X)
    (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) {W U : Opens X} (h : W ≤ U) :
    sheafSectionsRestriction ((infSheaves V spaces.{u}).app _ G) h =
      sheafSectionsRestriction G (inf_le_inf_right V h) := by
  have e : sheafRestriction ((infSheaves V spaces.{u}).app _ G) h =
      sheafRestriction G (inf_le_inf_right V h) := by
    apply Edge.ext
    change (nerveMap (infOrderHom V).monotone.functor.op ≫ sheafDiagram G).app _
      (nerve.edgeMk (homOfLE h).op).edge =
        (sheafDiagram G).app _ (nerve.edgeMk (homOfLE (inf_le_inf_right V h)).op).edge
    rw [NatTrans.comp_app]
    exact congrArg ((sheafDiagram G).app _)
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  exact congrArg (fun e ↦ (spacesHom e).hom) e

private theorem isLeftExact_infSheaves (V : Opens X) : IsLeftExact (infSheaves V spaces.{u}) :=
  (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOfSpace X admitsFiniteColimits_op_spaces) _).2
      fun _ _ q hq ↦ (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces
        _).2 fun U ↦ by
    rw [Category.assoc, sheafEvaluation_infSheaves]
    exact (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces q).1 hq _

/-- **π₀-surjectivity of monomorphisms of sheaves is local.** Let `f : F ⟶ G` be a `(-1)`-truncated
morphism of sheaves of spaces and let `c` be a path component of the sections of `G` over `V`. If
every point of `V` has an open neighborhood `W ⊆ V` over which the restriction of `c` comes from a
section of `F`, then `c` itself comes from a section of `F` over `V`. -/
theorem IsTruncatedMorphism.mem_range_mapπ₀_of_local
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsTruncatedMorphism (-1) f) {V : Opens X} (c : π₀ (sheafSections G V))
    (h : ∀ x ∈ V, ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction G hWV) c ∈ Set.range (mapπ₀ (sheafSectionsMap f W))) :
    c ∈ Set.range (mapπ₀ (sheafSectionsMap f V)) := by
  obtain ⟨s₀, rfl⟩ := π₀.mk_surjective c
  have hf' : IsTruncatedMorphism (-1) (f.map (infSheaves V spaces.{u})) :=
    (isLeftExact_infSheaves V).isTruncatedMorphism_map finiteLimits_sheavesOfSpace (-1) f hf
  let s' : (sheafSections ((infSheaves V spaces.{u}).app _ G) ⊤) _⦋0⦌ :=
    (sheafSectionsRestriction G (inf_le_right : ⊤ ⊓ V ≤ V)).app _ s₀
  obtain ⟨T, hT, σ, p, hp⟩ := exists_edge_isFinal_sheafSections_top _ s'
  have hσ (W : Opens X) (t : (sheafSections T W) _⦋0⦌) :
      π₀.mk ((sheafSectionsMap σ W).app _ t) =
        mapπ₀ (sheafSectionsRestriction G (inf_le_right : W ⊓ V ≤ V)) (π₀.mk s₀) := by
    have hTW : IsFinal spaces.{u} (sheafValue T W) := by
      have := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ _).1 hT W
      rw [sheafEvaluation_app_vertex] at this
      exact this
    have := subsingleton_π₀_of_isFinal_spaces hTW
    have ht : π₀.mk t = mapπ₀ (sheafSectionsRestriction T (le_top : W ≤ ⊤)) (π₀.mk p) :=
      Subsingleton.elim _ _
    rw [← mapπ₀_mk, ht, mapπ₀_sheafSectionsMap_restriction σ le_top, mapπ₀_mk, hp,
      sheafSectionsRestriction_infSheaves]
    exact (congrArg (mapπ₀ _) (mapπ₀_mk _ s₀).symm).trans
      (mapπ₀_sheafSectionsRestriction_comp _ _ _)
  obtain ⟨m, t, hmt⟩ := exists_lift_of_local hf' hT σ (U₀ := V) fun x hx ↦ by
    obtain ⟨W, hWV, hxW, d, hd⟩ := h x hx
    obtain ⟨m₀, rfl⟩ := π₀.mk_surjective d
    obtain ⟨t⟩ := nonempty_sheafSections_of_isFinal hT W
    refine ⟨W, hWV, hxW, (sheafSectionsRestriction F (inf_le_left : W ⊓ V ≤ W)).app _ m₀, t, ?_⟩
    rw [hσ, sheafSectionsMap_infSheaves]
    exact (mapπ₀_sheafSectionsRestriction_comp inf_le_left hWV _).symm.trans
      ((congrArg (mapπ₀ (sheafSectionsRestriction G inf_le_left)) hd.symm).trans
        ((mapπ₀_sheafSectionsMap_restriction f inf_le_left (π₀.mk m₀)).symm.trans
          ((congrArg _ (mapπ₀_mk _ _)).trans (mapπ₀_mk _ _))))
  let m' : (sheafSections F (V ⊓ V)) _⦋0⦌ := m
  have e₁ : (sheafSectionsMap (f.map (infSheaves V spaces.{u})) V).app _ m =
      (sheafSectionsMap f (V ⊓ V)).app _ m' := by
    rw [sheafSectionsMap_infSheaves]
    rfl
  have hmt' : π₀.mk ((sheafSectionsMap f (V ⊓ V)).app _ m') =
      mapπ₀ (sheafSectionsRestriction G (inf_le_right : V ⊓ V ≤ V)) (π₀.mk s₀) :=
    (congrArg π₀.mk e₁).symm.trans (hmt.symm.trans (hσ V t))
  refine ⟨mapπ₀ (sheafSectionsRestriction F (le_inf le_rfl le_rfl : V ≤ V ⊓ V)) (π₀.mk m'), ?_⟩
  refine (mapπ₀_sheafSectionsMap_restriction f _ (π₀.mk m')).trans ?_
  refine (congrArg (mapπ₀ (sheafSectionsRestriction G (le_inf le_rfl le_rfl : V ≤ V ⊓ V)))
    ((mapπ₀_mk _ m').trans hmt')).trans ?_
  exact (mapπ₀_sheafSectionsRestriction_comp _ _ _).trans
    (mapπ₀_sheafSectionsRestriction_refl G V _)

/-! ### Classes of points along morphisms of cones -/

section ConeEdges

open LeanFormalizations.Quasicategories (simplicialJoinStdIso leftAnodyneExtensions
  leftAnodyneExtensions_simplicialJoinInl_point isLeftCofinal_of_leftAnodyne)

variable {S : SSet.{u + 1}}

/-- The cone at the first vertex of `(Δ⁰ ⋆ Δ⁰) ⋆ S`. -/
private abbrev coneEdgeι₀ (S : SSet.{u + 1}) :
    simplicialLeftCone S ⟶ simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) S :=
  simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 S)

/-- The cone at the second vertex of `(Δ⁰ ⋆ Δ⁰) ⋆ S`. -/
private abbrev coneEdgeι₁ (S : SSet.{u + 1}) :
    simplicialLeftCone S ⟶ simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) S :=
  simplicialJoinBifunctor.map (simplicialJoinInr _ _ ×ₘ 𝟙 S)

/-- The edge between the two cone points of `(Δ⁰ ⋆ Δ⁰) ⋆ S`. -/
private abbrev coneEdgeApex (S : SSet.{u + 1}) :
    (Δ[1] : SSet.{u + 1}) ⟶ simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) S :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinInl _ S

private theorem point_coneEdgeι₀ :
    simplicialLeftConePoint.app S ≫ coneEdgeι₀ S = SSet.stdSimplex.δ 1 ≫ coneEdgeApex S := by
  have h : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] =
      SSet.stdSimplex.δ 1 ≫ (simplicialJoinStdIso 0 0).inv :=
    (Iso.eq_comp_inv _).2 joinPoints_src
  change simplicialJoinInl (Δ[0] : SSet.{u + 1}) S ≫ simplicialJoinBifunctor.map
    (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 S) = _
  rw [simplicialJoinInl_naturality, h, Category.assoc]

private theorem point_coneEdgeι₁ :
    simplicialLeftConePoint.app S ≫ coneEdgeι₁ S = SSet.stdSimplex.δ 0 ≫ coneEdgeApex S := by
  have h : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] =
      SSet.stdSimplex.δ 0 ≫ (simplicialJoinStdIso 0 0).inv :=
    (Iso.eq_comp_inv _).2 joinPoints_tgt
  change simplicialJoinInl (Δ[0] : SSet.{u + 1}) S ≫ simplicialJoinBifunctor.map
    (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 S) = _
  rw [simplicialJoinInl_naturality, h, Category.assoc]

private theorem base_coneEdgeι (f : (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin Δ[0] Δ[0]) :
    simplicialLeftConeDiagram.app S ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 S) =
      simplicialJoinInr _ S := by
  change simplicialJoinInr (Δ[0] : SSet.{u + 1}) S ≫ _ = _
  rw [simplicialJoinInr_naturality, Category.id_comp]

private theorem leftAnodyneExtensions_coneEdgePoint :
    leftAnodyneExtensions (simplicialLeftConePoint.app S ≫ coneEdgeι₀ S) := by
  have h : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) S ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1})
          (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 S) =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1})
        (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u + 1}) S) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinAssociator _ _ S).inv := by
    rw [Iso.eq_comp_inv]
    have h₁ := LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator
      (Δ[0] : SSet.{u + 1}) Δ[0] S
    have h₂ := LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
      (𝟙 (Δ[0] : SSet.{u + 1})) (LeanFormalizations.Quasicategories.simplicialJoinInr
        (Δ[0] : SSet.{u + 1}) S)
    rw [Category.id_comp] at h₂
    rw [Category.assoc, h₁, h₂]
  change leftAnodyneExtensions (LeanFormalizations.Quasicategories.simplicialJoinInl
    (Δ[0] : SSet.{u + 1}) S ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1})
        (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 S))
  rw [h]
  intro _ _ f hf
  have := leftAnodyneExtensions_simplicialJoinInl_point
    (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u + 1}) S) _ hf
  infer_instance

/-- A morphism of cones `q₀ ⟶ q₁` of spaces, given as a map `κ` on `(Δ⁰ ⋆ Δ⁰) ⋆ S` with apex edge
`α`, sends a point corresponding to `g` under `q₀` to a point corresponding to `g` under `q₁`. -/
private theorem Corresponds.coneEdge {A A' Y : KanCat.{u}}
    {q₀ q₁ : simplicialLeftCone S ⟶ spaces.{u}}
    (κ : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) S ⟶ spaces.{u})
    (h₀ : coneEdgeι₀ S ≫ κ = q₀) (h₁ : coneEdgeι₁ S ≫ κ = q₁)
    (α : SSet.Edge (spaces.ofKan A) (spaces.ofKan A'))
    (hα : coneEdgeApex S ≫ κ = SSet.yonedaEquiv.symm α.edge)
    (hA : simplicialLeftConePoint.app S ≫ q₀ = at' A)
    (hY : simplicialLeftConeDiagram.app S ≫ q₀ = at' Y)
    {a : (Δ[0] : SSet.{u + 1}) ⟶ lifted A} {g : S ⟶ lifted Y} (h : Corresponds q₀ a g) :
    Corresponds q₁ (a ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom α).hom) g := by
  obtain ⟨t, ht, htp, htb⟩ := h
  have hres := (isLeftCofinal_of_leftAnodyne leftAnodyneExtensions_coneEdgePoint
    ).hasSimplicialHomotopyInverse_restriction hproj κ
  have hP : (simplicialLeftConePoint.app S ≫ coneEdgeι₀ S) ≫ κ = at' A := by
    rw [Category.assoc, h₀, hA]
  obtain ⟨T, hT, hTP⟩ := exists_section_of_restrict hres (s := family a)
    ((family_over a).trans hP.symm)
  rw [hP] at hTP
  have hT₀ : SectionHomotopic proj q₀ (coneEdgeι₀ S ≫ T) t := by
    refine sectionHomotopic_of_restrict hproj (point_restriction q₀)
      (by rw [Category.assoc, hT, h₀]) ht ?_
    rw [hA, ← Category.assoc]
    exact hTP.trans hproj (htp.symm hproj)
  have hTB : SectionHomotopic proj (at' Y)
      (simplicialLeftConeDiagram.app S ≫ coneEdgeι₁ S ≫ T) (family g) := by
    have h₂ := hT₀.restrict (simplicialLeftConeDiagram.app S) rfl
    rw [hY, ← Category.assoc, base_coneEdgeι] at h₂
    rw [← Category.assoc, base_coneEdgeι]
    exact h₂.trans hproj htb
  let l : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Pointed :=
    CartesianMonoidalCategory.snd _ _ ≫ coneEdgeApex S ≫ T
  have hl : l ≫ proj = CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm α.edge := by
    simp only [l, Category.assoc, hT]
    rw [← hα]
    rfl
  have hl₀ : SSet.ι₀ ≫ l = (simplicialLeftConePoint.app S ≫ coneEdgeι₀ S) ≫ T := by
    rw [point_coneEdgeι₀]
    simp only [l, ← Category.assoc, const_ι₀]
  have hl₁ : SSet.ι₁ ≫ l = simplicialLeftConePoint.app S ≫ coneEdgeι₁ S ≫ T := by
    rw [show simplicialLeftConePoint.app S ≫ coneEdgeι₁ S ≫ T =
      (simplicialLeftConePoint.app S ≫ coneEdgeι₁ S) ≫ T from (Category.assoc _ _ _).symm,
      point_coneEdgeι₁]
    simp only [l, ← Category.assoc, const_ι₁]
  have htr := family_transport α a hl (by rw [hl₀]; exact hTP)
  rw [hl₁] at htr
  exact ⟨coneEdgeι₁ S ≫ T, by rw [Category.assoc, hT, h₁], htr, hTB⟩

variable {K : SSet.{u}} (j : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ S)

/-- **Classes of points along a morphism of cones.** Let `κ` on `(Δ⁰ ⋆ Δ⁰) ⋆ S` be a morphism from
a cone `q₀` of spaces to a cone `q₁` over the same constant diagram, with apex edge `α`. Then the
class of the image of a point under `α` is the class of the point. -/
private theorem conePointClass_coneEdge {a a' y : spaces.{u} _⦋0⦌}
    {q₀ q₁ : simplicialLeftCone S ⟶ spaces.{u}}
    (ha₀ : simplicialLeftConePoint.app S ≫ q₀ = SSet.const a)
    (hy₀ : simplicialLeftConeDiagram.app S ≫ q₀ = SSet.const y)
    (ha₁ : simplicialLeftConePoint.app S ≫ q₁ = SSet.const a')
    (hy₁ : simplicialLeftConeDiagram.app S ≫ q₁ = SSet.const y)
    (κ : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) S ⟶ spaces.{u})
    (h₀ : coneEdgeι₀ S ≫ κ = q₀) (h₁ : coneEdgeι₁ S ≫ κ = q₁) (α : SSet.Edge a a')
    (hα : coneEdgeApex S ≫ κ = SSet.yonedaEquiv.symm α.edge)
    (c : SSet.π₀ (spaces.vertexEquiv a).obj) :
    conePointClass j q₁ ha₁ hy₁ (SSet.mapπ₀ (spacesHom α).hom c) =
      conePointClass j q₀ ha₀ hy₀ c := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective a
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  obtain ⟨A', rfl⟩ := spaces.vertexEquiv.symm.surjective a'
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨g, hg, hg'⟩ := exists_conePointClass_eq j q₀ ha₀ hy₀ p
  have h := hg.coneEdge (A := A) (A' := A') (Y := Y) κ h₀ h₁ α hα (const_vertexEquiv ha₀)
    (const_vertexEquiv hy₀)
  have h₂ : vertexMap (A := A) p ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom α).hom =
      vertexMap (A := A') ((spacesHom α).hom.app (op ⦋0⦌) p) := SSet.const_comp _ _
  rw [hg', SSet.mapπ₀_mk]
  exact conePointClass_eq j q₁ ha₁ hy₁ (h₂ ▸ h)

/-- The class of a point of the constant cone with identity legs is the constant class. -/
private theorem conePointClass_const {y : spaces.{u} _⦋0⦌}
    (ha : simplicialLeftConePoint.app S ≫ SSet.const y = SSet.const y)
    (hy : simplicialLeftConeDiagram.app S ≫ SSet.const y = SSet.const y)
    (p : (spaces.vertexEquiv y).obj _⦋0⦌) :
    conePointClass j (SSet.const y) ha hy (SSet.π₀.mk p) = simplicialMapClass (SSet.const p) := by
  refine conePointClass_eq j _ ha hy ⟨SSet.stdSimplex.isTerminalObj₀.from _ ≫ family (vertexMap p),
    ?_, ?_, ?_⟩
  · rw [Category.assoc, family_over, SSet.comp_const]
    exact (const_vertexEquiv rfl).symm
  · rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
    exact SectionHomotopic.refl (family_over _)
  · have e₁ : simplicialLeftConeDiagram.app S ≫
        SSet.stdSimplex.isTerminalObj₀.from (simplicialLeftCone S) =
          SSet.stdSimplex.isTerminalObj₀.from S := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have e₂ : SSet.stdSimplex.isTerminalObj₀.from S ≫ vertexMap p =
        liftMap (Y := spaces.vertexEquiv y) j (SSet.const p) := by
      have e : (SSet.uliftFunctor.{u + 1, u}).map (SSet.const (X := K) p) =
          SSet.const (ULift.up p) := rfl
      exact (SSet.comp_const _ _).trans ((SSet.comp_const _ _).symm.trans
        (congrArg (j.inv ≫ ·) e.symm))
    rw [← Category.assoc, comp_family, e₁, e₂]
    exact SectionHomotopic.refl (family_over _)

end ConeEdges

/-! ### The constant spheres -/

section Spheres

variable {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {j : ℕ}
  {q : simplicialLeftCone (∂Δ[j + 1] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}

private theorem surjective_of_ofEq {M A a : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hA : A = a) (e : Edge M A)
    (h : ∀ V, Function.Surjective (mapπ₀ (sheafSectionsMap (e.ofEq rfl hA) V))) (V : Opens X) :
    Function.Surjective (mapπ₀ (sheafSectionsMap e V)) := by
  subst hA
  exact h V

private theorem exists_comp_ofEq {C : SSet.{u}} {M A a B b : C _⦋0⦌} (hA : A = a) (hB : B = b)
    (e₁ : Edge M A) (e₂ : Edge B A) (s : HomotopyCategory.mk B ⟶ HomotopyCategory.mk M)
    (h : s ≫ homMk e₁ = homMk e₂) :
    ∃ s' : HomotopyCategory.mk b ⟶ HomotopyCategory.mk M,
      s' ≫ homMk (e₁.ofEq rfl hA) = homMk (e₂.ofEq hB hA) := by
  subst hA hB
  exact ⟨s, h⟩

/-- **The constant spheres.** There is a map from the identity of `F` to the evaluation `ev` in the
slice over `F` whose underlying map `F ⟶ a` sends a section `b` over `W` to a section of `a` whose
sphere is homotopic to the constant sphere at `b`. -/
private theorem exists_constantSpheres
    (ha : simplicialLeftConePoint.app _ ≫ q =
      SSet.const (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)))
    (hF : simplicialLeftConeDiagram.app _ ≫ q = SSet.const F) (hlim : IsLimitDiagram q) :
    ∃ κ : Edge (overcategoryVertex (Edge.id F)) (overcategoryVertex (sphereEvaluation q hF)),
      ∀ (W : Opens X) (b : (sheafSections F W) _⦋0⦌),
        sphereClass q ha hF W (π₀.mk ((sheafSectionsMap ((κ.map (simplicialOvercategoryProjection
          _)).ofEq (simplicialOvercategoryProjection_overcategoryVertex _)
            (simplicialOvercategoryProjection_overcategoryVertex _)) W).app _ b)) =
          simplicialMapClass (SSet.const b) := by
  let S := (∂Δ[j + 1] : SSet.{u + 1})
  let Sh := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let p : S ⟶ Sh := simplicialJoinInr _ _ ≫ q
  have hp : p = SSet.const F := hF
  let c₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) S ⟶ Sh := SSet.const F
  have hc₀ : simplicialJoinInr _ _ ≫ c₀ = p := by rw [hp]; exact SSet.comp_const _ _
  let v := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let v₀ := (simplicialOvercategoryVertexEquiv p).symm ⟨c₀, hc₀⟩
  obtain ⟨e₁, he₀, he₁⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hlim v₀
  let e : Edge v₀ v := Edge.mk e₁ he₀ he₁
  -- The morphism of cones from the constant cone to `q`.
  let K := (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
  have hK (i : Fin 2) (x : (simplicialOvercategory p) _⦋0⦌)
      (hx : SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm x) :
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ i ×ₘ 𝟙 S) ≫ K =
        (simplicialOvercategoryVertexEquiv p x).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← hx,
      simplicialOvercategoryHomEquiv_naturality]
  have hK₀ : simplicialJoinBifunctor.map (SSet.stdSimplex.δ 1 ×ₘ 𝟙 S) ≫ K = c₀ :=
    (hK 1 v₀ e.δ_one_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply])
  have hK₁ : simplicialJoinBifunctor.map (SSet.stdSimplex.δ 0 ×ₘ 𝟙 S) ≫ K = q :=
    (hK 0 v e.δ_zero_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply])
  have hKapex : simplicialJoinInl _ S ≫ K =
      SSet.yonedaEquiv.symm e.edge ≫ simplicialOvercategoryProjection p :=
    (simplicialOvercategoryProjection_homEquiv p _).symm
  -- Its restriction to the last vertex of the sphere is the edge `κ`.
  let i : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const (boundaryLastVertex j)
  have hi : i ≫ p = SSet.const F := by rw [hp]; exact SSet.comp_const _ _
  let R := simplicialOvercategoryRestrict i hi
  have hR (x : (simplicialOvercategory p) _⦋0⦌) :
      (simplicialOvercategoryVertexEquiv (SSet.const F) (R.app _ x)).val =
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ i) ≫ (simplicialOvercategoryVertexEquiv p x).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_restrict]
  have h₀ : R.app _ v₀ = overcategoryVertex (Edge.id F) := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const F)).injective
    apply Subtype.ext
    rw [hR, simplicialOvercategoryVertexEquiv_overcategoryVertex, Equiv.apply_symm_apply]
    change _ ≫ SSet.const F = _
    rw [SSet.comp_const, ← Iso.inv_comp_eq, SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change Sh.map _ F = Sh.map _ F
    have hc (f g : ⦋1⦌ ⟶ ⦋0⦌) : f = g :=
      (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm
    exact congrArg (fun f ↦ Sh.map f F) (Quiver.Hom.unop_inj (hc _ _))
  have h₁ : R.app _ v = overcategoryVertex (sphereEvaluation q hF) := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const F)).injective
    apply Subtype.ext
    rw [hR, simplicialOvercategoryVertexEquiv_overcategoryVertex, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
      (yonedaEquiv_symm_sphereEvaluation_edge q hF)).symm
    rw [sphereEvaluationEdge]
    exact (Iso.hom_inv_id_assoc _ _).symm.trans (Category.assoc _ _ _).symm
  refine ⟨(e.map R).ofEq h₀ h₁, fun W b ↦ ?_⟩
  have hX : ((((e.map R).ofEq h₀ h₁).map (simplicialOvercategoryProjection _)).ofEq
      (simplicialOvercategoryProjection_overcategoryVertex _)
      (simplicialOvercategoryProjection_overcategoryVertex _)).edge =
        (simplicialOvercategoryProjection p).app _ e.edge :=
    ConcreteCategory.congr_hom (congr_app (simplicialOvercategoryRestrict_projection i hi)
      (op ⦋1⦌)) e.edge
  generalize ((((e.map R).ofEq h₀ h₁).map (simplicialOvercategoryProjection _)).ofEq
      (simplicialOvercategoryProjection_overcategoryVertex _)
      (simplicialOvercategoryProjection_overcategoryVertex _)) = κ' at hX ⊢
  let Ev : Sh ⟶ spaces.{u} :=
    (sheavesOfSpace X spaces.{u}).ι ≫ evalAtVertex (posetOpVertex W) spaces.{u}
  let K' := simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 S) ≫ K
  have js₀ : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ 1 := joinPoints_src
  have js₁ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ 0 := joinPoints_tgt
  have hι₀ : coneEdgeι₀ S ≫ K' = c₀ := by
    have h : simplicialJoinBifunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 S) ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 S) =
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ 1 ×ₘ 𝟙 S) := by
      rw [← Functor.map_comp, prod_comp, Category.comp_id, js₀]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ K) h).trans hK₀)
  have hι₁ : coneEdgeι₁ S ≫ K' = q := by
    have h : simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 S) ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 S) =
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ 0 ×ₘ 𝟙 S) := by
      rw [← Functor.map_comp, prod_comp, Category.comp_id, js₁]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ K) h).trans hK₁)
  have hapex : coneEdgeApex S ≫ K' = simplicialJoinInl _ S ≫ K := by
    simp only [K', coneEdgeApex, Category.assoc]
    rw [← Category.assoc (simplicialJoinInl _ S), simplicialJoinInl_naturality, Category.assoc,
      Iso.inv_hom_id_assoc]
  have hα : coneEdgeApex S ≫ K' ≫ Ev =
      SSet.yonedaEquiv.symm (sheafValueMap κ' W).edge := by
    rw [sheafValueMap_edge, hX, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      ← Category.assoc, hapex, ← Category.assoc, hKapex]
    rfl
  have hconst (q₀ : simplicialLeftCone S ⟶ spaces.{u})
      (hq₀ : q₀ = SSet.const ((sheafDiagram F).app (op ⦋0⦌) (posetOpVertex W)))
      (ha₀ : simplicialLeftConePoint.app S ≫ q₀ =
        SSet.const ((sheafDiagram F).app (op ⦋0⦌) (posetOpVertex W)))
      (hy₀ : simplicialLeftConeDiagram.app S ≫ q₀ =
        SSet.const ((sheafDiagram F).app (op ⦋0⦌) (posetOpVertex W))) :
      conePointClass (boundaryULiftIso.{u} (j + 1)) q₀ ha₀ hy₀ (π₀.mk b) =
        simplicialMapClass (SSet.const b) := by
    subst hq₀
    exact conePointClass_const _ _ _ b
  have hc₀ι : simplicialLeftConePoint.app S ≫ c₀ = SSet.const F := SSet.comp_const _ _
  have hc₀ι' : simplicialLeftConeDiagram.app S ≫ c₀ = SSet.const F := SSet.comp_const _ _
  refine (conePointClass_coneEdge (boundaryULiftIso.{u} (j + 1))
    (comp_evalAtVertex_eq_const (comp_ι_eq_const hc₀ι) (posetOpVertex W))
    (comp_evalAtVertex_eq_const (comp_ι_eq_const hc₀ι') (posetOpVertex W))
    (comp_evalAtVertex_eq_const (comp_ι_eq_const ha) (posetOpVertex W))
    (comp_evalAtVertex_eq_const (comp_ι_eq_const hF) (posetOpVertex W))
    (K' ≫ Ev) (by rw [← Category.assoc, hι₀]; rfl) (by rw [← Category.assoc, hι₁]; rfl)
    (sheafValueMap κ' W) hα (π₀.mk b)).trans (hconst _ ?_ _ _)
  change (SSet.const F ≫ (sheavesOfSpace X spaces.{u}).ι) ≫ _ = _
  rw [SSet.const_comp, SSet.const_comp]
  exact congrArg SSet.const (sheafEvaluation_app_vertex F W)

end Spheres

/-- **Trivial homotopy groups from local boundary fillers.** Let `F` be a sheaf of spaces on `X`
such that every map from `∂Δ[j + 1]` to the sections `F(V)` over an open subset `V` extends to
`Δ[j + 1]` on a neighborhood of each point of `V`. Then the homotopy group of `F` in degree `j` is
trivial. -/
theorem hasTrivialHomotopyGroup_of_local_boundary_fillers
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {j : ℕ}
    (hfill : ∀ (V : Opens X) (g : (∂Δ[j + 1] : SSet.{u}) ⟶ sheafSections F V) (x : X), x ∈ V →
      ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ h : (Δ[j + 1] : SSet.{u}) ⟶ sheafSections F W,
        (SSet.boundary (j + 1)).ι ≫ h = g ≫ sheafSectionsRestriction F hWV) :
    HasTrivialHomotopyGroup F j := by
  let : FunctorToTypes.Small.{u} (∂Δ[j + 1] : SSet.{u + 1}) := fun _ ↦ inferInstance
  obtain ⟨q, hF, hlim, -⟩ := exists_limitDiagram_sheavesOfSpace_spaces
    (SSet.const F : (∂Δ[j + 1] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
  let a := SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)
  have ha : simplicialLeftConePoint.app _ ≫ q = SSet.const a := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const a).symm
  let ev : Edge a F := sphereEvaluation q hF
  have hev := yonedaEquiv_symm_sphereEvaluation_edge q hF
  obtain ⟨κ, hκ⟩ := exists_constantSpheres ha hF hlim
  let π := simplicialOvercategoryProjection
    (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
  refine hasTrivialHomotopyGroup_of_forall_isIso
    isCartesianFibration_arrowTarget_sheavesOfSpace_spaces
    hF hlim hev (homMk κ) fun M m hm ⟨s, hs⟩ ↦ ?_
  have hA : π.app (op ⦋0⦌) (overcategoryVertex ev) = a :=
    simplicialOvercategoryProjection_overcategoryVertex ev
  have hB : π.app (op ⦋0⦌) (overcategoryVertex (Edge.id F)) = F :=
    simplicialOvercategoryProjection_overcategoryVertex (Edge.id F)
  -- Project the factorization of `κ` through `m` to `Shv(X)`.
  have hs' : ((overHomotopyFunctor F).map s).left ≫ homMk (m.map π) = homMk (κ.map π) := by
    have h := congrArg (fun k ↦ ((overHomotopyFunctor F).map k).left) hs
    simp only [Functor.map_comp, Over.comp_left, overHomotopyFunctor_map_homMk] at h
    exact h
  obtain ⟨s', hs''⟩ := exists_comp_ofEq hA hB (m.map π) (κ.map π) _ hs'
  let m' := (m.map π).ofEq rfl hA
  have hm' : IsTruncatedMorphism (-1) m' := (isTruncatedMorphism_ofEq_iff _ _ _).2 hm
  refine isIso_homMk_of_surjective_mapπ₀ hm (surjective_of_ofEq hA _ fun V c ↦ ?_)
  refine hm'.mem_range_mapπ₀_of_local c fun x hx ↦ ?_
  have hinj (W : Opens X) : Function.Injective (sphereClass q ha hF W) := by
    let : FunctorToTypes.Small.{u} (∂Δ[j + 1] : SSet.{u + 1}) := fun _ ↦ inferInstance
    exact (conePointClass_bijective _ _ (comp_evalAtVertex_eq_const (comp_ι_eq_const ha) _)
      (comp_evalAtVertex_eq_const (comp_ι_eq_const hF) _)
      ((isLimitDiagram_sheavesOfSpace_spaces_iff q).1 hlim W)).1
  obtain ⟨g, hg⟩ := simplicialMapClass_surjective _ _ (sphereClass q ha hF V c)
  obtain ⟨W, hWV, hxW, h, hh⟩ := hfill V g x hx
  obtain ⟨z, hz⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const _).1 ⟨h, hh⟩
  let kC := (κ.map π).ofEq hB hA
  have hc : mapπ₀ (sheafSectionsRestriction a hWV) c =
      π₀.mk ((sheafSectionsMap kC W).app _ z) := by
    apply hinj W
    rw [sphereClass_restriction, ← hg, simplicialMapClasses_map_class, hz]
    exact (hκ W z).symm
  obtain ⟨se, hse⟩ : ∃ se : Edge F (π.app (op ⦋0⦌) M), homMk se = s' :=
    exists_edge_of_homotopyCategory_hom s'
  refine ⟨W, hWV, hxW, mapπ₀ (sheafSectionsMap se W) (π₀.mk z), ?_⟩
  rw [hc]
  exact (mapπ₀_sheafSectionsMap_comp (f := se) (g := m') (h := kC) (by rw [hse]; exact hs'') W
    (π₀.mk z)).trans (mapπ₀_mk _ _)


/-- **Trivial homotopy groups of a map to the final sheaf.** Let `f : F ⟶ t` be a morphism of
sheaves of spaces to a final sheaf. If every map from `∂Δ[j + 1]` to the sections of `F` over `V`
extends to `Δ[j + 1]` locally on `V`, then the homotopy group of `f` in degree `j` is trivial. -/
theorem hasTrivialHomotopyGroup_overcategoryVertex_of_local_boundary_fillers
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) (f : Edge F t)
    {j : ℕ}
    (hfill : ∀ (V : Opens X) (g : (∂Δ[j + 1] : SSet.{u}) ⟶ sheafSections F V) (x : X), x ∈ V →
      ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ h : (Δ[j + 1] : SSet.{u}) ⟶ sheafSections F W,
        (SSet.boundary (j + 1)).ι ≫ h = g ≫ sheafSectionsRestriction F hWV) :
    HasTrivialHomotopyGroup (overcategoryVertex f) j := by
  let := quasicategory_simplicialOvercategory
    (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
  refine (hasTrivialHomotopyGroup_iff_of_trivialKanFibration
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht)
      (overcategoryVertex f) j).2 ?_
  rw [simplicialOvercategoryProjection_overcategoryVertex]
  exact hasTrivialHomotopyGroup_of_local_boundary_fillers hfill

/-- The unique map from the empty boundary `∂Δ[0]`. -/
private def boundaryZeroFrom (Y : SSet.{u}) : (∂Δ[0] : SSet.{u}) ⟶ Y :=
  (SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot :
    IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).to Y

/-- A `0`-connective morphism `F ⟶ t` to a final sheaf has local sections: every point has an
open neighborhood over which `F` has a section. -/
theorem IsNConnective.exists_nonempty_sheafSections
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) {f : Edge F t}
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) (hn : 0 ≤ n) (x : X) :
    ∃ V : Opens X, x ∈ V ∧ Nonempty ((sheafSections F V) _⦋0⦌) := by
  obtain ⟨W, -, hxW, h, -⟩ := hf.exists_local_boundary_filler ht (k := 0) hn
    (boundaryZeroFrom _) (V := ⊤) (x := x) trivial
  exact ⟨W, hxW, ⟨SSet.yonedaEquiv h⟩⟩

/-- **Connectivity from local boundary fillers.** Let `f : F ⟶ t` be a morphism of sheaves of spaces
to a final sheaf and let `n ≥ 0`, possibly infinite. If for every `k ≤ n` every map from `∂Δ[k]`
to the sections of `F` over `V` extends to `Δ[k]` locally on `V`, then `f` is `n`-connective. This
is the converse of `IsNConnective.exists_local_boundary_filler`. -/
theorem isNConnective_of_local_boundary_fillers
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) (f : Edge F t)
    {n : WithBot (WithTop ℕ)}
    (hfill : ∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n →
      ∀ (V : Opens X) (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections F V) (x : X), x ∈ V →
        ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections F W,
          (SSet.boundary k).ι ≫ h = g ≫ sheafSectionsRestriction F hWV) :
    IsNConnective n f := by
  cases n with
  | bot => trivial
  | coe n =>
    refine ⟨isEffectiveEpimorphism_of_forall_exists_nonempty_sheafSections ht f fun x ↦ ?_,
      fun k hk ↦ hasTrivialHomotopyGroup_overcategoryVertex_of_local_boundary_fillers ht f
        (hfill (k + 1) ?_)⟩
    · obtain ⟨W, -, hxW, h, -⟩ := hfill 0 (WithBot.coe_le_coe.2 bot_le) ⊤ (boundaryZeroFrom _) x
        trivial
      exact ⟨W, hxW, ⟨SSet.yonedaEquiv h⟩⟩
    · refine WithBot.coe_le_coe.2 ?_
      cases n with
      | top => exact le_top
      | coe n =>
        exact WithTop.coe_le_coe.2 (Nat.succ_le_of_lt (WithTop.coe_lt_coe.1 hk))

/-- **Connectivity via local boundary fillers.** A morphism `f : F ⟶ t` of sheaves of spaces to a
final sheaf is `n`-connective exactly when for every `k ≤ n` every map from `∂Δ[k]` to the sections
of `F` over an open subset `V` extends to `Δ[k]` locally on `V`. -/
theorem isNConnective_iff_local_boundary_fillers
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) (f : Edge F t)
    {n : WithBot (WithTop ℕ)} :
    IsNConnective n f ↔ ∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n →
      ∀ (V : Opens X) (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections F V) (x : X), x ∈ V →
        ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections F W,
          (SSet.boundary k).ι ≫ h = g ≫ sheafSectionsRestriction F hWV :=
  ⟨fun hf _ hk _ g _ hx ↦ hf.exists_local_boundary_filler ht hk g hx,
    isNConnective_of_local_boundary_fillers ht f⟩

end

end HigherToposTheory
