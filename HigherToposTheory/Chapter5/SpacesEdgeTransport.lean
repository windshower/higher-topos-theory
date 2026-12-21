module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter4.PointedLimitEvaluation
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickeningUniverse

/-!
# Transport of points along the edges of `spaces`

Let `e` be an edge from `X` to `Y` in the infinity-category of spaces, and let `spacesHom e` be the
map of Kan complexes underlying it. The points of `X` are arrows from the one-point space to `X`.
We show that composition of these arrows with `e` is the map `spacesHom e`, for families of points
parametrized by any simplicial set (`homotopy_fixedSource_transport`).

The main step, `cylinderFamilyPrism_spacesHom` below, says that the canonical comparison from the
space of maps `X ⟶ Y` to the mapping space of `spaces` sends `spacesHom e` to `e` itself. By
naturality this reduces to the thickened interval, where a map to the nerve is determined by its
vertices. It also shows that the two edges assigned to a map `f`, `spacesEdge f` and
`spacesEdgeOfHom f`, are equal (`spacesEdge_eq_spacesEdgeOfHom`).
-/

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory MonoidalCategory MonoidalClosed
open Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

local notation "N" => simplicialNerveFunctor
local notation "vtx" => coherentNerveVertexEquiv

private abbrev edgeCategory : SmallSimplicialCategory.{u} := cosimplicialThickening.{u}.obj ⦋1⦌
private abbrev pt0 : edgeCategory.{u} := SimplicialThickening.mk (ULift.up (0 : Fin 2))
private abbrev pt1 : edgeCategory.{u} := SimplicialThickening.mk (ULift.up (1 : Fin 2))

/-- A map to the nerve of the thickened interval is determined by its values on vertices. -/
private theorem nerve_edgeCategory_ext {B : SSet.{u}} {f g : B ⟶ (N).obj edgeCategory}
    (h : ∀ b : B _⦋0⦌, f.app (op ⦋0⦌) b = g.app (op ⦋0⦌) b) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro b
  let F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) edgeCategory :=
    f.app (op ⦋n⦌) b
  let G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) edgeCategory :=
    g.app (op ⦋n⦌) b
  have ho (i : SimplicialThickening (ULift.{u} (Fin (n + 1)))) : F.obj i = G.obj i := by
    obtain ⟨⟨i⟩⟩ := i
    let v := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
    have h' := (NatTrans.naturality_apply f v b).symm.trans
      ((h (B.map v b)).trans (NatTrans.naturality_apply g v b))
    exact congrArg (fun K ↦ K.obj ⟨⟨0⟩⟩) h'
  refine EnrichedFunctor.ext SSet.{u} (F := F) (G := G) ho fun i j ↦ ?_
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  exact (subsingleton_hom_app _ _ d).elim _ _

private theorem vertex_product_eq {A : SSet.{u}} (b : (A ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) :
    b = (SSet.ι₀ : A ⟶ A ⊗ Δ[1]).app _ b.1 ∨ b = (SSet.ι₁ : A ⟶ A ⊗ Δ[1]).app _ b.1 := by
  obtain ⟨a, t⟩ := b
  have h (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  refine (h (t 0)).imp (fun h ↦ ?_) (fun h ↦ ?_) <;>
  · apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.ext
      intro i
      obtain rfl : i = 0 := by omega
      exact h

/-- On the thickened interval the canonical cylinder is the universal edge. -/
private theorem edgeCategory_cylinder :
    coherentHomCylinder pt0.{u} pt1 =
      snd _ _ ≫ SSet.yonedaEquiv.symm (𝟙 edgeCategory.{u} : edgeCategory.{u} ⟶ edgeCategory) := by
  apply nerve_edgeCategory_ext
  intro b
  let e : (Δ[1] : SSet.{u}) ⟶ (N).obj edgeCategory.{u} :=
    SSet.yonedaEquiv.symm (𝟙 edgeCategory.{u} : edgeCategory.{u} ⟶ edgeCategory)
  have he (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
      vtx edgeCategory.{u} (e.app (op ⦋0⦌) t) = SimplicialThickening.mk (ULift.up (t 0)) := by
    rw [coherentNerveVertexEquiv_eval]
    rfl
  apply (vtx edgeCategory.{u}).injective
  obtain h | h := vertex_product_eq b <;> rw [h]
  · have h' := ConcreteCategory.congr_hom (NatTrans.congr_app
      (coherentHomCylinder_zero pt0.{u} pt1) (op ⦋0⦌)) b.1
    change vtx edgeCategory.{u} (((SSet.ι₀ ≫ coherentHomCylinder pt0.{u} pt1)).app (op ⦋0⦌) b.1) = _
    rw [h']
    refine Eq.trans ?_ (he _).symm
    have hc : (SSet.const ((vtx edgeCategory.{u}).symm pt0) :
        (pt0.{u} ⟶[SSet.{u}] pt1) ⟶ _).app (op ⦋0⦌) b.1 = (vtx edgeCategory.{u}).symm pt0 := by
      simp [SSet.const_app]
    rw [hc, Equiv.apply_symm_apply]
    rfl
  · have h' := ConcreteCategory.congr_hom (NatTrans.congr_app
      (coherentHomCylinder_one pt0.{u} pt1) (op ⦋0⦌)) b.1
    change vtx edgeCategory.{u} (((SSet.ι₁ ≫ coherentHomCylinder pt0.{u} pt1)).app (op ⦋0⦌) b.1) = _
    rw [h']
    refine Eq.trans ?_ (he _).symm
    have hc : (SSet.const ((vtx edgeCategory.{u}).symm pt1) :
        (pt0.{u} ⟶[SSet.{u}] pt1) ⟶ _).app (op ⦋0⦌) b.1 = (vtx edgeCategory.{u}).symm pt1 := by
      simp [SSet.const_app]
    rw [hc, Equiv.apply_symm_apply]
    rfl

/-- An edge of the nerve is the restriction of the cylinder of its enriched Hom to the
endpoint path. -/
private theorem coherentHomCylinder_edge {C : SmallSimplicialCategory.{u}}
    (s : edgeCategory.{u} ⟶ C) :
    (s.map pt0 pt1 ▷ Δ[1]) ≫ coherentHomCylinder (s.obj pt0) (s.obj pt1) =
      snd _ _ ≫ SSet.yonedaEquiv.symm (show ((N).obj C) _⦋1⦌ from s) := by
  rw [coherentHomCylinder_naturality, edgeCategory_cylinder, Category.assoc]
  apply congrArg (snd _ _ ≫ ·)
  apply SSet.yonedaEquiv.injective
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
  exact Category.id_comp s

private abbrev lifted (A : KanCat.{u}) := (SSet.uliftFunctor.{u + 1, u}).obj A.obj
private abbrev liftedHom (X Y : KanCat.{u}) :=
  (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj)

/-- The source of an edge of `spaces`, as a Kan complex. -/
private abbrev edgeSource (s : spaces.{u} _⦋1⦌) : KanCat.{u} :=
  EnrichedFunctor.obj (V := SSet.{u}) s (SimplicialThickening.mk (ULift.up 0))
/-- The target of an edge of `spaces`, as a Kan complex. -/
private abbrev edgeTarget (s : spaces.{u} _⦋1⦌) : KanCat.{u} :=
  EnrichedFunctor.obj (V := SSet.{u}) s (SimplicialThickening.mk (ULift.up 1))

private abbrev endpointVertex :
    ((SimplicialThickening.mk (ULift.up (0 : Fin 2)) : SimplicialThickening (ULift.{u} (Fin 2)))
      ⟶[SSet.{u}] SimplicialThickening.mk (ULift.up (1 : Fin 2))) _⦋0⦌ :=
  nerveEquiv.symm (thickeningEndpointPath (ULift.up (0 : Fin 2)) (ULift.up 1) (by decide))

/-- The vertex of the space of maps given by an edge of `spaces`. -/
private abbrev edgeVertex (s : spaces.{u} _⦋1⦌) :
    ((ihom (edgeSource s).obj).obj (edgeTarget s).obj) _⦋0⦌ :=
  (EnrichedFunctor.map (V := SSet.{u}) s (SimplicialThickening.mk (ULift.up 0))
    (SimplicialThickening.mk (ULift.up 1))).app (op ⦋0⦌) endpointVertex

private theorem enrichedFunctor_map_eq {V : Type*} [Category V] [MonoidalCategory V] {C D : Type*}
    [EnrichedCategory V C] [EnrichedCategory V D] {F G : EnrichedFunctor V C D} (h : F = G)
    (x y : C) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst h
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem pointedRightCylinder_edge {T : SSet.{u + 1}} (s : spaces.{u} _⦋1⦌) :
    cylinderFamilyPrism ((SSet.const (ULift.up (edgeVertex s)) :
        T ⟶ liftedHom (edgeSource s) (edgeTarget s)) ≫ pointedRightCylinder _ _) =
      snd _ _ ≫ SSet.yonedaEquiv.symm s := by
  let cmp := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let L := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
  let t : edgeCategory.{u + 1} ⟶ L := cmp.inv.app (op ⦋1⦌) s
  have ht : cmp.hom.app (op ⦋1⦌) t = s :=
    ConcreteCategory.congr_hom (cmp.inv_hom_id_app (op ⦋1⦌)) s
  have hE : (uliftOrdinalEnrichedFunctor.{u, u + 1} 1).comp SSet.{u + 1} t =
      enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u}) s :=
    (nerveSimplexEquiv_transport KanCat.{u} (op ⦋1⦌) t).symm.trans (congrArg _ ht)
  have hA : t.obj pt0 = (edgeSource s : L) :=
    congrArg (fun F ↦ F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 2)))) hE
  have hB : t.obj pt1 = (edgeTarget s : L) :=
    congrArg (fun F ↦ F.obj (SimplicialThickening.mk (ULift.up (1 : Fin 2)))) hE
  have hm := enrichedFunctor_map_eq hE (SimplicialThickening.mk (ULift.up (0 : Fin 2)))
    (SimplicialThickening.mk (ULift.up (1 : Fin 2)))
  let c : T ⟶ (pt0.{u + 1} ⟶[SSet.{u + 1}] pt1) :=
    (SSet.const (ULift.up endpointVertex) : T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj _) ≫
      (SimplicialThickening.uliftOrdinalHomIso.{u, u + 1} 1 0 1).hom
  have hc : c ≫ RightMappingComparison.homMap t hA hB =
      (SSet.const (ULift.up (edgeVertex s)) : T ⟶ liftedHom (edgeSource s) (edgeTarget s)) := by
    refine Eq.trans ?_ (SSet.const_comp _ ((SSet.uliftFunctor.{u + 1, u}).map
      (EnrichedFunctor.map (V := SSet.{u}) s (SimplicialThickening.mk (ULift.up 0))
        (SimplicialThickening.mk (ULift.up 1)))))
    let c₀ : T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj
        ((SimplicialThickening.mk (ULift.up (0 : Fin 2)) : SimplicialThickening (ULift.{u} (Fin 2)))
          ⟶[SSet.{u}] SimplicialThickening.mk (ULift.up (1 : Fin 2))) :=
      SSet.const (ULift.up endpointVertex)
    refine (Category.assoc _ _ _).trans (congrArg (c₀ ≫ ·) ?_)
    refine Eq.trans ?_ hm
    exact (Category.assoc _ _ _).symm
  have h₁ : (RightMappingComparison.homMap t hA hB ▷ Δ[1]) ≫
      coherentHomCylinder (C := L) (edgeSource s) (edgeTarget s) =
        snd _ _ ≫ SSet.yonedaEquiv.symm (show ((N).obj L) _⦋1⦌ from t) :=
    (coherentHomCylinder_naturalityTo t pt0 pt1 hA hB).trans
      ((coherentHomCylinder_naturality t pt0 pt1).symm.trans (coherentHomCylinder_edge t))
  have h₂ : SSet.yonedaEquiv.symm (show ((N).obj L) _⦋1⦌ from t) ≫ cmp.hom =
      SSet.yonedaEquiv.symm s := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ht
  rw [cylinderFamilyPrism_precomp, spacesRightCylinder_eq, ← hc, comp_whiskerRight, Category.assoc]
  refine (congrArg (c ▷ Δ[1] ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ cmp.hom) h₁))).trans ?_
  rw [Category.assoc, h₂, whiskerRight_snd_assoc]

/-- The vertex of the internal hom given by a map. -/
private abbrev homVertex {X Y : SSet.{u}} (f : X ⟶ Y) : ((ihom X).obj Y) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst X (Δ[0] : SSet.{u}) ≫ f))

private theorem homVertex_eq {X Y : KanCat.{u}} (f : X ⟶ Y) :
    homVertex f.hom = (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit := by
  have h : curry (fst X.obj (Δ[0] : SSet.{u}) ≫ f.hom) =
      toUnit (Δ[0] : SSet.{u}) ≫ eHomEquiv SSet.{u} f := by
    change _ = toUnit (Δ[0] : SSet.{u}) ≫ curry ((ρ_ X.obj).hom ≫ f.hom)
    rw [← curry_natural_left, ← Category.assoc]
    congr 2
  rw [homVertex, h]
  rfl

private theorem homVertex_edgeHom (s : spaces.{u} _⦋1⦌) :
    homVertex (simplicialNerveEdgeHom s).hom = edgeVertex s := by
  refine (homVertex_eq (X := edgeSource s) (Y := edgeTarget s) (simplicialNerveEdgeHom s)).trans ?_
  exact congrArg (fun k : 𝟙_ SSet.{u} ⟶ _ ↦ k.app (op ⦋0⦌) PUnit.unit)
    (eHomEquiv_thickeningFunctorHom (C := KanCat.{u}) s thickenedIntervalPath)

/-- The canonical comparison from the space of maps `X ⟶ Y` to the mapping space of `spaces` sends
the map underlying an edge to this edge. -/
private theorem cylinderFamilyPrism_spacesHom {T : SSet.{u + 1}} {X Y : KanCat.{u}}
    (e : SSet.Edge (spaces.ofKan X) (spaces.ofKan Y)) :
    cylinderFamilyPrism ((SSet.const (ULift.up (homVertex (spacesHom e).hom)) :
        T ⟶ liftedHom X Y) ≫ pointedRightCylinder X Y) =
      snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
  have key (s : spaces.{u} _⦋1⦌) (hX : edgeSource s = X) (hY : edgeTarget s = Y) :
      cylinderFamilyPrism ((SSet.const (ULift.up (homVertex
          (eqToHom hX.symm ≫ simplicialNerveEdgeHom s ≫ eqToHom hY).hom)) :
        T ⟶ liftedHom X Y) ≫ pointedRightCylinder X Y) =
      snd _ _ ≫ SSet.yonedaEquiv.symm s := by
    subst hX hY
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, homVertex_edgeHom]
    exact pointedRightCylinder_edge s
  exact key e.edge (congrArg spaces.vertexEquiv e.src_eq) (congrArg spaces.vertexEquiv e.tgt_eq)


private theorem lift_homVertex_ev {X Y : SSet.{u}} (f : X ⟶ Y) :
    lift (𝟙 X) (SSet.const (homVertex f)) ≫ (ihom.ev X).app Y = f := by
  have h : (SSet.const (homVertex f) : X ⟶ (ihom X).obj Y) =
      SSet.stdSimplex.isTerminalObj₀.from X ≫ curry (fst X (Δ[0] : SSet.{u}) ≫ f) := by
    rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from X), ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  have h' : lift (𝟙 X) (SSet.const (homVertex f) : X ⟶ (ihom X).obj Y) =
      lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫
        X ◁ curry (fst X (Δ[0] : SSet.{u}) ≫ f) := by
    rw [h]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h', Category.assoc, ← uncurry_eq, uncurry_curry, lift_fst_assoc, Category.id_comp]

private theorem lift_homVertex_evaluation {T : SSet.{u + 1}} {X Y : KanCat.{u}} (g : T ⟶ lifted X)
    (f : X.obj ⟶ Y.obj) :
    lift g (SSet.const (ULift.up (homVertex f)) : T ⟶ liftedHom X Y) ≫ liftedKanEvaluation X Y =
      g ≫ (SSet.uliftFunctor.{u + 1, u}).map f := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let a := lift (𝟙 X.obj) (SSet.const (homVertex f) : X.obj ⟶ (ihom X.obj).obj Y.obj)
  have hμ : lift (𝟙 _) (SSet.const (ULift.up (homVertex f)) : lifted X ⟶ liftedHom X Y) ≫
      Functor.LaxMonoidal.μ U X.obj ((ihom X.obj).obj Y.obj) = U.map a := by
    let c := CartesianMonoidalCategory.prodComparisonIso U X.obj ((ihom X.obj).obj Y.obj)
    apply (cancel_mono c.hom).1
    rw [Category.assoc, show Functor.LaxMonoidal.μ U _ _ = c.inv from
      Functor.Monoidal.μ_of_cartesianMonoidalCategory _ _ _, c.inv_hom_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, show c.hom ≫ fst _ _ = _ from
          CartesianMonoidalCategory.prodComparison_fst _ _ _,
        ← CategoryTheory.Functor.map_comp, lift_fst, lift_fst, CategoryTheory.Functor.map_id]
    · rw [Category.assoc, show c.hom ≫ snd _ _ = _ from
          CartesianMonoidalCategory.prodComparison_snd _ _ _,
        ← CategoryTheory.Functor.map_comp, lift_snd, lift_snd]
      rfl
  have h : lift g (SSet.const (ULift.up (homVertex f)) : T ⟶ liftedHom X Y) =
      g ≫ lift (𝟙 _) (SSet.const (ULift.up (homVertex f))) := by
    rw [comp_lift, Category.comp_id]
    exact congrArg (lift g) (SSet.comp_const g _).symm
  rw [h, Category.assoc, liftedKanEvaluation, ← Category.assoc (lift _ _), hμ,
    ← CategoryTheory.Functor.map_comp, lift_homVertex_ev]

/-- A family of triangles restricts along a map of parameters. -/
private def trianglePrecomp {B T S : SSet.{u}} {w x y : S _⦋0⦌}
    {first : B ⟶ cylinderMappingFiber w x}
    {second : B ⟶ cylinderMappingFiber x y} {long : B ⟶ cylinderMappingFiber w y}
    (F : CylinderFamilyTriangle first second long) (m : T ⟶ B) :
    CylinderFamilyTriangle (m ≫ first) (m ≫ second) (m ≫ long) where
  triangle := (m ▷ Δ[2]) ≫ F.triangle
  edge₀₁ := by rw [whisker_exchange_assoc, F.edge₀₁, cylinderFamilyPrism_precomp]
  edge₁₂ := by rw [whisker_exchange_assoc, F.edge₁₂, cylinderFamilyPrism_precomp]
  edge₀₂ := by rw [whisker_exchange_assoc, F.edge₀₂, cylinderFamilyPrism_precomp]

/-- Let `e` be an edge of `spaces` from `X` to `Y`, and `g : T ⟶ X` a family of points, seen as a
family of arrows from the one-point space to `X`. If `l` transports this family along `e`, then its
end is the family of the composite of `g` with the map underlying `e`. The start and the end of `l`
are only compared up to homotopy in the mapping spaces. -/
theorem homotopy_fixedSource_transport {T : SSet.{u + 1}} {X Y : KanCat.{u}}
    (e : SSet.Edge (spaces.ofKan X) (spaces.ofKan Y))
    (g : T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj X.obj)
    (l : T ⊗ Δ[1] ⟶ fixedSourceArrows (spaces.ofKan onePointSpace.{u}))
    (hl : l ≫ fixedSourceArrowsTarget _ = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (s : T ⟶ cylinderMappingFiber (spaces.ofKan onePointSpace) (spaces.ofKan X))
    (t : T ⟶ cylinderMappingFiber (spaces.ofKan onePointSpace) (spaces.ofKan Y))
    (hs : SSet.ι₀ ≫ l = s ≫ cylinderToFixedSource _ _)
    (ht : SSet.ι₁ ≫ l = t ≫ cylinderToFixedSource _ _)
    (H : SSet.Homotopy s (g ≫ liftedSpaceToCylinder X)) :
    Nonempty (SSet.Homotopy t
      ((g ≫ (SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom) ≫ liftedSpaceToCylinder Y)) := by
  let c : T ⟶ liftedHom X Y := SSet.const (ULift.up (homVertex (spacesHom e).hom))
  let F := trianglePrecomp (pointedEvaluationTriangle X Y) (lift g c)
  have h := F.homotopy_endpoint l (by
    rw [hl, lift_snd_assoc]
    exact (cylinderFamilyPrism_spacesHom e).symm) s t hs ht (by
      rw [lift_fst_assoc]
      exact H)
  rw [← Category.assoc] at h
  exact (congrArg (fun k ↦ k ≫ liftedSpaceToCylinder Y)
    (lift_homVertex_evaluation g (spacesHom e).hom)) ▸ h

/-- The edge defined through the comparison of mapping spaces is the edge of the simplicial
nerve given by the map itself. -/
theorem spacesEdge_eq_spacesEdgeOfHom {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    spacesEdge f =
      spacesEdgeOfHom (X := KanCat.of X) (Y := KanCat.of Y) (ObjectProperty.homMk f) := by
  let X' := KanCat.of X
  let Y' := KanCat.of Y
  let e : SSet.Edge (spaces.ofKan X') (spaces.ofKan Y') := spacesEdgeOfHom (ObjectProperty.homMk f)
  let w : (liftedHom X' Y') _⦋0⦌ := ULift.up (homVertex f)
  let k := spacesInternalHomToRightMapping X' Y' ≫ (rightMappingSpaceIso _ _).hom
  have he : spacesHom e = ObjectProperty.homMk f := spacesHom_spacesEdgeOfHom _
  have h₁ := cylinderFamilyPrism_spacesHom (T := Δ[0]) e
  rw [he] at h₁
  have h₂ := cylinderFamilyPrism_const_rightMapping (B := Δ[0]) (k.app (op ⦋0⦌) w)
  have h₃ : (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ liftedHom X' Y') ≫ pointedRightCylinder X' Y' =
      SSet.const (k.app (op ⦋0⦌) w) ≫ rightMappingSpaceToCylinderFiber _ _ := by
    rw [← SSet.const_comp]
    simp only [k, pointedRightCylinder, rightMappingSpaceCylinderInclusion, Category.assoc]
  have h₄ : snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫ SSet.yonedaEquiv.symm (spacesEdge f).edge =
      snd _ _ ≫ SSet.yonedaEquiv.symm e.edge :=
    h₂.symm.trans ((congrArg cylinderFamilyPrism h₃).symm.trans h₁)
  have h₅ := congrArg (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ·) h₄
  simp only [lift_snd_assoc, Category.id_comp] at h₅
  exact SSet.Edge.ext (SSet.yonedaEquiv.symm.injective h₅)

end
end HigherToposTheory
