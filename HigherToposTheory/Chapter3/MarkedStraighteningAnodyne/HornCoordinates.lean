module

public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConeLifting
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Prisms
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
import all HigherToposTheory.Chapter1.CoherentTriangleHom
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConeLifting
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Prisms
import all LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Basic
import all HigherToposTheory.Chapter3.RelativeMarkedPrism

/-!
# Marked horn coordinates for straightening

The prism markings are carried by the two diagrams in the actual attaching square. For a last horn, the joined final edge supplies the marked suffix.
-/

public section

/-! ### The two markings in the inner horn square -/

section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

namespace HigherToposTheory

open SimplicialPresheaf.Correspondence
open MarkedSimplicialPresheafDiagram
open MarkedSSet TauCeti

universe u

abbrev innerHornColoredVertices {n : ℕ} (i : Fin (n + 3)) :
    Set ((nerve (Set (AppendedBoundaryCoordinates.{u} i))) _⦋0⦌) :=
  {x | ∃ k ∈ nerveEquiv x, ULift.up i < k.val}

theorem innerHornColoredVertices_top {n : ℕ} (i : Fin (n + 2)) (hi : i < Fin.last (n + 1)) :
    nerveEquiv.symm (Set.univ : Set (AppendedBoundaryCoordinates.{u} i.castSucc)) ∈
      innerHornColoredVertices i.castSucc := by
  have h : i.castSucc < (Fin.last (n + 1)).castSucc := hi
  let k : AppendedBoundaryCoordinates.{u} i.castSucc :=
    ⟨ULift.up (Fin.last (n + 1)).castSucc, by change 0 < n + 1; omega,
      Fin.castSucc_lt_last _, fun e ↦ h.ne' (congrArg ULift.down e)⟩
  exact ⟨k, by rw [Equiv.apply_symm_apply]; exact Set.mem_univ _, h⟩

set_option backward.isDefEq.respectTransparency false in
theorem innerHorn_markedHom_maps {n : ℕ} {B : SmallSimplicialCategory.{u}}
    {F : MarkedSimplicialPresheafDiagram B} (i : Fin (n + 3)) (hi : 0 < i) (hj : i < Fin.last (n + 2))
    (a : innerHornThickening.{u} i ⟶ asSCat F.diagram.presheaf) (v : B)
    (ax : a.obj ⟨⊥⟩ = old F.diagram.presheaf v) (ay : a.obj ⟨⊤⟩ = apex F.diagram.presheaf)
    (hOld : ∀ k : AppendedBoundaryCoordinates.{u} i, ∃ w : B,
      a.obj ⟨k.val⟩ = old F.diagram.presheaf w)
    (e : (Δ[1] : SSet.{u}) ⟶ innerHornExtremeHom i)
    (he : e ∈ ((appendedHornColoredHom i hi hj (innerHornColoredVertices i)).comap
      (innerHornExtremeHomInclusion i)).marked) :
    e ≫ homMap a ax ay ∈ F.marked v := by
  let k := innerHornExtremeHomInclusion.{u} i
  let chart := markedHornPathCubeIso
    (show (⊥ : AppendedIndex.{u} n) < ULift.up i from hi)
    (show ULift.up i < (⊤ : AppendedIndex.{u} n) from hj)
  change (e ≫ k) ≫ chart.hom ∈ (verticalMarkedPrism _ (innerHornColoredVertices i)).marked at he
  rcases he with ⟨x, ⟨j, hjx, hij⟩, hx⟩ | ⟨x, hx⟩
  · have heq : e ≫ k = vertexPrismEdge x ≫ chart.inv := by
      rw [hx, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨g, t, ht⟩ := hornPath_vertical_factors_constantSuffix
      (show (⊥ : AppendedIndex.{u} n) < ULift.up i from hi)
      (show ULift.up i < (⊤ : AppendedIndex.{u} n) from hj) x j hij hjx
    obtain ⟨g', t', h⟩ := hornThickening_edge_factors_constantSuffix j.property.1 j.property.2.1
      g t e (heq.trans ht)
    obtain ⟨w, hw⟩ := hOld j
    rw [h]
    exact marked_homMap_comp_constant a ax hw ay g' t'
  · have heq : e ≫ (k ≫ chart.hom) = SSet.const x := (Category.assoc _ _ _).symm.trans hx.symm
    have : Mono k := inferInstanceAs (Mono (hornHom (ULift.up i) (⊥ : AppendedIndex.{u} n) ⊤).ι)
    rw [eq_const_of_comp_eq_const (k ≫ chart.hom) heq]
    exact (F.value v).const_comp_mem _ _

set_option backward.isDefEq.respectTransparency false in
theorem innerHorn_markedHom_maps_target {n : ℕ} {B : SmallSimplicialCategory.{u}}
    {F : MarkedSimplicialPresheafDiagram B} (i : Fin (n + 3)) (hi : 0 < i) (hj : i < Fin.last (n + 2))
    (a : ordinals.{u}.obj ⦋n + 2⦌ ⟶ asSCat F.diagram.presheaf) (v : B)
    (ax : a.obj ⟨⊥⟩ = old F.diagram.presheaf v) (ay : a.obj ⟨⊤⟩ = apex F.diagram.presheaf)
    (hOld : ∀ k : AppendedBoundaryCoordinates.{u} i, ∃ w : B,
      a.obj ⟨k.val⟩ = old F.diagram.presheaf w)
    (e : (Δ[1] : SSet.{u}) ⟶ ordinalExtremeHom n)
    (he : e ∈ (appendedHornColoredHom i hi hj (innerHornColoredVertices i)).marked) :
    e ≫ homMap a ax ay ∈ F.marked v := by
  let chart := markedHornPathCubeIso
    (show (⊥ : AppendedIndex.{u} n) < ULift.up i from hi)
    (show ULift.up i < (⊤ : AppendedIndex.{u} n) from hj)
  change e ≫ chart.hom ∈ (verticalMarkedPrism _ (innerHornColoredVertices i)).marked at he
  rcases he with ⟨x, ⟨j, hjx, hij⟩, hx⟩ | ⟨x, hx⟩
  · have heq : e = vertexPrismEdge x ≫ chart.inv := by
      rw [hx, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨g, t, ht⟩ := hornPath_vertical_factors_constantSuffix
      (show (⊥ : AppendedIndex.{u} n) < ULift.up i from hi)
      (show ULift.up i < (⊤ : AppendedIndex.{u} n) from hj) x j hij hjx
    obtain ⟨w, hw⟩ := hOld j
    rw [heq, ht]
    exact marked_homMap_comp_constant a ax hw ay g t
  · rw [eq_const_of_comp_eq_const chart.hom hx.symm]
    exact (F.value v).const_comp_mem _ _

end HigherToposTheory

end

/-! ### Identity labels and cone charts -/

section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open SimplicialPresheaf.Correspondence

universe u

noncomputable section

abbrev baseOrdinalLabel {n : ℕ} (k : Fin (n + 1)) : coherentRealization.{u}.obj (Δ[n] : SSet.{u}) :=
  vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm k)

abbrev IdentityHornBase (n : ℕ) := coherentRealization.obj (Δ[n + 1] : SSet.{u})

/-! ### Reading diagram maps at the base and apex -/

section

variable {n : ℕ} {F G : MarkedSimplicialPresheafDiagram (IdentityHornBase.{u} n)}
  {i : Fin (n + 2)} (hi : 0 < i)

abbrev hornConeMapToThickening
    (a : ConeDiagramHom (hornBaseId n) (horn (n + 1) i).ι F) :=
  (hornConeThickeningIso i hi).inv ≫ a.val

abbrev simplexConeMapToOrdinal
    (b : ConeDiagramHom (hornBaseId n) (𝟙 (Δ[n + 1] : SSet.{u})) G) :=
  (hornConeOrdinalIso n).inv ≫ b.val

set_option backward.isDefEq.respectTransparency false in
private theorem hornConeThickeningIso_inv_obj
    (t : coherentRelativeCone (horn.{u} (n + 1) i).ι (hornBaseId n))
    (k : AppendedIndex.{u} n)
    (ht : (hornConeMap i).obj t = (hornConeOrdinalIso n).inv.obj ⟨k⟩) :
    (hornConeThickeningIso i hi).inv.obj ⟨k⟩ = t := by
  have h := congrArg (fun T ↦ T.obj t) (hornConeThickeningIso_map i hi)
  change (innerHornThickeningInclusion i.castSucc).obj ((hornConeThickeningIso i hi).hom.obj t) =
    (hornConeOrdinalIso n).hom.obj ((hornConeMap i).obj t) at h
  rw [ht] at h
  have hd : (hornConeOrdinalIso n).hom.obj ((hornConeOrdinalIso n).inv.obj ⟨k⟩) = ⟨k⟩ :=
    congrArg (fun T : ordinals.{u}.obj ⦋n + 2⦌ ⟶ ordinals.{u}.obj ⦋n + 2⦌ ↦ T.obj ⟨k⟩)
      (hornConeOrdinalIso.{u} n).inv_hom_id
  rw [hd] at h
  have e : (hornConeThickeningIso i hi).hom.obj t = ⟨k⟩ :=
    congrArg (fun x : SimplicialThickening (AppendedIndex.{u} n) ↦ (⟨x.as⟩ : innerHornThickening.{u} i.castSucc)) h
  rw [← e]
  exact congrArg (fun T : coherentRelativeCone (horn.{u} (n + 1) i).ι (hornBaseId n) ⟶
    coherentRelativeCone (horn.{u} (n + 1) i).ι (hornBaseId n) ↦ T.obj t)
      (hornConeThickeningIso.{u} i hi).hom_inv_id

set_option backward.isDefEq.respectTransparency false in
theorem hornConeMapToThickening_old
    (a : ConeDiagramHom (hornBaseId n) (horn (n + 1) i).ι F) (k : Fin (n + 2)) :
    (hornConeMapToThickening hi a).obj ⟨ULift.up k.castSucc⟩ =
      old F.diagram.presheaf (baseOrdinalLabel k) := by
  let s := baseOrdinalLabel.{u} k
  let t := (coherentRelativeConeBase (horn.{u} (n + 1) i).ι (hornBaseId n)).obj s
  have hb := congrArg (fun T ↦ T.obj s)
    (coherentRelativeConeMap_base (horn.{u} (n + 1) i).ι (Category.comp_id _) (hornBaseId n))
  have h := hornConeThickeningIso_inv_obj hi t (ULift.up k.castSucc)
    (hb.trans (hornConeOrdinalIso_inv_old.{u} k).symm)
  exact (congrArg a.val.obj h).trans
    (congrArg (fun T : IdentityHornBase n ⟶ asSCat F.diagram.presheaf ↦ T.obj s) a.property.1)

set_option backward.isDefEq.respectTransparency false in
theorem hornConeMapToThickening_apex
    (a : ConeDiagramHom (hornBaseId n) (horn (n + 1) i).ι F) :
    (hornConeMapToThickening hi a).obj ⟨⊤⟩ = apex F.diagram.presheaf := by
  have h := hornConeThickeningIso_inv_obj hi (coherentRelativeConeApex (horn.{u} (n + 1) i).ι (hornBaseId n)) ⊤
    ((coherentRelativeConeMap_apex (hornBaseId n) (horn.{u} (n + 1) i).ι (Category.comp_id _)).trans
      (hornConeOrdinalIso_inv_apex.{u} (n := n)).symm)
  exact (congrArg a.val.obj h).trans a.property.2

theorem simplexConeMapToOrdinal_old
    (b : ConeDiagramHom (hornBaseId n) (𝟙 (Δ[n + 1] : SSet.{u})) G) (k : Fin (n + 2)) :
    (simplexConeMapToOrdinal b).obj ⟨ULift.up k.castSucc⟩ =
      old G.diagram.presheaf (baseOrdinalLabel k) :=
  (congrArg b.val.obj (hornConeOrdinalIso_inv_old.{u} k)).trans
    (congrArg (fun T : IdentityHornBase n ⟶ asSCat G.diagram.presheaf ↦
      T.obj (baseOrdinalLabel k)) b.property.1)

theorem simplexConeMapToOrdinal_apex
    (b : ConeDiagramHom (hornBaseId n) (𝟙 (Δ[n + 1] : SSet.{u})) G) :
    (simplexConeMapToOrdinal b).obj ⟨⊤⟩ = apex G.diagram.presheaf :=
  (congrArg b.val.obj (hornConeOrdinalIso_inv_apex.{u} (n := n))).trans b.property.2

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagramThickeningSquare
    (a : ConeDiagramHom (hornBaseId n) (horn (n + 1) i).ι F)
    (b : ConeDiagramHom (hornBaseId n) (𝟙 (Δ[n + 1] : SSet.{u})) G) (p : F ⟶ G)
    (w : a.val ≫ map p.hom = hornConeMap i ≫ b.val) :
    hornConeMapToThickening hi a ≫ map p.hom =
      innerHornThickeningInclusion i.castSucc ≫ simplexConeMapToOrdinal b := by
  change ((hornConeThickeningIso i hi).inv ≫ a.val) ≫ map p.hom =
    innerHornThickeningInclusion i.castSucc ≫ ((hornConeOrdinalIso n).inv ≫ b.val)
  rw [Category.assoc, w, ← Category.assoc, hornConeThickeningIso_inv_map, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagramLiftOfThickening
    (a : ConeDiagramHom (hornBaseId n) (horn (n + 1) i).ι F)
    (b : ConeDiagramHom (hornBaseId n) (𝟙 (Δ[n + 1] : SSet.{u})) G) (p : F ⟶ G)
    (l : ordinals.{u}.obj ⦋n + 2⦌ ⟶ asSCat F.diagram.presheaf)
    (hl : innerHornThickeningInclusion i.castSucc ≫ l = hornConeMapToThickening hi a)
    (hr : l ≫ map p.hom = simplexConeMapToOrdinal b) :
    ∃ m : ConeDiagramHom (hornBaseId n) (𝟙 (Δ[n + 1] : SSet.{u})) F,
      hornConeMap i ≫ m.val = a.val ∧ m.val ≫ map p.hom = b.val ∧
        simplexConeMapToOrdinal m = l := by
  let m := (hornConeOrdinalIso n).hom ≫ l
  have hm : hornConeMap i ≫ m = a.val := by
    change _ ≫ (_ ≫ _) = _
    rw [← Category.assoc, ← hornConeThickeningIso_map i hi, Category.assoc, hl]
    exact (hornConeThickeningIso i hi).hom_inv_id_assoc _
  have hb : coherentRelativeConeBase (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) ≫ m =
      inclusion F.diagram.presheaf := by
    rw [← coherentRelativeConeMap_base (horn.{u} (n + 1) i).ι (Category.comp_id _) (hornBaseId n),
      Category.assoc, hm]
    exact a.property.1
  have ht : m.obj (coherentRelativeConeApex (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n)) =
      apex F.diagram.presheaf := by
    rw [← coherentRelativeConeMap_apex (hornBaseId n) (horn.{u} (n + 1) i).ι (Category.comp_id _)]
    exact (congrArg (fun T ↦ T.obj (coherentRelativeConeApex (horn.{u} (n + 1) i).ι (hornBaseId n))) hm).trans
      a.property.2
  refine ⟨⟨m, hb, ht⟩, hm, ?_, ?_⟩
  · change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, hr]
    exact (hornConeOrdinalIso n).hom_inv_id_assoc _
  · exact (hornConeOrdinalIso n).inv_hom_id_assoc _

end

end
end HigherToposTheory

end

/-! ### Coordinates of the joined marked triangle -/

section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

universe u

variable {X S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

abbrev joinedOrdinalVertexAt {n : ℕ} (k : Fin (n + 1)) :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ :=
  SimplicialThickening.mk (ULift.up k.castSucc)

abbrev joinedOrdinalApexAt (n : ℕ) : cosimplicialThickening.{u}.obj ⦋n + 1⦌ :=
  SimplicialThickening.mk (ULift.up (Fin.last (n + 1)))

set_option backward.isDefEq.respectTransparency false in
theorem joinedOrdinalVertexAt_edgeSource {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) (d : ⦋1⦌ ⟶ ⦋n⦌) :
    (straighteningJoinedOrdinalSimplex p φ f).obj (joinedOrdinalVertexAt (d.toOrderHom 0)) =
      (coherentRelativeConeBase p φ).obj (straighteningEdgeLabel p φ (stdSimplex.map d ≫ f)) := by
  rw [show joinedOrdinalVertexAt (d.toOrderHom 0) = joinedOldOrdinalVertex (d.toOrderHom 0) from rfl,
    joinedOrdinal_old]
  congr 3
  rw [simplexVertexAt, ← Category.assoc]
  change _ = (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map d) ≫ f
  rw [← stdSimplex.map_comp]
  have h : SimplexCategory.const ⦋0⦌ ⦋n⦌ (d.toOrderHom 0) = SimplexCategory.δ (1 : Fin 2) ≫ d := by
    ext a
    fin_cases a
    rfl
  rw [h]

theorem joinedOrdinalApexAt_obj {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) :
    (straighteningJoinedOrdinalSimplex p φ f).obj (joinedOrdinalApexAt n) =
      coherentRelativeConeApex p φ :=
  joinedOrdinal_last p φ f

private theorem pathTriangle_congr {J : Type u} [LinearOrder J]
    {x y z x' y' z' : SimplicialThickening J}
    (hx : x = x') (hy : y = y') (hz : z = z') (hxy : x.as ≤ y.as) (hyz : y.as ≤ z.as)
    (hxy' : x'.as ≤ y'.as) (hyz' : y'.as ≤ z'.as) :
    thickeningTriangleEdge hxy hyz ≫ eqToHom (by rw [hx, hz]) =
      thickeningTriangleEdge hxy' hyz' := by
  subst x' y' z'
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
theorem joinedSimplex_edge_as_pathTriangle {n : ℕ} (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (f : (Δ[n] : SSet.{u}) ⟶ X) (d : ⦋1⦌ ⟶ ⦋n⦌) :
    straighteningJoinedEdge p φ (stdSimplex.map d ≫ f) =
      thickeningTriangleEdge (x := joinedOrdinalVertexAt (d.toOrderHom 0))
        (y := joinedOrdinalVertexAt (d.toOrderHom 1)) (z := joinedOrdinalApexAt n)
        (show (d.toOrderHom 0).castSucc ≤ (d.toOrderHom 1).castSucc from d.toOrderHom.monotone (by decide))
        (Fin.le_last _) ≫ homMap (straighteningJoinedOrdinalSimplex p φ f)
        (joinedOrdinalVertexAt_edgeSource p φ f d) (joinedOrdinalApexAt_obj p φ f) := by
  let a := stdSimplex.map d ≫ f
  let op := AugmentedSimplexCategory.tensorHomOf d (𝟙 ⦋0⦌)
  let A := straighteningJoinedOrdinalSimplex p φ f
  let s := straighteningJoinedEdge_obj_source p φ a
  let t := straighteningJoinedEdge_obj_target p φ a
  have he := homMap_comp (F := coherentRealizationStdSimplexIso.inv.app ⦋2⦌)
    (G := straighteningJoinedSimplex p φ a) (H := straighteningJoinedOrdinalSimplex p φ a)
    rfl (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2) rfl rfl s t s t
  have h0 : (cosimplicialThickening.{u}.map op).obj (triangleOrdinalVertex 0) =
      joinedOrdinalVertexAt (d.toOrderHom 0) :=
    congrArg (fun x ↦ SimplicialThickening.mk (ULift.up.{u} x)) (joinPointMap_castSucc d 0)
  have h1 : (cosimplicialThickening.{u}.map op).obj (triangleOrdinalVertex 1) =
      joinedOrdinalVertexAt (d.toOrderHom 1) :=
    congrArg (fun x ↦ SimplicialThickening.mk (ULift.up.{u} x)) (joinPointMap_castSucc d 1)
  have h2 : (cosimplicialThickening.{u}.map op).obj (triangleOrdinalVertex 2) =
      joinedOrdinalApexAt n :=
    congrArg (fun x ↦ SimplicialThickening.mk (ULift.up.{u} x)) (joinPointMap_last d)
  have H := homMap_comp (joinedOrdinal_restrict p φ d f) h0 h2
    (joinedOrdinalVertexAt_edgeSource p φ f d) (joinedOrdinalApexAt_obj p φ f) s t
  unfold straighteningJoinedEdge coherentTriangleHomEdge
  change (thickeningTriangleEdge _ _ ≫ homMap (coherentRealizationStdSimplexIso.inv.app ⦋2⦌)
    (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2) rfl rfl) ≫ _ = _
  rw [Category.assoc, he, ← H, ← Category.assoc]
  congr 1
  have hNat := thickeningTriangleEdge_naturality (x := triangleOrdinalVertex.{u} 0)
    (y := triangleOrdinalVertex 1) (z := triangleOrdinalVertex 2) op.toOrderHom.uliftMap
      (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  dsimp only [homMap]
  rw [← Category.assoc]
  change (_ ≫ (cosimplicialThickening.map op).map _ _) ≫ _ = _
  refine (congrArg (· ≫ _) hNat).trans ?_
  exact pathTriangle_congr h0 h1 h2 _ _ _ _

end HigherToposTheory

end

/-! ### Evaluation of the joined final edge -/

section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence

universe u

abbrev finalEdgeOp (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkOfLe (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.le_last _)

abbrev finalTriangleStart (n : ℕ) : AppendedIndex.{u} n :=
  ULift.up (Fin.last n).castSucc.castSucc

abbrev finalTriangleMiddle (n : ℕ) : AppendedIndex.{u} n :=
  ULift.up (Fin.last (n + 1)).castSucc

abbrev finalTriangleEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ nerve (SimplicialThickening.Path (finalTriangleStart.{u} n) ⊤) :=
  thickeningTriangleEdge (x := .mk (finalTriangleStart n)) (y := .mk (finalTriangleMiddle n))
    (z := .mk ⊤) (by change n ≤ n + 1; omega) (by change n + 1 ≤ n + 2; omega)

theorem finalEdge_label (n : ℕ) :
    straighteningEdgeLabel (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) (finalEdge n) =
      baseOrdinalLabel (Fin.last n).castSucc := by
  change straighteningLabel (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n)
    (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.map (finalEdgeOp n))) = _
  rw [show stdSimplex.δ (1 : Fin 2) = stdSimplex.map (SimplexCategory.δ 1) from rfl,
    ← stdSimplex.map_comp, SSet.yonedaEquiv_map]
  have h : SimplexCategory.δ (1 : Fin 2) ≫ finalEdgeOp n =
      SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last n).castSucc := by
    ext k
    fin_cases k
    rfl
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem finalTriangleEdge_eval {n : ℕ} {F : MarkedSimplicialPresheafDiagram (IdentityHornBase.{u} n)}
    (b : ConeDiagramHom (hornBaseId n) (𝟙 (Δ[n + 1] : SSet.{u})) F) :
    finalTriangleEdge.{u} n ≫ homMap (simplexConeMapToOrdinal b)
      (simplexConeMapToOrdinal_old b (Fin.last n).castSucc) (simplexConeMapToOrdinal_apex b) =
      (straighteningJoinedEdge (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) (finalEdge n) ≫
        SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId n) (𝟙 _) F b)
          (straighteningEdgeLabel (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) (finalEdge n))) ≫
        eqToHom (congrArg F.diagram.presheaf.value (finalEdge_label n)) := by
  let q := 𝟙 (Δ[n + 1] : SSet.{u})
  let φ := hornBaseId.{u} n
  let a := q
  let d := finalEdgeOp n
  have h := joinedSimplex_edge_as_pathTriangle q φ a d
  simp only [a, q] at h
  have hh : straighteningJoinedOrdinalSimplex q φ a ≫ b.val = simplexConeMapToOrdinal b :=
    congrArg (· ≫ b.val) (hornConeOrdinalIso_inv.{u} n).symm
  have he := homMap_comp hh (joinedOrdinalVertexAt_edgeSource q φ a d) (joinedOrdinalApexAt_obj q φ a)
    (congrArg (fun T : IdentityHornBase n ⟶ asSCat F.diagram.presheaf ↦
      T.obj (straighteningEdgeLabel q φ (stdSimplex.map d ≫ a))) b.property.1) b.property.2
    ((simplexConeMapToOrdinal_old b (Fin.last n).castSucc).trans
      (congrArg (old F.diagram.presheaf) (finalEdge_label.{u} n).symm)) (simplexConeMapToOrdinal_apex b)
  have hc : homMap (simplexConeMapToOrdinal b)
      ((simplexConeMapToOrdinal_old b (Fin.last n).castSucc).trans
        (congrArg (old F.diagram.presheaf) (finalEdge_label.{u} n).symm)) (simplexConeMapToOrdinal_apex b) ≫
      eqToHom (congrArg F.diagram.presheaf.value (finalEdge_label.{u} n)) =
      homMap (simplexConeMapToOrdinal b)
      (simplexConeMapToOrdinal_old b (Fin.last n).castSucc) (simplexConeMapToOrdinal_apex b) := by
    simp only [homMap, Category.assoc, eqToHom_trans]
  rw [← hc, ← he, ← Category.assoc, ← Category.assoc]
  rw [coneDiagramRead_component]
  congr 2
  exact h.symm

end HigherToposTheory

end

/-! ### The final edge in a higher last horn -/

section

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet

universe u

set_option backward.isDefEq.respectTransparency false in
theorem exists_marked_finalEdge_preimage (n : ℕ) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}),
      e ∈ ((stdSimplexFinalEdgeMarked (n + 1)).comap Λ[n + 2, Fin.last (n + 2)].ι).marked ∧
        e ≫ Λ[n + 2, Fin.last (n + 2)].ι = finalEdge (n + 1) := by
  let z := SSet.yonedaEquiv (finalEdge.{u} (n + 1))
  have hz : z ∈ (horn.{u} (n + 2) (Fin.last (n + 2))).obj (op ⦋1⦌) := by
    apply (mem_horn_iff_notMem_range z _).2
    refine ⟨0, Fin.last_pos.ne, ?_⟩
    rintro ⟨k, hk⟩
    have h : 0 < z k := by
      change 0 < SSet.yonedaEquiv (stdSimplex.{u}.map (SimplexCategory.mkOfLe
        (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) (Fin.le_last _))) k
      rw [SSet.yonedaEquiv_map]
      fin_cases k <;> change 0 < n + _ <;> omega
    exact (ne_of_gt h) hk
  let e : (Δ[1] : SSet.{u}) ⟶ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) :=
    SSet.yonedaEquiv.symm ⟨z, hz⟩
  have h : e ≫ Λ[n + 2, Fin.last (n + 2)].ι = finalEdge (n + 1) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  exact ⟨e, Or.inl h, h⟩

end HigherToposTheory

end

/-! ### Evaluation in the original relative cone -/

section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence

universe u

abbrev triangleLongEdge : (Δ[1] : SSet.{u}) ⟶ nerve
    (SimplicialThickening.Path (ULift.up (0 : Fin 3)) (ULift.up (2 : Fin 3))) :=
  thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
    (z := triangleOrdinalVertex 2) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
private theorem coneDiagramRead_joinedEdge {S X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (q : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    {F : MarkedSimplicialPresheafDiagram B} (a : ConeDiagramHom φ q F)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    straighteningJoinedEdge q φ e ≫ SimplicialPresheafDiagram.component (coneDiagramRead φ q F a)
      (straighteningEdgeLabel q φ e) =
      triangleLongEdge.{u} ≫ homMap (straighteningJoinedOrdinalSimplex q φ e ≫ a.val)
        ((congrArg a.val.obj (straighteningJoinedEdge_obj_source q φ e)).trans
          (congrArg (fun T : B ⟶ asSCat F.diagram.presheaf ↦ T.obj (straighteningEdgeLabel q φ e))
            a.property.1))
        ((congrArg a.val.obj (straighteningJoinedEdge_obj_target q φ e)).trans a.property.2) := by
  let K := coherentRealizationStdSimplexIso.inv.app ⦋2⦌
  let L := straighteningJoinedSimplex q φ e
  let M := straighteningJoinedOrdinalSimplex q φ e
  let x := straighteningEdgeLabel q φ e
  let hx := straighteningJoinedEdge_obj_source q φ e
  let hy := straighteningJoinedEdge_obj_target q φ e
  let ax := congrArg (fun T : B ⟶ asSCat F.diagram.presheaf ↦ T.obj x) a.property.1
  let ay := a.property.2
  rw [coneDiagramRead_component, straighteningJoinedEdge_eq]
  have hK := homMap_comp (F := K) (G := L) (H := M) rfl
    (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2) rfl rfl hx hy hx hy
  have hM := homMap_comp (F := M) (G := a.val) (H := M ≫ a.val) rfl hx hy ax ay
    ((congrArg a.val.obj hx).trans ax) ((congrArg a.val.obj hy).trans ay)
  change ((triangleLongEdge ≫ homMap K (a := triangleOrdinalVertex 0)
    (b := triangleOrdinalVertex 2) rfl rfl) ≫ homMap L hx hy) ≫ homMap a.val ax ay = _
  rw [Category.assoc (triangleLongEdge ≫ _), Category.assoc, ← Category.assoc (homMap K _ _), hK, hM]

end HigherToposTheory

end

/-! ### Transporting marking along label equalities -/

section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

theorem diagram_marked_cast_iff {B : SmallSimplicialCategory.{u}}
    (F : MarkedSimplicialPresheafDiagram B) {x y : B} (h : x = y)
    (e : (Δ[1] : SSet.{u}) ⟶ F.diagram.presheaf.value x) :
    e ≫ eqToHom (congrArg F.diagram.presheaf.value h) ∈ F.marked y ↔ e ∈ F.marked x := by
  subst y
  rw [eqToHom_refl, Category.comp_id]

end HigherToposTheory

end

/-! ### Prefix translation of the joined final edge -/

section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence

universe u

set_option backward.isDefEq.respectTransparency false in
theorem finalSuffix_has_marked_preimage
    {n : ℕ} {F : MarkedSimplicialPresheafDiagram (IdentityHornBase.{u} n)}
    (a : ConeDiagramHom (hornBaseId n) (horn (n + 1) (Fin.last (n + 1))).ι F)
    (e : (Δ[1] : SSet.{u}) ⟶ (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}))
    (he : e ≫ (horn (n + 1) (Fin.last (n + 1))).ι = finalEdge n)
    (hm : straighteningJoinedEdge (horn (n + 1) (Fin.last (n + 1))).ι (hornBaseId n) e ≫
      SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId n) _ F a) _ ∈ F.marked _) :
    let i := Fin.last (n + 1)
    let hi : 0 < i := Fin.last_pos
    let k := finalTriangleStart.{u} n
    let R := innerHornThickeningInclusion.{u} i.castSucc
    ∃ u : (Δ[1] : SSet.{u}) ⟶ ((⟨k⟩ : innerHornThickening.{u} i.castSucc) ⟶[SSet.{u}] ⟨⊤⟩),
      u ≫ R.map ⟨k⟩ ⟨⊤⟩ = finalTriangleEdge.{u} n ∧
      u ≫ homMap (hornConeMapToThickening hi a) (hornConeMapToThickening_old hi a (Fin.last n).castSucc)
        (hornConeMapToThickening_apex hi a) ∈ F.marked (baseOrdinalLabel (Fin.last n).castSucc) := by
  dsimp only
  let i := Fin.last (n + 1)
  let hi : 0 < i := Fin.last_pos
  let R := innerHornThickeningInclusion.{u} i.castSucc
  let φ := hornBaseId.{u} n
  let j := (horn.{u} (n + 1) i).ι
  let q := 𝟙 (Δ[n + 1] : SSet.{u})
  let J := straighteningJoinedOrdinalSimplex j φ e
  let C := hornConeThickeningIso.{u} i hi
  let D := hornConeOrdinalIso.{u} n
  let T := J ≫ C.hom
  let op := AugmentedSimplexCategory.tensorHomOf (finalEdgeOp n) (𝟙 ⦋0⦌)
  let k := finalTriangleStart.{u} n
  have hJoin : J ≫ hornConeMap i = straighteningJoinedOrdinalSimplex q φ (finalEdge n) := by
    dsimp only [J, straighteningJoinedOrdinalSimplex]
    rw [Category.assoc, straighteningJoinedSimplex_naturality, he]
  have hT : T ≫ R = cosimplicialThickening.{u}.map op := by
    change (J ≫ C.hom) ≫ R = _
    rw [Category.assoc, hornConeThickeningIso_map i hi, ← Category.assoc, hJoin]
    have hr := joinedOrdinal_restrict q φ (finalEdgeOp n) q
    change cosimplicialThickening.{u}.map op ≫ straighteningJoinedOrdinalSimplex q φ q =
      straighteningJoinedOrdinalSimplex q φ (finalEdge n ≫ q) at hr
    rw [Category.comp_id, ← hornConeOrdinalIso_inv] at hr
    rw [← hr]
    rw [Category.assoc, D.inv_hom_id]
    exact Category.comp_id (cosimplicialThickening.{u}.map op)
  have ht₀ : (cosimplicialThickening.{u}.map op).obj (triangleOrdinalVertex 0) = ⟨k⟩ :=
    congrArg (fun x ↦ SimplicialThickening.mk (ULift.up.{u} x)) (joinPointMap_castSucc (finalEdgeOp n) 0)
  have ht₁ : (cosimplicialThickening.{u}.map op).obj (triangleOrdinalVertex 1) = ⟨finalTriangleMiddle n⟩ :=
    congrArg (fun x ↦ SimplicialThickening.mk (ULift.up.{u} x)) (joinPointMap_castSucc (finalEdgeOp n) 1)
  have ht₂ : (cosimplicialThickening.{u}.map op).obj (triangleOrdinalVertex 2) = ⟨⊤⟩ :=
    congrArg (fun x ↦ SimplicialThickening.mk (ULift.up.{u} x)) (joinPointMap_last (finalEdgeOp n))
  let extract := fun x : SimplicialThickening (AppendedIndex.{u} n) ↦
    (⟨x.as⟩ : innerHornThickening.{u} i.castSucc)
  have h₀ : T.obj (triangleOrdinalVertex 0) = ⟨k⟩ :=
    by
      have h : R.obj (T.obj (triangleOrdinalVertex 0)) = ⟨k⟩ :=
        (congrArg (fun A : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ ordinals.{u}.obj ⦋n + 2⦌ ↦
          A.obj (triangleOrdinalVertex 0)) hT).trans ht₀
      exact congrArg extract h
  have h₂ : T.obj (triangleOrdinalVertex 2) = ⟨⊤⟩ :=
    by
      have h : R.obj (T.obj (triangleOrdinalVertex 2)) = ⟨⊤⟩ :=
        (congrArg (fun A : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ ordinals.{u}.obj ⦋n + 2⦌ ↦
          A.obj (triangleOrdinalVertex 2)) hT).trans ht₂
      exact congrArg extract h
  let U := triangleLongEdge.{u} ≫ homMap T h₀ h₂
  refine ⟨U, ?_, ?_⟩
  · have hTR := homMap_comp hT h₀ h₂ rfl rfl ht₀ ht₂
    change homMap T h₀ h₂ ≫ (R.map ⟨k⟩ ⟨⊤⟩ ≫ 𝟙 _) = _ at hTR
    rw [Category.comp_id] at hTR
    change (triangleLongEdge ≫ homMap T h₀ h₂) ≫ _ = _
    rw [Category.assoc, hTR]
    have hNat := thickeningTriangleEdge_naturality (x := triangleOrdinalVertex.{u} 0)
      (y := triangleOrdinalVertex 1) (z := triangleOrdinalVertex 2) op.toOrderHom.uliftMap
      (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
    rw [homMap, ← Category.assoc]
    refine (congrArg (· ≫ _) hNat).trans ?_
    exact pathTriangle_congr ht₀ ht₁ ht₂ _ _ _ _
  · let g := hornConeMapToThickening hi a
    let vx := baseOrdinalLabel.{u} (Fin.last n).castSucc
    let ve := straighteningEdgeLabel j φ e
    have hx : ve = vx :=
      ((straighteningEdgeLabel_map φ (Over.homMk j (Category.comp_id j) : Over.mk j ⟶ Over.mk q) e).symm.trans
        (congrArg (straighteningEdgeLabel q φ) he)).trans (finalEdge_label n)
    have hg : T ≫ g = J ≫ a.val := by
      change (J ≫ C.hom) ≫ (C.inv ≫ a.val) = _
      simp only [Category.assoc, C.hom_inv_id_assoc]
    let ax := hornConeMapToThickening_old hi a (Fin.last n).castSucc
    let ay := hornConeMapToThickening_apex hi a
    let fx := (congrArg a.val.obj (straighteningJoinedEdge_obj_source j φ e)).trans
      (congrArg (fun A : IdentityHornBase n ⟶ asSCat F.diagram.presheaf ↦ A.obj ve) a.property.1)
    let fy := (congrArg a.val.obj (straighteningJoinedEdge_obj_target j φ e)).trans a.property.2
    have hU := homMap_comp hg h₀ h₂ ax ay (fx.trans (congrArg (old F.diagram.presheaf) hx)) fy
    change (triangleLongEdge ≫ homMap T h₀ h₂) ≫ homMap g ax ay ∈ F.marked vx
    rw [Category.assoc, hU]
    have h := coneDiagramRead_joinedEdge j φ a e
    have hcast : homMap (J ≫ a.val) (fx.trans (congrArg (old F.diagram.presheaf) hx)) fy =
        homMap (J ≫ a.val) fx fy ≫ eqToHom (congrArg F.diagram.presheaf.value hx) := by
      simp only [homMap, Category.assoc, eqToHom_trans]
    rw [hcast, ← Category.assoc, ← h]
    exact (diagram_marked_cast_iff F hx _).2 hm

end HigherToposTheory

end

/-! ### Marks selected by the final coordinate -/

section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence TauCeti

universe u

abbrev finalAppendedIndex (n : ℕ) : Fin (n + 3) := (Fin.last (n + 1)).castSucc

theorem finalAppendedIndex_pos (n : ℕ) : 0 < finalAppendedIndex n := by
  change 0 < n + 1
  omega

abbrev finalAppendedIndex_lt (n : ℕ) : finalAppendedIndex n < Fin.last (n + 2) :=
  Fin.castSucc_lt_last _

abbrev finalColoredCoordinate (n : ℕ) : AppendedBoundaryCoordinates.{u} (finalAppendedIndex (n + 1)) :=
  ⟨finalTriangleStart (n + 1), by change 0 < n + 1; omega, by change n + 1 < n + 3; omega,
    by intro h; have h' := congrArg (fun x ↦ x.down.val) h; change n + 1 = n + 2 at h'; omega⟩

abbrev lastHornColoredVertices (n : ℕ) :
    Set ((nerve (Set (AppendedBoundaryCoordinates.{u} (finalAppendedIndex (n + 1))))) _⦋0⦌) :=
  {x | finalColoredCoordinate n ∈ nerveEquiv x}

theorem lastHornColoredVertices_top (n : ℕ) :
    nerveEquiv.symm (Set.univ : Set (AppendedBoundaryCoordinates.{u} (finalAppendedIndex (n + 1)))) ∈
      lastHornColoredVertices n := by
  change finalColoredCoordinate.{u} n ∈ nerveEquiv (nerveEquiv.symm
    (Set.univ : Set (AppendedBoundaryCoordinates.{u} (finalAppendedIndex (n + 1)))))
  rw [Equiv.apply_symm_apply]
  exact Set.mem_univ _

noncomputable abbrev lastHornColoredHom (n : ℕ) : MarkedSSet.{u} :=
  appendedHornColoredHom (finalAppendedIndex (n + 1)) (finalAppendedIndex_pos (n + 1))
    (finalAppendedIndex_lt (n + 1)) (lastHornColoredVertices n)

noncomputable abbrev lastHornChart (n : ℕ) :=
  markedHornPathCubeIso
    (show (⊥ : AppendedIndex.{u} (n + 1)) < ULift.up (finalAppendedIndex (n + 1)) from
      finalAppendedIndex_pos (n + 1))
    (show ULift.up (finalAppendedIndex (n + 1)) < (⊤ : AppendedIndex.{u} (n + 1)) from
      finalAppendedIndex_lt (n + 1))

set_option backward.isDefEq.respectTransparency false in
private theorem lastHornChart_vertical_factors (n : ℕ)
    (x : (nerve (Set (AppendedBoundaryCoordinates.{u} (finalAppendedIndex (n + 1))))) _⦋0⦌)
    (hx : x ∈ lastHornColoredVertices n) :
    ∃ (y : (nerve (SimplicialThickening.Path (⊥ : AppendedIndex.{u} (n + 1))
        (finalTriangleStart (n + 1)))) _⦋0⦌),
      vertexPrismEdge x ≫ (lastHornChart n).inv =
        lift (SSet.const y) (finalTriangleEdge (n + 1)) ≫
          eComp SSet.{u} (SimplicialThickening.mk ⊥) (.mk (finalTriangleStart (n + 1))) (.mk ⊤) := by
  refine hornPath_vertical_factors_finalTriangle (k := finalTriangleStart (n + 1))
    (c := finalTriangleMiddle (n + 1)) ?_ ?_ ?_ ?_ x hx
  · change 0 < n + 1
    omega
  · change n + 1 < n + 2
    omega
  · intro t ht htop
    have h : t.down.val = n + 1 ∨ t.down.val = n + 2 ∨ t.down.val = n + 3 := by
      change n + 1 ≤ t.down.val at ht
      change t.down.val ≤ n + 3 at htop
      omega
    exact h.imp (fun h ↦ ULift.ext (Fin.ext h))
      (Or.imp (fun h ↦ ULift.ext (Fin.ext h)) (fun h ↦ ULift.ext (Fin.ext h)))

set_option backward.isDefEq.respectTransparency false in
theorem lastHorn_markedHom_maps_target (n : ℕ) {B : SmallSimplicialCategory.{u}}
    {F : MarkedSimplicialPresheafDiagram B}
    (a : ordinals.{u}.obj ⦋n + 3⦌ ⟶ asSCat F.diagram.presheaf) (v w : B)
    (ax : a.obj ⟨⊥⟩ = old F.diagram.presheaf v)
    (ak : a.obj ⟨finalTriangleStart (n + 1)⟩ = old F.diagram.presheaf w)
    (ay : a.obj ⟨⊤⟩ = apex F.diagram.presheaf)
    (hm : finalTriangleEdge (n + 1) ≫ homMap a ak ay ∈ F.marked w)
    (e : (Δ[1] : SSet.{u}) ⟶ ordinalExtremeHom (n + 1))
    (he : e ∈ (lastHornColoredHom n).marked) :
    e ≫ homMap a ax ay ∈ F.marked v := by
  let C := lastHornChart.{u} n
  change e ≫ C.hom ∈ (verticalMarkedPrism _ (lastHornColoredVertices n)).marked at he
  rcases he with ⟨x, hx, h⟩ | ⟨x, h⟩
  · have heq : e = vertexPrismEdge x ≫ C.inv := by
      rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨y, hy⟩ := lastHornChart_vertical_factors n x hx
    rw [heq, hy, translate_of_homMap_comp a ax ak ay]
    exact F.action_mem _ hm
  · rw [eq_const_of_comp_eq_const C.hom h.symm]
    exact (F.value v).const_comp_mem _ _

set_option backward.isDefEq.respectTransparency false in
theorem lastHorn_markedHom_maps_source (n : ℕ) {B : SmallSimplicialCategory.{u}}
    {F : MarkedSimplicialPresheafDiagram B}
    (a : innerHornThickening.{u} (finalAppendedIndex (n + 1)) ⟶ asSCat F.diagram.presheaf) (v w : B)
    (ax : a.obj ⟨⊥⟩ = old F.diagram.presheaf v)
    (ak : a.obj ⟨finalTriangleStart (n + 1)⟩ = old F.diagram.presheaf w)
    (ay : a.obj ⟨⊤⟩ = apex F.diagram.presheaf)
    (t : (Δ[1] : SSet.{u}) ⟶ ((⟨finalTriangleStart (n + 1)⟩ :
      innerHornThickening.{u} (finalAppendedIndex (n + 1))) ⟶[SSet.{u}] ⟨⊤⟩))
    (ht : t ≫ (innerHornThickeningInclusion (finalAppendedIndex (n + 1))).map
      ⟨finalTriangleStart (n + 1)⟩ ⟨⊤⟩ = finalTriangleEdge (n + 1))
    (hm : t ≫ homMap a ak ay ∈ F.marked w)
    (e : (Δ[1] : SSet.{u}) ⟶ innerHornExtremeHom (finalAppendedIndex (n + 1)))
    (he : e ∈ ((lastHornColoredHom n).comap
      (innerHornExtremeHomInclusion (finalAppendedIndex (n + 1)))).marked) :
    e ≫ homMap a ax ay ∈ F.marked v := by
  let i := finalAppendedIndex (n + 1)
  let k := finalTriangleStart.{u} (n + 1)
  let R := innerHornThickeningInclusion.{u} i
  let I := innerHornExtremeHomInclusion.{u} i
  let C := lastHornChart.{u} n
  change (e ≫ I) ≫ C.hom ∈ (verticalMarkedPrism _ (lastHornColoredVertices n)).marked at he
  rcases he with ⟨x, hx, h⟩ | ⟨x, h⟩
  · have heq : e ≫ I = vertexPrismEdge x ≫ C.inv := by
      rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨y, hy⟩ := lastHornChart_vertical_factors n x hx
    let j := (hornHom (ULift.up i) (⊥ : AppendedIndex.{u} (n + 1)) k).ι
    have hk : k < ⊤ := by change n + 1 < n + 3; omega
    have : IsIso j := isIso_hornHom_ι _ (fun h ↦ hk.ne h.2)
    let y' := (inv j).app (op ⦋0⦌) y
    have hy' : (SSet.const y' : (Δ[1] : SSet.{u}) ⟶ _) ≫ j = SSet.const y := by
      dsimp only [y']
      rw [← SSet.const_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have he' : e = lift (SSet.const y') t ≫ eComp SSet.{u}
        (⟨⊥⟩ : innerHornThickening.{u} i) ⟨k⟩ ⟨⊤⟩ := by
      have : Mono I := inferInstanceAs (Mono (hornHom (ULift.up i) (⊥ : AppendedIndex.{u} (n + 1)) ⊤).ι)
      apply (cancel_mono I).1
      rw [heq, hy, Category.assoc]
      change _ = lift _ _ ≫ (eComp SSet.{u} (⟨⊥⟩ : innerHornThickening.{u} i) ⟨k⟩ ⟨⊤⟩ ≫
        (hornHom (ULift.up i) (⊥ : AppendedIndex.{u} (n + 1)) ⊤).ι)
      rw [HornThickening.eComp_ι, ← Category.assoc, lift_map]
      change _ = lift (SSet.const y' ≫ j) (t ≫ R.map ⟨k⟩ ⟨⊤⟩) ≫ _
      rw [hy', ht]
    rw [he', translate_of_homMap_comp a ax ak ay]
    exact F.action_mem _ hm
  · have heq : e ≫ (I ≫ C.hom) = SSet.const x := (Category.assoc _ _ _).symm.trans h.symm
    have : Mono I := inferInstanceAs (Mono (hornHom (ULift.up i) (⊥ : AppendedIndex.{u} (n + 1)) ⊤).ι)
    rw [eq_const_of_comp_eq_const (I ≫ C.hom) heq]
    exact (F.value v).const_comp_mem _ _

end HigherToposTheory

end

/-! ### The one-dimensional last horn -/

section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open LeanFormalizations.Quasicategories.CoherentWeight
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet TauCeti

universe u

abbrev lastZeroCoordinates := AppendedBoundaryCoordinates.{u} (1 : Fin 3)

noncomputable abbrev lastZeroChart :=
  markedHornPathCubeIso (show (⊥ : AppendedIndex.{u} 0) < ULift.up (1 : Fin 3) by decide)
    (show ULift.up (1 : Fin 3) < (⊤ : AppendedIndex.{u} 0) by decide)

set_option backward.isDefEq.respectTransparency false in
theorem lastZero_triangle_in_chart
    (x : (nerve (Set (lastZeroCoordinates.{u}))) _⦋0⦌) :
    vertexPrismEdge x ≫ (lastZeroChart.{u}).inv = finalTriangleEdge.{u} 0 := by
  let i : AppendedIndex.{u} 0 := ⊥
  let c : AppendedIndex.{u} 0 := ULift.up (1 : Fin 3)
  let j : AppendedIndex.{u} 0 := ⊤
  let E := lastZeroChart.{u}
  let z := vertexPrismEdge x ≫ E.inv
  let w := SSet.yonedaEquiv z
  have hv : (E.hom.app (op ⦋1⦌) w).2 =
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
    change SSet.yonedaEquiv ((z ≫ E.hom) ≫ snd _ _) = _
    rw [show z ≫ E.hom = vertexPrismEdge x by simp [z], vertexPrismEdge, lift_snd]
  have hvar (t : Fin 2) : c ∈ (w.obj t).I ↔ t = 1 := by
    change ((hornPaths.cubeIso (show i < c by decide) (show c < j by decide)).hom.app _ w).2 = _ at hv
    rw [hornPaths.cubeIso_hom_app] at hv
    have ht := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ v t) hv
    change (SSet.stdSimplex.objMk.{u} (hornPaths.throughVertex c w)) t = t at ht
    rw [SSet.stdSimplex.objMk_apply] at ht
    exact (hornPaths.throughVertex_eq_one_iff w t).symm.trans (congrArg (fun z ↦ z = 1) ht).to_iff
  apply SSet.yonedaEquiv.injective
  change w = _
  have hs₀ : (SSet.yonedaEquiv (finalTriangleEdge.{u} 0)).obj 0 =
      thickeningEndpointPath i j (by decide) := by
    change (SSet.yonedaEquiv (thickeningTriangleEdge (x := .mk i) (y := .mk c) (z := .mk j)
      (by decide) (by decide))).obj 0 = _
    unfold thickeningTriangleEdge
    rw [Equiv.apply_symm_apply]
    rfl
  have hs₁ : ((SSet.yonedaEquiv (finalTriangleEdge.{u} 0)).obj 1).I =
      (({i, c} : Set (AppendedIndex.{u} 0)) ∪ {c, j}) := by
    change ((SSet.yonedaEquiv (thickeningTriangleEdge (x := .mk i) (y := .mk c) (z := .mk j)
      (by decide) (by decide))).obj 1).I = _
    unfold thickeningTriangleEdge
    rw [Equiv.apply_symm_apply]
    rfl
  refine ComposableArrows.ext (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun a ↦ ?_)) (by subsingleton)
  have cover : a = i ∨ a = c ∨ a = j := by
    rcases a with ⟨a⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  fin_cases t
  · change a ∈ (w.obj 0).I ↔ a ∈ ((SSet.yonedaEquiv (finalTriangleEdge.{u} 0)).obj 0).I
    rw [hs₀]
    change _ ↔ a ∈ ({i, j} : Set (AppendedIndex.{u} 0))
    rcases cover with rfl | rfl | rfl
    · exact iff_of_true (w.obj 0).left (Or.inl rfl)
    · exact iff_of_false (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) ((hvar 0).1 h)) (by decide)
    · exact iff_of_true (w.obj 0).right (Or.inr rfl)
  · change a ∈ (w.obj 1).I ↔ a ∈ ((SSet.yonedaEquiv (finalTriangleEdge.{u} 0)).obj 1).I
    rw [hs₁]
    rcases cover with rfl | rfl | rfl
    · exact iff_of_true (w.obj 1).left (Or.inl (Or.inl rfl))
    · exact iff_of_true ((hvar 1).2 rfl) (Or.inl (Or.inr rfl))
    · exact iff_of_true (w.obj 1).right (Or.inr (Or.inr rfl))

set_option backward.isDefEq.respectTransparency false in
theorem lastZero_triangle_not_from_horn :
    ¬ ∃ (e : (Δ[1] : SSet.{u}) ⟶ innerHornExtremeHom (1 : Fin 3)),
      e ≫ innerHornExtremeHomInclusion 1 = finalTriangleEdge.{u} 0 := by
  rintro ⟨e, he⟩
  have hw := congrArg SSet.yonedaEquiv he
  rw [SSet.yonedaEquiv_comp] at hw
  have H : SSet.yonedaEquiv (finalTriangleEdge.{u} 0) ∈
      (hornHom (ULift.up (1 : Fin 3)) (⊥ : AppendedIndex.{u} 0) ⊤).obj (op ⦋1⦌) := by
    have h := (SSet.yonedaEquiv e).property
    exact hw ▸ h
  rw [hornHom_bot_top, mem_hornPaths_iff] at H
  have sole (k : AppendedIndex.{u} 0) (h₀ : ⊥ < k) (h₁ : k < ⊤) : k = ULift.up (1 : Fin 3) := by
    apply ULift.ext
    apply Fin.ext
    have hp : 0 < k.down.val := h₀
    have hq : k.down.val < 2 := h₁
    change k.down.val = 1
    omega
  rcases H with ⟨k, hk₀, hk₁, hkc, _⟩ | ⟨k, hk₀, hk₁, hk⟩
  · exact hkc (sole k hk₀ hk₁)
  · have h := sole k hk₀ hk₁
    subst k
    rcases hk with hk | hk
    · exact (by decide : (ULift.up (1 : Fin 3) : AppendedIndex.{u} 0) ≠ ⊥) hk
    · exact (by decide : (ULift.up (1 : Fin 3) : AppendedIndex.{u} 0) ≠ ⊤) hk

end HigherToposTheory

end
