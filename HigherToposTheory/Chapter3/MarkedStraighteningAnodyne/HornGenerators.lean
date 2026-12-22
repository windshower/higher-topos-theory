module

public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConeLifting
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.HornCoordinates
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
import all HigherToposTheory.Chapter3.MarkedAnodyne
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import all HigherToposTheory.Chapter3.MarkedHornSliceGenerators
import all HigherToposTheory.Chapter3.MarkedSimplicialSets
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConeLifting
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.HornCoordinates
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Prisms
import all HigherToposTheory.Chapter3.RelativeMarkedPrism

/-!
# Straightening of the two horn families

The flat inner horns and the final-edge-marked last horns lift against the projective fibrations, including the marked interval.
-/

public section

/-! ### Transposing the flat inner horn lift -/

section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

universe u

/-- The first generator computation in Proposition 3.2.1.11 as a lifting statement on the
actual marked right adjoint over the identity-labeled simplex. -/
def identityInnerHornUnstraighteningLifting : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
    ∀ {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
      (p : F ⟶ G), projectiveFibrations _ p →
      HasLiftingProperty (sliceCell (flat.map Λ[n, i].ι) (𝟙 (Δ[n] : SSet.{u})))
        ((coherentMarkedUnstraighteningFunctor (𝟙 _)).map p)

/-- Transposing the actual inner-horn lifting square gives the first required projective lift. -/
theorem identityInnerHornUnstraighteningLifting_iff :
    identityInnerHornUnstraighteningLifting.{u} ↔
      ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
        identityStraighteningProjectiveLift.{u} (flat.map Λ[n, i].ι) := by
  constructor
  · intro h n i hi hj F G p hp
    exact ((coherentMarkedStraighteningAdjunction (𝟙 _)).hasLiftingProperty_iff
      (sliceCell (flat.map Λ[n, i].ι) (𝟙 (Δ[n] : SSet.{u}))) p).2 (h n i hi hj p hp)
  · intro h n i hi hj F G p hp
    exact ((coherentMarkedStraighteningAdjunction (𝟙 _)).hasLiftingProperty_iff
      (sliceCell (flat.map Λ[n, i].ι) (𝟙 (Δ[n] : SSet.{u}))) p).1 (h n i hi hj p hp)

end HigherToposTheory

end

/-! ### The flat inner horn generators -/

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

set_option backward.isDefEq.respectTransparency false in
private theorem identityStraighteningProjectiveLift_innerHorn_succ (n : ℕ) (i : Fin (n + 2))
    (hi : 0 < i) (hj : i < Fin.last (n + 1)) :
    identityStraighteningProjectiveLift.{u} (flat.map (horn (n + 1) i).ι) := by
  intro F G p hp
  refine ⟨fun {f g} sq ↦ ?_⟩
  let φ := hornBaseId.{u} n
  let j := (horn.{u} (n + 1) i).ι
  let q := 𝟙 (Δ[n + 1] : SSet.{u})
  let a : ConeDiagramHom φ j F := (coherentStraighteningMarkedEquiv j φ F.diagram.presheaf).symm f.hom
  let b : ConeDiagramHom φ q G := (coherentStraighteningMarkedEquiv q φ G.diagram.presheaf).symm g.hom
  have hfa : coneDiagramRead φ j F a = f.hom := Equiv.apply_symm_apply _ _
  have hgb : coneDiagramRead φ q G b = g.hom := Equiv.apply_symm_apply _ _
  have w : a.val ≫ map p.hom = hornConeMap i ≫ b.val := by
    suffices coneDiagramPost φ a p = coneDiagramPre φ j (Category.comp_id j) b from
      congrArg Subtype.val this
    apply (coherentStraighteningMarkedEquiv j φ G.diagram.presheaf).injective
    change coneDiagramRead φ j G (coneDiagramPost φ a p) =
      coneDiagramRead φ j G (coneDiagramPre φ j (Category.comp_id j) b)
    rw [coneDiagramRead_post, coneDiagramRead_pre, hfa, hgb]
    exact congrArg MarkedSimplicialPresheafDiagram.Hom.hom sq.w
  let a' := hornConeMapToThickening hi a
  let b' := simplexConeMapToOrdinal b
  let v := baseOrdinalLabel.{u} (0 : Fin (n + 2))
  have ax : a'.obj ⟨⊥⟩ = old F.diagram.presheaf v := hornConeMapToThickening_old hi a 0
  have ay : a'.obj ⟨⊤⟩ = apex F.diagram.presheaf := hornConeMapToThickening_apex hi a
  have bx : b'.obj ⟨⊥⟩ = old G.diagram.presheaf v := simplexConeMapToOrdinal_old b 0
  have by' : b'.obj ⟨⊤⟩ = apex G.diagram.presheaf := simplexConeMapToOrdinal_apex b
  have oldCoord (k : AppendedBoundaryCoordinates.{u} i.castSucc) :
      ∃ c : Fin (n + 2), k.val = ULift.up c.castSucc := by
    let c : Fin (n + 2) := ⟨k.val.down.val, k.property.2.1⟩
    exact ⟨c, by apply ULift.ext; exact Fin.ext rfl⟩
  have ha (k : AppendedBoundaryCoordinates.{u} i.castSucc) : ∃ v', a'.obj ⟨k.val⟩ = old F.diagram.presheaf v' := by
    obtain ⟨c, hc⟩ := oldCoord k
    rw [hc]
    exact ⟨_, hornConeMapToThickening_old hi a c⟩
  have hb (k : AppendedBoundaryCoordinates.{u} i.castSucc) : ∃ v', b'.obj ⟨k.val⟩ = old G.diagram.presheaf v' := by
    obtain ⟨c, hc⟩ := oldCoord k
    rw [hc]
    exact ⟨_, simplexConeMapToOrdinal_old b c⟩
  have hi' : 0 < i.castSucc := hi
  have hj' := Fin.castSucc_lt_last i
  obtain ⟨l, hl, hr, -⟩ := exists_lift_thickening_of_markedHom p hp i.castSucc hi' hj'
    (innerHornColoredVertices i.castSucc) (innerHornColoredVertices_top i hj)
    a' b' (coneDiagramThickeningSquare hi a b p w) v ax ay bx by'
    (innerHorn_markedHom_maps _ hi' hj' a' v ax ay ha)
    (innerHorn_markedHom_maps_target _ hi' hj' b' v bx by' hb)
  obtain ⟨m, hml, hmr, -⟩ := coneDiagramLiftOfThickening hi a b p l hl hr
  let lift : coherentMarkedStraightening (flat.obj (Δ[n + 1] : SSet.{u})) q φ ⟶ F :=
    coneDiagramReadMarked φ (M := flat.obj (Δ[n + 1] : SSet.{u})) q m
      (fun e he ↦ coneDiagramRead_flatEdge φ q m e he)
  refine CommSq.HasLift.mk' ⟨lift, ?_, ?_⟩
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    change (coherentStraighteningFunctor φ).map
      (Over.homMk j (Category.comp_id j) : Over.mk j ⟶ Over.mk q) ≫
        coneDiagramRead φ q F m = f.hom
    rw [← coneDiagramRead_pre, ← hfa]
    exact congrArg (coneDiagramRead φ j F) (Subtype.ext hml)
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    change coneDiagramRead φ q F m ≫ p.hom = g.hom
    rw [← coneDiagramRead_post, ← hgb]
    exact congrArg (coneDiagramRead φ q G) (Subtype.ext hmr)

theorem identityInnerHornUnstraighteningLifting_proof :
    identityInnerHornUnstraighteningLifting.{u} := by
  apply identityInnerHornUnstraighteningLifting_iff.2
  intro n i hi hj
  cases n with
  | zero =>
    have h : i = 0 := Fin.ext (by omega)
    rw [h] at hi
    exact False.elim (lt_irrefl _ hi)
  | succ n => exact identityStraighteningProjectiveLift_innerHorn_succ n i hi hj

end
end HigherToposTheory

end

/-! ### The identity-base last horn map -/

section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem lastHornSlice_lifting_iff (n : ℕ) :
    identityStraighteningProjectiveLift.{u} (lastHornInclusion n) ↔
      MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations (coherentRealization.obj (Δ[n + 1] : SSet.{u}))
        (coherentMarkedStraighteningMap (𝟙 _) (lastHornInclusion n)
          (p := (horn.{u} (n + 1) (Fin.last (n + 1))).ι) (q := 𝟙 (Δ[n + 1] : SSet.{u}))
          (Category.comp_id _)) := by
  with_unfolding_all rfl

end HigherToposTheory

end

/-! ### Preserving marked edges already in the horn -/

section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSimplicialPresheafDiagram

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The enriched lift preserves the mark of an edge that already has a marked
preimage in the original source. -/
private theorem coneDiagramRead_markedEdge_of_preimage
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    {M N : MarkedSSet.{u}} {q : M.obj ⟶ S} {r : N.obj ⟶ S}
    {k : M.obj ⟶ N.obj} (hk : k ≫ r = q)
    {F : MarkedSimplicialPresheafDiagram B}
    (a : coherentMarkedStraightening M q φ ⟶ F)
    (b : ConeDiagramHom φ r F)
    (h : coherentRelativeConeMap k hk φ ≫ b.val =
      ((coherentStraighteningMarkedEquiv q φ F.diagram.presheaf).symm a.hom).val)
    (e : (Δ[1] : SSet.{u}) ⟶ M.obj) (he : e ∈ M.marked) :
    straighteningJoinedEdge r φ (e ≫ k) ≫ SimplicialPresheafDiagram.component
      (coneDiagramRead φ r F b) (straighteningEdgeLabel r φ (e ≫ k)) ∈
        F.marked (straighteningEdgeLabel r φ (e ≫ k)) := by
  let m : Over.mk q ⟶ Over.mk r := Over.homMk k hk
  have ha : (coherentStraighteningFunctor φ).map m ≫ coneDiagramRead φ r F b = a.hom := by
    have hp : coneDiagramPre φ k hk b =
        (coherentStraighteningMarkedEquiv q φ F.diagram.presheaf).symm a.hom := Subtype.ext h
    rw [← coneDiagramRead_pre φ k hk b, hp]
    exact Equiv.apply_symm_apply _ _
  apply (joinedEdge_comp_mem_iff φ F m (coneDiagramRead φ r F b) e).1
  rw [ha]
  exact a.map_mem _ (straighteningJoinedEdge_mem M q φ he)

end HigherToposTheory

end

/-! ### The positive-dimensional cube for the last horn -/

section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem lastPositive_cone_lifts (n : ℕ)
    {F G : MarkedSimplicialPresheafDiagram (IdentityHornBase.{u} (n + 1))}
    (p : F ⟶ G) (hp : projectiveFibrations _ p)
    (a : ConeDiagramHom (hornBaseId (n + 1)) (horn (n + 2) (Fin.last (n + 2))).ι F)
    (b : ConeDiagramHom (hornBaseId (n + 1)) (𝟙 (Δ[n + 2] : SSet.{u})) G)
    (w : a.val ≫ map p.hom = hornConeMap (Fin.last (n + 2)) ≫ b.val)
    (am : ∀ (e : (Δ[1] : SSet.{u}) ⟶ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u})),
      e ≫ Λ[n + 2, Fin.last (n + 2)].ι = finalEdge (n + 1) →
      straighteningJoinedEdge Λ[n + 2, Fin.last (n + 2)].ι (hornBaseId (n + 1)) e ≫
        SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId (n + 1)) _ F a) _ ∈ F.marked _)
    (bm : straighteningJoinedEdge (𝟙 (Δ[n + 2] : SSet.{u})) (hornBaseId (n + 1)) (finalEdge (n + 1)) ≫
        SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId (n + 1)) _ G b) _ ∈ G.marked _) :
    ∃ m : ConeDiagramHom (hornBaseId (n + 1)) (𝟙 (Δ[n + 2] : SSet.{u})) F,
      hornConeMap (Fin.last (n + 2)) ≫ m.val = a.val ∧ m.val ≫ map p.hom = b.val := by
  let i := Fin.last (n + 2)
  let hi : 0 < i := Fin.last_pos
  let a' := hornConeMapToThickening hi a
  let b' := simplexConeMapToOrdinal b
  let v := baseOrdinalLabel.{u} (0 : Fin (n + 3))
  let k := (Fin.last (n + 1)).castSucc
  let u := baseOrdinalLabel.{u} k
  have ax : a'.obj ⟨⊥⟩ = old F.diagram.presheaf v := hornConeMapToThickening_old hi a 0
  have ay : a'.obj ⟨⊤⟩ = apex F.diagram.presheaf := hornConeMapToThickening_apex hi a
  have bx : b'.obj ⟨⊥⟩ = old G.diagram.presheaf v := simplexConeMapToOrdinal_old b 0
  have by' : b'.obj ⟨⊤⟩ = apex G.diagram.presheaf := simplexConeMapToOrdinal_apex b
  have ak := hornConeMapToThickening_old hi a k
  have bk := simplexConeMapToOrdinal_old b k
  have hi' : 0 < i.castSucc := hi
  have hj' := Fin.castSucc_lt_last i
  obtain ⟨e, -, he⟩ := exists_marked_finalEdge_preimage.{u} n
  obtain ⟨t, ht, htm⟩ := finalSuffix_has_marked_preimage a e he (am e he)
  have hbm : finalTriangleEdge (n + 1) ≫ homMap b' bk by' ∈ G.marked u := by
    rw [finalTriangleEdge_eval b]
    exact (diagram_marked_cast_iff G (finalEdge_label (n + 1)) _).2 bm
  obtain ⟨l, hl, hr, -⟩ := exists_lift_thickening_of_markedHom p hp i.castSucc hi' hj'
    (lastHornColoredVertices.{u} n) (lastHornColoredVertices_top.{u} n) a' b'
    (coneDiagramThickeningSquare hi a b p w) v ax ay bx by'
    (lastHorn_markedHom_maps_source n a' v u ax ak ay t ht htm)
    (lastHorn_markedHom_maps_target n b' v u bx bk by' hbm)
  obtain ⟨m, hml, hmr, -⟩ := coneDiagramLiftOfThickening hi a b p l hl hr
  exact ⟨m, hml, hmr⟩

end HigherToposTheory

end

/-! ### The marked interval -/

section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem lastZero_cone_lifts
    {F G : MarkedSimplicialPresheafDiagram (IdentityHornBase.{u} 0)}
    (p : F ⟶ G) (hp : projectiveFibrations _ p)
    (a : ConeDiagramHom (hornBaseId 0) (horn 1 (Fin.last 1)).ι F)
    (b : ConeDiagramHom (hornBaseId 0) (𝟙 (Δ[1] : SSet.{u})) G)
    (w : a.val ≫ map p.hom = hornConeMap (Fin.last 1) ≫ b.val)
    (bm : straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) (hornBaseId 0) (finalEdge 0) ≫
        SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId 0) _ G b) _ ∈ G.marked _) :
    ∃ m : ConeDiagramHom (hornBaseId 0) (𝟙 (Δ[1] : SSet.{u})) F,
      hornConeMap (Fin.last 1) ≫ m.val = a.val ∧ m.val ≫ map p.hom = b.val ∧
        straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) (hornBaseId 0) (finalEdge 0) ≫
        SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId 0) _ F m) _ ∈ F.marked _ := by
  let i : Fin 2 := Fin.last 1
  let hi : 0 < i := Fin.last_pos
  let φ := hornBaseId.{u} 0
  let q := 𝟙 (Δ[1] : SSet.{u})
  let a' := hornConeMapToThickening hi a
  let b' := simplexConeMapToOrdinal b
  let v := baseOrdinalLabel.{u} (0 : Fin 2)
  have ax : a'.obj ⟨⊥⟩ = old F.diagram.presheaf v := hornConeMapToThickening_old hi a 0
  have ay : a'.obj ⟨⊤⟩ = apex F.diagram.presheaf := hornConeMapToThickening_apex hi a
  have bx : b'.obj ⟨⊥⟩ = old G.diagram.presheaf v := simplexConeMapToOrdinal_old b 0
  have by' : b'.obj ⟨⊤⟩ = apex G.diagram.presheaf := simplexConeMapToOrdinal_apex b
  let hi' : 0 < i.castSucc := hi
  let hj' := Fin.castSucc_lt_last i
  let E : Set ((nerve (Set (lastZeroCoordinates.{u}))) _⦋0⦌) := Set.univ
  let C := appendedHornColoredHom i.castSucc hi' hj' E
  let k := innerHornExtremeHomInclusion.{u} i.castSucc
  let chart := lastZeroChart.{u}
  have ha (e : (Δ[1] : SSet.{u}) ⟶ innerHornExtremeHom i.castSucc)
      (he : e ∈ (C.comap k).marked) : e ≫ homMap a' ax ay ∈ F.marked v := by
    change (e ≫ k) ≫ chart.hom ∈ (verticalMarkedPrism _ E).marked at he
    rcases he with ⟨x, -, hx⟩ | ⟨x, hx⟩
    · have hu : e ≫ k = finalTriangleEdge.{u} 0 := by
        rw [← lastZero_triangle_in_chart x, hx, Category.assoc, chart.hom_inv_id]
        exact (Category.comp_id _).symm
      exact False.elim (lastZero_triangle_not_from_horn ⟨e, hu⟩)
    · have heq : e ≫ (k ≫ chart.hom) = SSet.const x := (Category.assoc _ _ _).symm.trans hx.symm
      have : Mono k := inferInstanceAs (Mono (TauCeti.hornHom
        (ULift.up (1 : Fin 3)) (⊥ : AppendedIndex.{u} 0) ⊤).ι)
      rw [eq_const_of_comp_eq_const (k ≫ chart.hom) heq]
      exact (F.value v).const_comp_mem _ _
  have hb (e : (Δ[1] : SSet.{u}) ⟶ ordinalExtremeHom 0)
      (he : e ∈ C.marked) : e ≫ homMap b' bx by' ∈ G.marked v := by
    change e ≫ chart.hom ∈ (verticalMarkedPrism _ E).marked at he
    rcases he with ⟨x, -, hx⟩ | ⟨x, hx⟩
    · have hu : e = finalTriangleEdge.{u} 0 := by
        rw [← lastZero_triangle_in_chart x, hx, Category.assoc, chart.hom_inv_id]
        exact (Category.comp_id _).symm
      rw [hu, finalTriangleEdge_eval b]
      exact (diagram_marked_cast_iff G (finalEdge_label 0) _).2 bm
    · rw [eq_const_of_comp_eq_const chart.hom hx.symm]
      exact (G.value v).const_comp_mem _ _
  have he : finalTriangleEdge.{u} 0 ∈ C.marked := by
    let x : (nerve (Set lastZeroCoordinates.{u})) _⦋0⦌ := nerveEquiv.symm Set.univ
    change finalTriangleEdge.{u} 0 ≫ chart.hom ∈ (verticalMarkedPrism _ E).marked
    have hx : finalTriangleEdge.{u} 0 ≫ chart.hom = vertexPrismEdge x := by
      rw [← lastZero_triangle_in_chart x, Category.assoc, chart.inv_hom_id]
      exact Category.comp_id _
    rw [hx]
    exact Or.inl ⟨x, Set.mem_univ _, rfl⟩
  obtain ⟨l, hl, hr, hmark⟩ := exists_lift_thickening_of_markedHom p hp i.castSucc hi' hj'
    E (Set.mem_univ _) a' b' (coneDiagramThickeningSquare hi a b p w) v ax ay bx by' ha hb
  obtain ⟨m, hml, hmr, hchart⟩ := coneDiagramLiftOfThickening hi a b p l hl hr
  have hfinal : straighteningJoinedEdge q φ (finalEdge.{u} 0) ≫ SimplicialPresheafDiagram.component
      (coneDiagramRead φ q F m) (straighteningEdgeLabel q φ (finalEdge 0)) ∈
      F.marked (straighteningEdgeLabel q φ (finalEdge 0)) := by
    have ht : finalTriangleEdge.{u} 0 ≫ homMap (simplexConeMapToOrdinal m)
      (simplexConeMapToOrdinal_old m (Fin.last 0).castSucc) (simplexConeMapToOrdinal_apex m) ∈ F.marked v := by
      rw [homMap_congr_functor hchart (simplexConeMapToOrdinal_old m (Fin.last 0).castSucc)
        (simplexConeMapToOrdinal_apex m)
        ((congrArg (fun T : innerHornThickening.{u} i.castSucc ⟶ asSCat F.diagram.presheaf ↦ T.obj ⟨⊥⟩) hl).trans ax)
        ((congrArg (fun T : innerHornThickening.{u} i.castSucc ⟶ asSCat F.diagram.presheaf ↦ T.obj ⟨⊤⟩) hl).trans ay)]
      exact hmark _ he
    rw [finalTriangleEdge_eval m] at ht
    exact (diagram_marked_cast_iff F (finalEdge_label 0) _).1 ht
  exact ⟨m, hml, hmr, hfinal⟩

end HigherToposTheory

end

/-! ### The last horn generators -/

section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

universe u

set_option backward.isDefEq.respectTransparency false in
theorem identityStraighteningProjectiveLift_lastHorn_exact (n : ℕ) :
    identityStraighteningProjectiveLift.{u} (lastHornInclusion n) := by
  apply (lastHornSlice_lifting_iff n).2
  let φ := hornBaseId.{u} n
  let j := (horn.{u} (n + 1) (Fin.last (n + 1))).ι
  let q := 𝟙 (Δ[n + 1] : SSet.{u})
  let M := (stdSimplexFinalEdgeMarked.{u} n).comap j
  let N := stdSimplexFinalEdgeMarked.{u} n
  apply markedStraighteningMap_lifts_of_cone_lifts
  intro F G p hp f g a b hfa hgb w
  have bm : straighteningJoinedEdge q φ (finalEdge n) ≫
      SimplicialPresheafDiagram.component (coneDiagramRead φ q G b) _ ∈ G.marked _ := by
    rw [hgb]
    exact g.map_mem _ (straighteningJoinedEdge_mem N q φ (Or.inl rfl))
  suffices ∃ m : ConeDiagramHom φ q F,
      hornConeMap (Fin.last (n + 1)) ≫ m.val = a.val ∧
        m.val ≫ SimplicialPresheaf.Correspondence.map p.hom = b.val ∧
          straighteningJoinedEdge q φ (finalEdge n) ≫
            SimplicialPresheafDiagram.component (coneDiagramRead φ q F m) _ ∈ F.marked _ by
    obtain ⟨m, hml, hmr, hm⟩ := this
    refine ⟨m, hml, hmr, ?_⟩
    change ∀ (e : (Δ[1] : SSet.{u}) ⟶ (Δ[n + 1] : SSet.{u})), e ∈ N.marked → _
    rintro e (rfl | ⟨x, rfl⟩)
    · exact hm
    · exact coneDiagramRead_flatEdge φ q m (SSet.const x) ⟨x, rfl⟩
  cases n with
  | zero => exact lastZero_cone_lifts p hp a b w bm
  | succ n =>
    have am (e : (Δ[1] : SSet.{u}) ⟶ M.obj) (he : e ≫ j = finalEdge (n + 1)) :
        straighteningJoinedEdge j φ e ≫
          SimplicialPresheafDiagram.component (coneDiagramRead φ j F a) _ ∈ F.marked _ := by
      rw [hfa]
      exact f.map_mem _ (straighteningJoinedEdge_mem M j φ (Or.inl he))
    obtain ⟨m, hml, hmr⟩ := lastPositive_cone_lifts n p hp a b w am bm
    refine ⟨m, hml, hmr, ?_⟩
    obtain ⟨e, he, he'⟩ := exists_marked_finalEdge_preimage.{u} n
    rw [← he']
    have ha : a = (coherentStraighteningMarkedEquiv j φ F.diagram.presheaf).symm f.hom :=
      (coherentStraighteningMarkedEquiv j φ F.diagram.presheaf).injective
        (hfa.trans (Equiv.apply_symm_apply _ _).symm)
    exact coneDiagramRead_markedEdge_of_preimage φ (M := M) (N := N) (k := j)
      (Category.comp_id j) f m (hml.trans (congrArg Subtype.val ha)) e he

end HigherToposTheory

end
