module

public import HigherToposTheory.Chapter3.CartesianSliceBaseChangeQuillenEquivalence
public import HigherToposTheory.Chapter3.MarkingEnlargement
public import HigherToposTheory.Chapter3.MarkedMappingOverPoint
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter3.CartesianStrongInverse

/-!
# The two Cartesian fibration notions

[HTT Warning 3.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=178)
(April 2017, printed p. 160). Already over the point, the projection of
the minimally marked walking isomorphism is Cartesian on the underlying
simplicial sets and fails the marked model lifting test. In the other
direction, the inclusion of the final vertex of the naturally marked
walking edge passes the marked model lifting test and has no Cartesian
lift of the forward edge at that vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

namespace CartesianModelFibrationDistinction

noncomputable section

abbrev Base : SSet.{u} := Δ[0]
abbrev Interval : SSet.{u} := Δ[1]

private theorem interval_quasicategory : (Interval.{u}).Quasicategory :=
  quasicategory_stdSimplex 1

attribute [local instance] interval_quasicategory

/-- The point of the marked slice over the point. -/
abbrev markedPoint : MarkedSSetOver Base.{u} := Over.mk (𝟙 (sharp.obj Base.{u}))

/-- The projection of a marked object to the point of its slice. -/
def toMarkedPoint (Y : MarkedSSetOver Base.{u}) : Y ⟶ markedPoint.{u} :=
  Over.homMk Y.hom (Category.comp_id _)

private theorem comp_toMarkedPoint {X Y : MarkedSSetOver Base.{u}} (f : X ⟶ Y) :
    f ≫ toMarkedPoint Y = toMarkedPoint X :=
  Over.OverMorphism.ext (Over.w f)

private theorem interval_hom_ext {T : SSet.{u}} {a b : T ⟶ Interval.{u}}
    (h : ∀ x : T _⦋0⦌, a.app (op ⦋0⦌) x = b.app (op ⦋0⦌) x) : a = b := by
  ext d x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  let v := SimplexCategory.const ⦋0⦌ d.unop i
  have hv := h (T.map v.op x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hv
  exact congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom 0) hv

private theorem eval_flatMapOverVertex {U V : MarkedSSetOver Base.{u}}
    (f : U ⟶ V) (x : U.left.obj _⦋0⦌) :
    flatMapOverVertexEquiv U V f ≫ flatMapOverPointInclusion U V ≫ evalAtVertex x V.left.obj =
      SSet.const (f.left.hom.app (op ⦋0⦌) x) := by
  have h := flatMapOverEquiv_vertex f
  rw [flatMapOverEquiv_apply_coe] at h
  have ht := congrArg (flatMapEquiv Base.{u} U.left V.left).symm h
  rw [Equiv.symm_apply_apply] at ht
  rw [show flatMapOverPointInclusion U V =
      (flatMapOver U V).ι ≫ (ihomSubcomplex U.left V.left).ι from rfl,
    ← Category.assoc, ← Category.assoc, ht, flatMapEquiv_symm_ι,
    comp_evalAtVertex, uncurry_curry]
  change lift (SSet.const x) (𝟙 Base.{u}) ≫ (β_ U.left.obj Base.{u}).hom ≫
      snd Base.{u} U.left.obj ≫ f.left.hom = _
  rw [braiding_hom_snd_assoc, lift_fst_assoc, SSet.const_comp]

/-- A Cartesian equivalence detects equality of two actual maps into
the naturally marked walking edge over the point. -/
theorem precomp_injective_walkingEdge {U V : MarkedSSetOver Base.{u}} (i : U ⟶ V)
    (hi : IsCartesianEquivalence i) :
    Function.Injective (fun b : V ⟶ naturalOverPoint Interval.{u} ↦ i ≫ b) := by
  intro b c h
  change i ≫ b = i ≫ c at h
  let Q := naturalOverPoint Interval.{u}
  let r := flatMapOverPrecomp i Q
  have hr : SimplicialMap.IsCategoricalEquivalence r :=
    hi _ (isCartesianFibration_toPoint Interval.{u})
  let F := mapHomotopyCategory r
  have : F.IsEquivalence := hr.isEquivalence_mapHomotopyCategory
  let v (f : V ⟶ Q) := HomotopyCategory.mk (SSet.yonedaEquiv (flatMapOverVertexEquiv V Q f))
  have eqVertex :
      r.app (op ⦋0⦌) (SSet.yonedaEquiv (flatMapOverVertexEquiv V Q b)) =
        r.app (op ⦋0⦌) (SSet.yonedaEquiv (flatMapOverVertexEquiv V Q c)) := by
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
      flatMapOverVertexEquiv_precomp, flatMapOverVertexEquiv_precomp, h]
  have eq : F.obj (v b) = F.obj (v c) := congrArg HomotopyCategory.mk eqVertex
  let e := F.preimageIso (eqToIso eq)
  apply Over.OverMorphism.ext
  apply MarkedSSet.hom_ext
  apply interval_hom_ext
  intro x
  let E := mapHomotopyCategory (flatMapOverPointInclusion V Q ≫ evalAtVertex x Q.left.obj)
  have he (f : V ⟶ Q) : E.obj (v f) = HomotopyCategory.mk (f.left.hom.app (op ⦋0⦌) x) := by
    have hv : (flatMapOverPointInclusion V Q ≫ evalAtVertex x Q.left.obj).app (op ⦋0⦌)
        (SSet.yonedaEquiv (flatMapOverVertexEquiv V Q f)) = f.left.hom.app (op ⦋0⦌) x := by
      rw [← SSet.yonedaEquiv_comp, eval_flatMapOverVertex, SSet.yonedaEquiv_const]
    exact congrArg HomotopyCategory.mk hv
  let j := eqToIso (he b).symm ≪≫ E.mapIso e ≪≫ eqToIso (he c)
  apply SSet.stdSimplex.ext
  intro k
  obtain rfl : k = 0 := Fin.eq_zero k
  exact le_antisymm (le_of_hom_homotopyCategory_stdSimplex j.hom)
    (le_of_hom_homotopyCategory_stdSimplex j.inv)

/-- The marked final endpoint of the actual walking edge over the point. -/
def markedFinalEndpoint : markedPoint.{u} ⟶ naturalOverPoint Interval.{u} :=
  Over.homMk
    ⟨stdSimplex.δ (0 : Fin 2), fun {e} _ ↦ by
      obtain rfl : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      change (SSet.const (X := Interval.{u}) (Y := Base.{u}) (stdSimplex.obj₀Equiv.symm 0) ≫
         stdSimplex.δ (0 : Fin 2)) ∈ (naturalOverPoint Interval.{u}).left.marked
      rw [SSet.const_comp]
      exact (naturalOverPoint Interval.{u}).left.const_mem _⟩
    (MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The marked final endpoint lifts against every actual Cartesian trivial
cofibration. The only possible lift into its domain is the map to the point. -/
theorem rlp_markedFinalEndpoint :
    (cofibrationsOver Base.{u} ⊓ cartesianEquivalences Base.{u}).rlp markedFinalEndpoint.{u} := by
  intro U V i hi
  constructor
  intro a b sq
  refine ⟨⟨toMarkedPoint V, ?_, ?_⟩⟩
  · rw [comp_toMarkedPoint]
    exact Over.OverMorphism.ext ((Over.w a).symm.trans (Category.comp_id _))
  · apply precomp_injective_walkingEdge i hi.2
    change i ≫ (toMarkedPoint V ≫ markedFinalEndpoint) = i ≫ b
    rw [← Category.assoc, comp_toMarkedPoint, ← sq.w]
    congr 1
    exact Over.OverMorphism.ext ((Over.w a).symm.trans (Category.comp_id _))

/-- The underlying final endpoint fails the Cartesian lift of the forward
edge at its terminal vertex. -/
theorem markedFinalEndpoint_not_cartesian :
    ¬ IsCartesianFibration markedFinalEndpoint.{u}.left.hom := by
  intro h
  obtain ⟨e, _, he, _⟩ := h.2 (𝟙 Interval.{u}) (𝟙 Base.{u}) (by
    change 𝟙 Base.{u} ≫ stdSimplex.δ (0 : Fin 2) = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Interval.{u}
    rw [Category.id_comp, Category.comp_id])
  change e ≫ stdSimplex.δ (0 : Fin 2) = 𝟙 Interval.{u} at he
  have hw : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hw] at he
  have hverts := congrArg (fun f : Interval.{u} ⟶ Interval.{u} ↦
    (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) 0) he
  exact (by decide : (1 : Fin 2) ≠ 0) hverts

/-- The minimally marked walking isomorphism over the point. -/
abbrev flatWalkingIso : MarkedSSetOver Base.{u} := overPoint (flat.obj SSet.coherentIso.{u})

/-- The literal projection of the minimally marked walking isomorphism. -/
abbrev flatWalkingIsoProjection : flatWalkingIso.{u} ⟶ markedPoint.{u} := toMarkedPoint _

/-- The projection of the walking isomorphism is Cartesian on underlying
simplicial sets. -/
theorem flatWalkingIsoProjection_cartesian :
    IsCartesianFibration flatWalkingIsoProjection.{u}.left.hom := by
  have : SSet.coherentIso.{u}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  exact isCartesianFibration_toPoint SSet.coherentIso.{u}

private theorem walkingIso_forward_not_marked :
    SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge ∉ (flatWalkingIso.{u}).left.marked := by
  rintro ⟨x, hx⟩
  have h : (Edge.id x).edge = SSet.coherentIso.hom.edge := by
    calc
      (Edge.id x).edge = SSet.yonedaEquiv (SSet.const (X := Interval.{u}) x) := by
        rw [Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
          stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      _ = SSet.coherentIso.hom.edge := by rw [hx, Equiv.apply_symm_apply]
  have h₀ := (Edge.id x).src_eq.symm.trans
    ((congrArg (SSet.coherentIso.{u}.δ 1) h).trans SSet.coherentIso.hom.src_eq)
  have h₁ := (Edge.id x).tgt_eq.symm.trans
    ((congrArg (SSet.coherentIso.{u}.δ 0) h).trans SSet.coherentIso.hom.tgt_eq)
  exact Bool.false_ne_true (congrArg (fun v : SSet.coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (h₀.symm.trans h₁))

/-- The projection fails the marked test on the actual anodyne marking
enlargement of the walking isomorphism. -/
theorem not_rlp_flatWalkingIsoProjection :
    ¬ (cofibrationsOver Base.{u} ⊓ cartesianEquivalences Base.{u}).rlp
      flatWalkingIsoProjection.{u} := by
  intro h
  have : SSet.coherentIso.{u}.KanComplex := coherentIso_kanComplex
  let Q := overPoint (sharp.obj SSet.coherentIso.{u})
  let i : flatWalkingIso.{u} ⟶ Q :=
    Over.homMk (flatToSharp.app _) (MarkedSSet.hom_ext (Category.id_comp _))
  have hi : cofibrationsOver Base.{u} i :=
    (cofibrations_iff _).2 (show Mono (𝟙 SSet.coherentIso.{u}) from inferInstance)
  have hw : cartesianEquivalences Base.{u} i :=
    isCartesianEquivalence_of_markedAnodyne i (markedAnodyne_flatToSharp _)
  have sq : CommSq (𝟙 flatWalkingIso.{u}) i flatWalkingIsoProjection.{u} (toMarkedPoint Q) := by
    constructor
    rw [Category.id_comp, comp_toMarkedPoint]
  obtain ⟨l⟩ := ((h i ⟨hi, hw⟩).sq_hasLift sq).exists_lift
  have hl : l.l.left.hom = 𝟙 SSet.coherentIso.{u} := by
    have hh := congrArg (fun f : flatWalkingIso.{u} ⟶ flatWalkingIso.{u} ↦ f.left.hom) l.fac_left
    change 𝟙 SSet.coherentIso.{u} ≫ l.l.left.hom = 𝟙 SSet.coherentIso.{u} at hh
    simpa only [Category.id_comp] using hh
  let e := SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
  have hm : e ≫ l.l.left.hom ∈ (flatWalkingIso.{u}).left.marked :=
    l.l.left.map_mem (show e ∈ Q.left.marked from trivial)
  exact walkingIso_forward_not_marked (by simpa only [hl, Category.comp_id] using hm)

/-- Over any simplicial set, fibrancy in the actual model identifies the
naturally marked Cartesian fibrations up to isomorphism over the original base. -/
theorem isFibrant_iff_exists_iso_natural_cartesianModel {S : SSet.{u}}
    [ModelCategory (MarkedSSetOver S)]
    (hF : fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp)
    (Y : MarkedSSetOver S) :
    IsFibrant Y ↔ ∃ (X : SSet.{u}) (p : X ⟶ S) (hp : IsCartesianFibration p),
      Nonempty (Y ≅ MarkedSSetOver.mk (natural p hp) p) :=
  (isFibrant_iff_cartesianFibrant hF Y).trans (isCartesianFibrant_iff_exists_iso_natural Y)

/-- **HTT Warning 3.1.3.8.** The two literal maps separate Cartesian fibrations
of simplicial sets and fibrations in the actual Cartesian model structure. -/
theorem exists_cartesian_model_fibration_distinction :
    ∃ M : ModelCategory (MarkedSSetOver Base.{u}), letI := M
      HomotopicalAlgebra.cofibrations (MarkedSSetOver Base.{u}) = cofibrationsOver Base.{u} ∧
      weakEquivalences (MarkedSSetOver Base.{u}) = cartesianEquivalences Base.{u} ∧
      fibrations (MarkedSSetOver Base.{u}) =
        (cofibrationsOver Base.{u} ⊓ cartesianEquivalences Base.{u}).rlp ∧
      IsCartesianFibration flatWalkingIsoProjection.{u}.left.hom ∧
      ¬ Fibration flatWalkingIsoProjection.{u} ∧
      Fibration markedFinalEndpoint.{u} ∧
      ¬ IsCartesianFibration markedFinalEndpoint.{u}.left.hom := by
  obtain ⟨M, _, hC, hW, hF, _, _, _⟩ := exists_cartesianModelCategory Base.{u}
  let := M
  exact ⟨M, hC, hW, hF, flatWalkingIsoProjection_cartesian,
    by simpa only [fibration_iff, hF] using not_rlp_flatWalkingIsoProjection.{u},
    by simpa only [fibration_iff, hF] using rlp_markedFinalEndpoint.{u},
    markedFinalEndpoint_not_cartesian⟩

end

end CartesianModelFibrationDistinction

end HigherToposTheory.MarkedSSet
