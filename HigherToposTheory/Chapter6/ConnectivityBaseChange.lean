module

public import HigherToposTheory.Chapter6.DiagonalConnectivity
public import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# Base change of connective morphisms

The pullback of an `n`-connective morphism is `n`-connective: the first assertion of HTT Proposition
6.5.1.16(6), in every quasicategory with the exactness properties `ConnectivityAmbient`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-- Connectivity depends only on the underlying `1`-simplex. -/
theorem isNConnective_iff_of_edge_eq [C.Quasicategory] {a b a' b' : C _⦋0⦌}
    {f : Edge a b} {f' : Edge a' b'} (h : f.edge = f'.edge) (n : WithBot (WithTop ℕ)) :
    IsNConnective n f ↔ IsNConnective n f' :=
  isNConnective_iff_of_areHomotopic (h ▸ AreHomotopic.refl _) n

/-- An object of the slice over `x` is the vertex given by its structure map. -/
theorem overcategoryVertex_overVertexEdgeStruct (x : C _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    overcategoryVertex (overVertexEdgeStruct x v) = v := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  change _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge x v)) = _
  rw [Equiv.symm_apply_apply, overVertexEdge, Iso.hom_inv_id_assoc]

variable {t z : C _⦋0⦌} {e : Edge t z}

/-- Pullback along an edge preserves effective epimorphisms over its target. -/
theorem ConnectivityAmbient.isEffectiveEpimorphism_map_functor (hC : ConnectivityAmbient C)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {a b : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (σ : Edge a b)
    (hσ : IsEffectiveEpimorphism (σ.map (simplicialOvercategoryProjection _))) :
    IsEffectiveEpimorphism ((σ.map P.functor).map (simplicialOvercategoryProjection _)) := by
  let := hC.quasicategory
  have hs := (isPullbackSquare_swap _).2
    (P.isPullbackSquare_morphismSquare (SSet.yonedaEquiv.symm σ.edge))
  refine IsEffectiveEpimorphism.baseChange_of_isPullbackSquare hC.hasUniversalColimitsOfShape
    hC.exists_isInfinityColimit hs ?_ ?_ hσ
  · rw [P.yonedaEquiv_symm_map_projection, ← Category.assoc]
    simp
  · rw [P.yonedaEquiv_symm_map_functor, ← Category.assoc]
    simp

/-- **HTT Proposition 6.5.1.16(6), first assertion.** The pullback of an `n`-connective morphism is
`n`-connective. -/
theorem ConnectivityAmbient.isNConnective_functor (hC : ConnectivityAmbient C)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    {n : WithBot (WithTop ℕ)} (hv : IsNConnective n (overVertexEdgeStruct z v)) :
    IsNConnective n (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) v)) := by
  let := hC.quasicategory
  cases n with
  | bot => trivial
  | coe n =>
    refine ⟨?_, fun k hk ↦ ?_⟩
    · exact IsEffectiveEpimorphism.baseChange_of_isPullbackSquare hC.hasUniversalColimitsOfShape
        hC.exists_isInfinityColimit (P.isPullbackSquare_objectSquare v)
        (P.yonedaEquiv_symm_overVertexEdgeStruct v).symm
        (P.yonedaEquiv_symm_overVertexEdgeStruct_functor v).symm hv.1
    · have h := hv.2 k hk
      rw [overcategoryVertex_overVertexEdgeStruct] at h ⊢
      let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      obtain ⟨q, κ, -, hlim, hκ⟩ := h.exists_isConstantConeMorphism
      rw [hC.hasTrivialHomotopyGroup_iff (hκ.comp P.functor) (P.isLimitDiagram_comp_functor hlim)]
      refine (isEffectiveEpimorphism_iff_of_areHomotopic ?_).1
        (hC.isEffectiveEpimorphism_map_functor P hκ.apexEdge
          ((hC.hasTrivialHomotopyGroup_iff hκ hlim).1 h))
      have h' : ((hκ.apexEdge.map P.functor).map (simplicialOvercategoryProjection _)).edge =
          ((hκ.comp P.functor).apexEdge.map (simplicialOvercategoryProjection _)).edge :=
        congrArg ((simplicialOvercategoryProjection _).app (op ⦋1⦌))
          (hκ.apexEdge_comp_edge P.functor).symm
      exact h' ▸ AreHomotopic.refl _

end

end HigherToposTheory
