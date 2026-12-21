module

import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter4.IdempotentCoherence
import HigherToposTheory.Chapter5.RawCoherentBoundaryHomotopy
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.CoherentBoundary
open HigherToposTheory.CoherentBoundaryHomotopy
open HigherToposTheory.CoherentNerveBoundaryFillers HigherToposTheory.RealizedCoherentBoundary
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow (asSCat)
open scoped Simplicial

namespace CoherentNerveBoundaryFillerExamples

noncomputable section

private abbrev target := cosimplicialThickening.{0}.obj ⦋2⦌

private def edgeLabels : Vertices.{0} 0 →o Vertices.{0} 1 :=
  ⟨fun i ↦ ULift.up (if i.down = 0 then 0 else 2), by
    rintro ⟨i⟩ ⟨j⟩ hij
    change i ≤ j at hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def boundaryFunctor : coherentRealization.obj (∂Δ[1] : SSet.{0}) ⟶ target :=
  coherentBoundaryToThickening 0 ≫ SimplicialThickening.functor edgeLabels

private def fixedBoundary : (∂Δ[1] : SSet.{0}) ⟶ simplicialNerveFunctor.obj target :=
  coherentRealizationAdjunction.homEquiv _ _ boundaryFunctor

private def edge : NerveFillers fixedBoundary := by
  refine ⟨coherentRealizationAdjunction.homEquiv _ _
    ((coherentRealizationStdSimplexIso.app ⦋1⦌).hom ≫
      SimplicialThickening.functor edgeLabels), ?_⟩
  rw [← coherentRealizationAdjunction.homEquiv_naturality_left]
  exact congrArg (coherentRealizationAdjunction.homEquiv _ _) (Category.assoc _ _ _).symm

-- The edge between the two designated vertices obtained by the ordinal map
-- can also be recovered from the cubical filler extracted from it.
example : (fillerEquiv fixedBoundary).symm (endpointFiller fixedBoundary edge) = edge := by
  rw [← fillerEquiv_apply, Equiv.symm_apply_apply]

private theorem endpoint_label (j : Fin 2) :
    (boundaryAdjunct fixedBoundary).obj (boundaryVertex 0 j) =
      ⟨edgeLabels (ULift.up j)⟩ := by
  have h : boundaryAdjunct fixedBoundary = boundaryFunctor :=
    (coherentRealizationAdjunction.homEquiv _ _).symm_apply_apply boundaryFunctor
  rw [h]
  change SimplicialThickening.mk
    (edgeLabels ((coherentBoundaryToThickening 0).obj (boundaryVertex 0 j)).as) = _
  rw [boundaryVertex_label]

-- The vertices selected by the fixed boundary really are distinct in the target.
example : (boundaryAdjunct fixedBoundary).obj (boundaryVertex 0 0) ≠
    (boundaryAdjunct fixedBoundary).obj (boundaryVertex 0 1) := by
  rw [endpoint_label, endpoint_label]
  intro h
  have h' := congrArg (fun a : target ↦ a.as.down.val) h
  exact (by decide : (0 : ℕ) ≠ 2) h'

private def toEndpoints :
    (SimplicialThickening.mk (⊥ : Vertices.{0} 1) ⟶[SSet.{0}] SimplicialThickening.mk ⊤) ≅
      endpointHom fixedBoundary :=
  eqToIso (congrArg₂ (fun x y : target ↦ x ⟶[SSet.{0}] y)
    (endpoint_label 0).symm (endpoint_label 1).symm)

private def cubeVertex (s : Set (ULift.{0} (Fin 1))) : (simplicialCube.{0} 1) _⦋0⦌ :=
  nerveEquiv.symm s

private def pointFiller (s : Set (ULift.{0} (Fin 1))) : CubeFillers fixedBoundary := by
  refine ⟨SSet.const (cubeVertex s) ≫ (endpointCubeIso 1).inv ≫ toEndpoints.hom, ?_⟩
  have h : simplicialCubeBoundary.{0} 0 = ⊥ := by
    simp [simplicialCubeBoundary]
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro v
  exact False.elim (show False from by simpa [h] using v.prop)

private theorem twoCubeFillers :
    pointFiller ∅ ≠ pointFiller Set.univ := by
  intro h
  have hv := congrArg Subtype.val h
  change SSet.const (cubeVertex ∅) ≫ (endpointCubeIso 1).inv ≫ toEndpoints.hom =
    SSet.const (cubeVertex Set.univ) ≫ (endpointCubeIso 1).inv ≫ toEndpoints.hom at hv
  have hConst : (SSet.const (cubeVertex ∅) : simplicialCube.{0} 0 ⟶ _) =
      SSet.const (cubeVertex Set.univ) := by
    exact (cancel_mono (endpointCubeIso 1).inv).mp
      ((cancel_mono toEndpoints.hom).mp (by simpa only [Category.assoc] using hv))
  let x : (simplicialCube.{0} 0) _⦋0⦌ := nerveEquiv.symm ∅
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hConst (op ⦋0⦌)) x
  have hSets : (∅ : Set (ULift.{0} (Fin 1))) = Set.univ := by
    exact nerveEquiv.symm.injective (by
      change cubeVertex ∅ = cubeVertex Set.univ at he
      exact he)
  exact Set.empty_ne_univ hSets

-- The two points of the endpoint interval give distinct edges of the same
-- coherent nerve boundary, and restricting each edge recovers its chosen point.
example :
    (fillerEquiv fixedBoundary).symm (pointFiller ∅) ≠
      (fillerEquiv fixedBoundary).symm (pointFiller Set.univ) ∧
    endpointFiller fixedBoundary ((fillerEquiv fixedBoundary).symm (pointFiller ∅)) =
      pointFiller ∅ ∧
    endpointFiller fixedBoundary ((fillerEquiv fixedBoundary).symm (pointFiller Set.univ)) =
      pointFiller Set.univ := by
  refine ⟨fun h ↦ twoCubeFillers ((fillerEquiv fixedBoundary).symm.injective h), ?_, ?_⟩
  · rw [← fillerEquiv_apply, Equiv.apply_symm_apply]
  · rw [← fillerEquiv_apply, Equiv.apply_symm_apply]

private abbrev triangleTarget := asSCat Idem.{0}

private def markedEdge : CoherentNerveEdge (C := triangleTarget) .source .target :=
  (coherentNerveEdgeEquiv (C := triangleTarget) .source .target).symm
    (nerveEquiv.symm (SingleObj.star _))

private def triangleBoundaryFunctor : coherentRealization.obj (∂Δ[2] : SSet.{0}) ⟶ triangleTarget :=
  coherentBoundaryToThickening 1 ≫ cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 2)) ≫
    SSet.yonedaEquiv markedEdge.val

private def triangleBoundary : (∂Δ[2] : SSet.{0}) ⟶ simplicialNerveFunctor.obj triangleTarget :=
  coherentRealizationAdjunction.homEquiv _ _ triangleBoundaryFunctor

private theorem triangleBoundary_first :
    (boundaryAdjunct triangleBoundary).obj (boundaryVertex 1 0) = .source := by
  have h : boundaryAdjunct triangleBoundary = triangleBoundaryFunctor :=
    (coherentRealizationAdjunction.homEquiv _ _).symm_apply_apply _
  rw [h]
  change (SSet.yonedaEquiv markedEdge.val).obj (SimplicialThickening.mk
    ((cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 2))).obj
      ((coherentBoundaryToThickening 1).obj (boundaryVertex 1 0))).as) = _
  rw [boundaryVertex_label]
  change (SSet.yonedaEquiv markedEdge.val).obj coherentIntervalSource = _
  exact (coherentNerveEdge_source markedEdge.val).symm.trans markedEdge.prop.1

private theorem triangleBoundary_last :
    (boundaryAdjunct triangleBoundary).obj (boundaryVertex 1 2) = .target := by
  have h : boundaryAdjunct triangleBoundary = triangleBoundaryFunctor :=
    (coherentRealizationAdjunction.homEquiv _ _).symm_apply_apply _
  rw [h]
  change (SSet.yonedaEquiv markedEdge.val).obj (SimplicialThickening.mk
    ((cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 2))).obj
      ((coherentBoundaryToThickening 1).obj (boundaryVertex 1 2))).as) = _
  rw [boundaryVertex_label]
  change (SSet.yonedaEquiv markedEdge.val).obj coherentIntervalTarget = _
  exact (coherentNerveEdge_target markedEdge.val).symm.trans markedEdge.prop.2

private def triangleEndpointIso : Idem.{0} ≅ endpointHom triangleBoundary :=
  eqToIso (congrArg₂ (fun x y : triangleTarget ↦ x ⟶[SSet.{0}] y)
    triangleBoundary_first.symm triangleBoundary_last.symm)

private def idemInterval (a : WalkingIdempotentEnd) : (Δ[1] : SSet.{0}) ⟶ Idem :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (ULift.up a))

private def idemCube (a : WalkingIdempotentEnd) : simplicialCube.{0} 1 ⟶ Idem :=
  simplicialIntervalCubeIso.inv ≫ idemInterval a

private def triangleCubeFiller (a : WalkingIdempotentEnd) : CubeFillers triangleBoundary := by
  refine ⟨idemCube a ≫ triangleEndpointIso.hom, ?_⟩
  apply (cancel_mono triangleEndpointIso.inv).1
  apply (cancel_epi simplicialIntervalCubeBoundaryIso.hom).1
  apply boundary.hom_ext
  intro j
  apply SSet.yonedaEquiv.injective
  exact nerveEquiv.injective (Subsingleton.elim (α := WalkingIdempotent.{0}) _ _)

private theorem idemCube_distinct : idemCube .identity ≠ idemCube .idempotent := by
  intro h
  have hI := SSet.yonedaEquiv.congr_arg ((cancel_epi simplicialIntervalCubeIso.inv).1 h)
  simp only [idemInterval] at hI
  have he := congrArg (fun s : Idem.{0} _⦋1⦌ ↦ (s.map' 0 1 : ULift.{0} WalkingIdempotentEnd)) hI
  exact WalkingIdempotentEnd.noConfusion (congrArg ULift.down he)

private def triangleCubeCylinder : Precylinder (simplicialCube.{0} 1) where
  I := simplicialCube.{0} 1 ⊗ Idem.{0}
  i₀ := lift (𝟙 _) (idemCube .identity)
  i₁ := lift (𝟙 _) (idemCube .idempotent)
  π := fst _ _
  i₀_π := CartesianMonoidalCategory.lift_fst _ _
  i₁_π := CartesianMonoidalCategory.lift_fst _ _

private theorem triangleCubeCylinder_weakEquivalence :
    simplicialGeometricWeakEquivalences triangleCubeCylinder.π := by
  let hU := SemiCartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0})
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso hU
  have hK : simplicialGeometricWeakEquivalences (hU.from Idem.{0}) := by
    rw [hU.hom_ext (hU.from _) (stdSimplex.isTerminalObj₀.from _ ≫ e.hom)]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ isWeaklyContractible_idem
      (simplicialGeometricWeakEquivalences.of_isIso _)
  change simplicialGeometricWeakEquivalences (fst (simplicialCube.{0} 1) Idem.{0})
  rw [SemiCartesianMonoidalCategory.fst_def]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_tensor (𝟙 _) _ (simplicialGeometricWeakEquivalences.id_mem _) hK)
    (simplicialGeometricWeakEquivalences.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private theorem triangleCubeFillers_homotopic : RelativeLeftHomotopy simplicialGeometricWeakEquivalences
    (simplicialCubeBoundary 1).ι (endpointBoundaryMap triangleBoundary)
    (triangleCubeFiller .identity).val (triangleCubeFiller .idempotent).val := by
  let i := (simplicialCubeBoundary.{0} 1).ι
  let H : triangleCubeCylinder.I ⟶ endpointHom triangleBoundary :=
    snd (simplicialCube.{0} 1) Idem.{0} ≫ triangleEndpointIso.hom
  have h₀ : triangleCubeCylinder.i₀ ≫ H = (triangleCubeFiller .identity).val := by
    exact CartesianMonoidalCategory.lift_snd_assoc _ _ _
  have h₁ : triangleCubeCylinder.i₁ ≫ H = (triangleCubeFiller .idempotent).val := by
    exact CartesianMonoidalCategory.lift_snd_assoc _ _ _
  refine ⟨triangleCubeCylinder, i ≫ triangleCubeCylinder.i₀, ⟨H, h₀, h₁⟩,
    triangleCubeCylinder_weakEquivalence, rfl, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · change i ≫ triangleCubeCylinder.i₁ ≫ triangleCubeCylinder.π =
        i ≫ triangleCubeCylinder.i₀ ≫ triangleCubeCylinder.π
      rw [triangleCubeCylinder.i₁_π, triangleCubeCylinder.i₀_π]
    · apply (cancel_mono triangleEndpointIso.hom).1
      simp only [Category.assoc]
      change i ≫ triangleCubeCylinder.i₁ ≫ H = i ≫ triangleCubeCylinder.i₀ ≫ H
      rw [h₀, h₁, (triangleCubeFiller .identity).prop,
        (triangleCubeFiller .idempotent).prop]
  · rw [Category.assoc, h₀]
    exact (triangleCubeFiller .identity).prop

-- The identity and absorbing idempotent give distinct triangle fillers
-- of one fixed boundary. Their relative homotopy fixes both cube vertices.
example :
    let f := (fillerEquiv triangleBoundary).symm (triangleCubeFiller .identity)
    let g := (fillerEquiv triangleBoundary).symm (triangleCubeFiller .idempotent)
    let k := cgEnrichmentAdjunction.unit.app triangleTarget
    f ≠ g ∧
      RelativeLeftHomotopy JoyalBergner.bergnerWeakEquivalences (inclusion 1)
        (boundaryAdjunct triangleBoundary) (realizationFiller f.val) (realizationFiller g.val) ∧
      RelativeLeftHomotopy SSet.categoricalEquivalences (boundary 2).ι triangleBoundary f.val g.val ∧
      RelativeLeftHomotopy SSet.categoricalEquivalences (boundary 2).ι
        (triangleBoundary ≫ simplicialNerveFunctor.map k)
        (mapFiller k triangleBoundary f).val (mapFiller k triangleBoundary g).val := by
  dsimp only
  have h : RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary 1).ι
      (endpointBoundaryMap triangleBoundary)
      (endpointFiller triangleBoundary ((fillerEquiv triangleBoundary).symm (triangleCubeFiller .identity))).val
      (endpointFiller triangleBoundary ((fillerEquiv triangleBoundary).symm (triangleCubeFiller .idempotent))).val := by
    simpa only [← fillerEquiv_apply, Equiv.apply_symm_apply] using triangleCubeFillers_homotopic
  refine ⟨fun e ↦ idemCube_distinct ((cancel_mono triangleEndpointIso.hom).1
    (congrArg Subtype.val ((fillerEquiv triangleBoundary).symm.injective e))),
    (realization_relativeLeftHomotopy_iff_endpoint triangleBoundary _ _).2 h,
    (nerve_relativeLeftHomotopy_iff_endpoint_raw triangleBoundary _ _).2 h,
    (nerve_relativeLeftHomotopy_afterKanReplacement_iff_endpoint triangleBoundary _ _).2 h⟩

end

end CoherentNerveBoundaryFillerExamples
