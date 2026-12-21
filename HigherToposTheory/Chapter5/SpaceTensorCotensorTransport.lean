module

public import HigherToposTheory.Chapter3.LeftFibrationCotensor
public import HigherToposTheory.Chapter4.PointedYonedaTriangles
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies

/-!
# Uncurrying transport in the space tensor cotensor

The actual cotensor lift of a cylinder uncurries to a lift over the same
cylinder after adding a simplicial parameter. For fixed-source arrows,
its endpoints are the uncurried maps into the original cylinder fibres.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {B C E K : SSet.{u}}

/-- Uncurry an actual cotensor cylinder, putting the interval last. -/
@[expose] def leftFibrationCotensorUncurryCylinder (p : E ⟶ C)
    (l : B ⊗ Δ[1] ⟶ leftFibrationCotensor p K) : (K ⊗ B) ⊗ Δ[1] ⟶ E :=
  (α_ K B (Δ[1] : SSet.{u})).hom ≫
    uncurry (l ≫ pullback.fst ((ihom K).map p) (curry (snd K C)))

private theorem leftFibrationCotensorUncurryCylinder_target (p : E ⟶ C)
    (l : B ⊗ Δ[1] ⟶ leftFibrationCotensor p K) (b : B ⊗ Δ[1] ⟶ C)
    (hl : l ≫ leftFibrationCotensorProjection p K = b) :
    leftFibrationCotensorUncurryCylinder p l ≫ p = (snd K B ▷ Δ[1]) ≫ b := by
  have h := (cotensorProbeEquiv p K b ⟨l, hl⟩).property
  change uncurry (l ≫ cotensorFst p K) ≫ p = snd K (B ⊗ Δ[1]) ≫ b at h
  rw [leftFibrationCotensorUncurryCylinder, Category.assoc, h, ← Category.assoc]
  rfl

/-- Include an exponential of a cylinder fibre into the actual cotensor
of the fixed-source arrow fibration. -/
@[expose] def fixedSourceCotensorFiberMap (x z : C _⦋0⦌) :
    (ihom K).obj (cylinderMappingFiber x z) ⟶
      leftFibrationCotensor (fixedSourceArrowsTarget x) K :=
  let p := fixedSourceArrowsTarget x
  let v : Δ[0] ⟶ C := SSet.const z
  (ihom K).map (fixedSourceTargetFiberIso x z).inv ≫
    (leftFibrationCotensorFibreIso p K v).inv ≫
    pullback.fst (leftFibrationCotensorProjection p K) v

private theorem uncurry_fixedSourceCotensorFiberMap (x z : C _⦋0⦌)
    (s : B ⟶ (ihom K).obj (cylinderMappingFiber x z)) :
    uncurry ((s ≫ fixedSourceCotensorFiberMap x z) ≫ cotensorFst (fixedSourceArrowsTarget x) K) =
      uncurry s ≫ cylinderToFixedSource x z := by
  let p := fixedSourceArrowsTarget x
  let v : Δ[0] ⟶ C := SSet.const z
  have h : (leftFibrationCotensorFibreIso p K v).inv ≫
      pullback.fst (leftFibrationCotensorProjection p K) v ≫ cotensorFst p K =
      (ihom K).map (pullback.fst p v) := by
    rw [← leftFibrationCotensorFibreIso_hom_fst, Iso.inv_hom_id_assoc]
  simp only [fixedSourceCotensorFiberMap, Category.assoc]
  rw [h, ← Functor.map_comp, ← cylinderToFixedSource, uncurry_natural_right]

private theorem leftFibrationCotensorUncurryCylinder_endpoint
    {x z : C _⦋0⦌} (l : B ⊗ Δ[1] ⟶ leftFibrationCotensor (fixedSourceArrowsTarget x) K)
    (s : B ⟶ (ihom K).obj (cylinderMappingFiber x z))
    {i : B ⟶ B ⊗ Δ[1]} {j : K ⊗ B ⟶ (K ⊗ B) ⊗ Δ[1]}
    (hij : j ≫ (α_ K B (Δ[1] : SSet.{u})).hom = K ◁ i)
    (hi : i ≫ l = s ≫ fixedSourceCotensorFiberMap x z) :
    j ≫ leftFibrationCotensorUncurryCylinder (fixedSourceArrowsTarget x) l =
      uncurry s ≫ cylinderToFixedSource x z := by
  rw [leftFibrationCotensorUncurryCylinder, ← Category.assoc, hij, ← uncurry_natural_left,
    ← Category.assoc, hi, uncurry_fixedSourceCotensorFiberMap]

/-- Uncurrying a cotensor lift over a full family of target arrows gives
an actual fixed-source lift over that family pulled back along the second projection.
Both endpoint maps are the uncurried cylinder-fibre families. -/
theorem fixedSourceCotensorUncurryCylinder {x z z' : C _⦋0⦌}
    (b : B ⟶ cylinderMappingFiber z z')
    (s : B ⟶ (ihom K).obj (cylinderMappingFiber x z))
    (t : B ⟶ (ihom K).obj (cylinderMappingFiber x z'))
    (l : B ⊗ Δ[1] ⟶ leftFibrationCotensor (fixedSourceArrowsTarget x) K)
    (hl : l ≫ leftFibrationCotensorProjection (fixedSourceArrowsTarget x) K =
      cylinderFamilyPrism b)
    (hs : SSet.ι₀ ≫ l = s ≫ fixedSourceCotensorFiberMap x z)
    (ht : SSet.ι₁ ≫ l = t ≫ fixedSourceCotensorFiberMap x z') :
    let m := leftFibrationCotensorUncurryCylinder (fixedSourceArrowsTarget x) l
    m ≫ fixedSourceArrowsTarget x = cylinderFamilyPrism (snd K B ≫ b) ∧
      SSet.ι₀ ≫ m = uncurry s ≫ cylinderToFixedSource x z ∧
      SSet.ι₁ ≫ m = uncurry t ≫ cylinderToFixedSource x z' := by
  dsimp only
  refine ⟨?_, leftFibrationCotensorUncurryCylinder_endpoint l s rfl hs,
    leftFibrationCotensorUncurryCylinder_endpoint l t rfl ht⟩
  rw [leftFibrationCotensorUncurryCylinder_target _ l _ hl, cylinderFamilyPrism_precomp]

end

end HigherToposTheory
