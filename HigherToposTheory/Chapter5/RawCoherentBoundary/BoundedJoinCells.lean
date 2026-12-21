module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinLayout
import all HigherToposTheory.Chapter5.RawCoherentBoundary.CubeFaceDeformation
import all HigherToposTheory.Chapter5.RawCoherentBoundary.CollapsedJoinProjection

open CategoryTheory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace BoundedJoinCells

universe u

noncomputable section

open BoundedJoinLayout

private abbrev maskLE (m j : ℕ) : Set (ULift.{u} (Fin m)) :=
  {k | k.down.val + 1 ≤ j}

private abbrev maskLT (m j : ℕ) : Set (ULift.{u} (Fin m)) :=
  {k | k.down.val + 1 < j}

private theorem supported_eq (m j : ℕ) :
    CubeFaceDeformation.supported (maskLE m j) = coordinates m j := by
  ext d x
  constructor
  · exact fun h ↦ h (Fin.last _)
  · intro h q k hk
    exact h k (leOfHom (x.map (homOfLE (Fin.le_last q))) hk)

private theorem facets_eq (m j : ℕ) :
    CubeFaceDeformation.attachmentFacets (maskLE m j) (maskLT m j) = facets m j := by
  rw [CubeFaceDeformation.attachmentFacets, supported_eq]
  rfl

/-- The concrete cube face inclusion is right anodyne by filling
the last permissible virtual coordinate. -/
theorem rightAnodyne_facets (m j : ℕ) (hj : 0 < j) (hj' : j < m+1) :
    rightAnodyneExtensions (Subcomplex.homOfLE (inf_le_left : facets.{u} m j ≤ coordinates m j)) := by
  let k : Fin m := ⟨j-1, by omega⟩
  have hk : k.val + 1 = j := by dsimp [k]; omega
  have h := CubeFaceDeformation.rightAnodyne_attachmentFacets (M := maskLE.{u} m j)
    (N := maskLT m j) (j := k) (show k.val+1 ≤ j by rw [hk]) (show ¬ k.val+1 < j by rw [hk]; omega)
  let a := Subcomplex.eqToIso (facets_eq.{u} m j).symm
  let b := Subcomplex.eqToIso (supported_eq.{u} m j)
  have H := (rightFibrations.llp).comp_mem a.hom _ ((rightFibrations.llp).of_isIso _)
    ((rightFibrations.llp).comp_mem _ b.hom h ((rightFibrations.llp).of_isIso _))
  have he : a.hom ≫ Subcomplex.homOfLE inf_le_left ≫ b.hom =
      Subcomplex.homOfLE (inf_le_left : facets.{u} m j ≤ coordinates m j) := rfl
  exact he ▸ H

private abbrev lastFace (m : ℕ) : (right.{u} m).Subcomplex :=
  stdSimplex.face {Fin.last m}

theorem coordinates_last (m : ℕ) : coordinates.{u} m (m+1) = ⊤ := by
  ext d σ
  exact iff_of_true (by intro k _; have := k.down.isLt; omega) trivial

theorem tail_last (m : ℕ) : tail.{u} m (m+1) = lastFace m := by
  ext d s
  obtain ⟨⟨d⟩⟩ := d
  rw [mem_tail, lastFace, stdSimplex.mem_face_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_singleton]
  change m + 1 ≤ (s i).val + 1 ↔ s i = Fin.last m
  rw [← Fin.val_inj, Fin.val_last]
  have := (s i).isLt
  omega

private abbrev pureVirtual (m : ℕ) := JoinRangeCells.range (⊤ : (cube.{u} m).Subcomplex)
  (⊥ : (right.{u} m).Subcomplex)
private abbrev fullCone (m : ℕ) := JoinRangeCells.range (⊤ : (cube.{u} m).Subcomplex) (lastFace m)
private abbrev boundaryCone (m : ℕ) := JoinRangeCells.range (simplicialCubeBoundary.{u} m) (lastFace m)

private theorem fullCone_eq (m : ℕ) : fullCone.{u} m = piece m (m+1) := by
  rw [piece, coordinates_last, tail_last]

private theorem terminalCone_le (m : ℕ) : fullCone.{u} m ≤ layout m := by
  rw [fullCone_eq]
  exact bound_by m (m+1) (by omega) le_rfl

private theorem pureVirtual_le_layout (m : ℕ) : pureVirtual.{u} m ≤ layout m :=
  (JoinRangeCells.range_mono le_rfl bot_le : pureVirtual m ≤ fullCone m).trans (terminalCone_le m)

private theorem pureVirtual_le_common (m : ℕ) : pureVirtual.{u} m ≤ common m := by
  apply le_inf (pureVirtual_le_layout m)
  exact (JoinRangeCells.range_mono le_rfl bot_le :
    pureVirtual m ≤ JoinRangeCells.range ⊤ (oppositeFace (Fin.last m))).trans
      (le_sup_left.trans (le_sup_left.trans le_sup_left))

private theorem last_le_opposite {m : ℕ} {k : Fin (m+1)} (h : Fin.last m ≠ k) :
    lastFace.{u} m ≤ oppositeFace k := by
  apply (stdSimplex.face_le_face_iff _ _).2
  simp [Ne.symm h]

private theorem last_inf_opposite (m : ℕ) :
    lastFace.{u} m ⊓ oppositeFace (Fin.last m) = ⊥ := by
  rw [lastFace, oppositeFace, stdSimplex.face_inter_face, inf_compl_eq_bot]
  exact stdSimplex.face_empty _

/-- Before collapsing the source, the common overlap with the terminal
cone consists of its cubical boundary together with the entire pure base. -/
theorem common_inf_fullCone (m : ℕ) (hm : 0 < m) :
    common.{u} m ⊓ fullCone m = pureVirtual m ⊔ boundaryCone m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  change (layout m ⊓ boundaryPart m) ⊓ fullCone m = _
  have he : (layout m ⊓ boundaryPart m) ⊓ fullCone m = boundaryPart m ⊓ fullCone m := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
    · exact le_inf (le_inf (inf_le_right.trans (terminalCone_le m)) inf_le_left) inf_le_right
  rw [he, boundaryPart]
  have hdist : ∀ (F : Fin m → (ambient.{u} m).Subcomplex) (S : (ambient.{u} m).Subcomplex),
      (⨆ k, F k) ⊓ S = ⨆ k, F k ⊓ S := by
    intro F S
    ext d x
    simp only [Subfunctor.min_obj, Subfunctor.iSup_obj, Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨by rintro ⟨⟨k, h⟩, hs⟩; exact ⟨k, h, hs⟩,
      by rintro ⟨k, h, hs⟩; exact ⟨⟨k, h⟩, hs⟩⟩
  have dist (U V W : (ambient.{u} m).Subcomplex) : (U ⊔ V) ⊓ W = U ⊓ W ⊔ V ⊓ W := by
    ext d x
    simp only [Subfunctor.min_obj, Subfunctor.max_obj, Set.mem_inter_iff, Set.mem_union]
    tauto
  rw [dist, dist, dist]
  have h₀ : JoinRangeCells.range (⊤ : (cube.{u} m).Subcomplex) (oppositeFace (Fin.last m)) ⊓
      fullCone m = pureVirtual m := by
    change JoinRangeCells.range _ _ ⊓ JoinRangeCells.range _ _ = _
    rw [JoinRangeCells.range_inf, inf_idem, inf_comm (oppositeFace (Fin.last m)), last_inf_opposite]
  have h₁ : JoinRangeCells.range (⊥ : (cube.{u} m).Subcomplex) ⊤ ⊓ fullCone m =
      JoinRangeCells.range ⊥ (lastFace m) := by
    change JoinRangeCells.range _ _ ⊓ JoinRangeCells.range _ _ = _
    rw [JoinRangeCells.range_inf, bot_inf_eq, top_inf_eq]
  have h₂ : JoinRangeCells.range (⨆ k : Fin m, simplicialCubeUpperFace.{u} k) ⊤ ⊓ fullCone m =
      JoinRangeCells.range (⨆ k : Fin m, simplicialCubeUpperFace.{u} k) (lastFace m) := by
    change JoinRangeCells.range _ _ ⊓ JoinRangeCells.range _ _ = _
    rw [JoinRangeCells.range_inf, inf_top_eq, top_inf_eq]
  have h₃ : (⨆ k : Fin m, JoinRangeCells.range (simplicialCubeLowerFace.{u} k)
        (oppositeFace k.castSucc)) ⊓ fullCone m =
      JoinRangeCells.range (⨆ k : Fin m, simplicialCubeLowerFace.{u} k) (lastFace m) := by
    rw [hdist, JoinRangeCells.range_iSup_left]
    refine congrArg iSup (funext fun k ↦ ?_)
    change JoinRangeCells.range _ _ ⊓ JoinRangeCells.range _ _ = _
    rw [JoinRangeCells.range_inf, inf_top_eq, inf_eq_right.mpr]
    exact last_le_opposite (Fin.castSucc_ne_last _).symm
  rw [h₀, h₁, h₂, h₃, sup_assoc, sup_assoc, JoinRangeCells.range_sup_left]
  change pureVirtual m ⊔ (JoinRangeCells.range ⊥ (lastFace m) ⊔ boundaryCone m) = _
  rw [sup_eq_right.mpr (JoinRangeCells.range_mono bot_le le_rfl)]

end

end BoundedJoinCells
