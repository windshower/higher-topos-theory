module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.UniversalColimits

import HigherToposTheory.Chapter4.InitialObjectDuality
import all HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter7.StrictInitialTruncation
import all HigherToposTheory.Chapter7.StrictInitialTruncation

/-!
# Monomorphisms from initial objects

[HTT Lemma 6.4.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=670)
tests the actual postcomposition from a strict initial source on every right
mapping space. [HTT Lemma 7.3.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=776)
also admits a proof through the diagonal into the actual self-pullback.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

private noncomputable def selfPullbackConeFirstLeg {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y)
    (v : (simplicialOvercategory (cospanDiag f)) _⦋0⦌) :
    Edge ((simplicialOvercategoryProjection (cospanDiag f)).app (op ⦋0⦌) v) x := by
  let Q := (simplicialOvercategoryVertexEquiv (cospanDiag f) v).val
  let k : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2] := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂
  let j := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k)
  let e := simplicialJoinStdIso.{u} 0 0
  let a : (Δ[1] : SSet.{u}) ⟶ X := e.inv ≫ j ≫ Q
  have hδSource : stdSimplex.δ (1 : Fin 2) ≫ e.inv = simplicialJoinInl Δ[0] Δ[0] := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    have hδ : SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by
      ext i
      fin_cases i
      rfl
    exact (congrArg SSet.stdSimplex.map hδ).trans
      (simplicialJoinStdIso_inl.{u} 0 0).symm
  have hδTarget : stdSimplex.δ (0 : Fin 2) ≫ e.inv = simplicialJoinInr Δ[0] Δ[0] := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    have hδ : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by
      ext i
      fin_cases i
      rfl
    exact (congrArg SSet.stdSimplex.map hδ).trans
      (simplicialJoinStdIso_inr.{u} 0 0).symm
  refine ⟨SSet.yonedaEquiv a, ?_, ?_⟩
  · change X.δ 1 (SSet.yonedaEquiv a) = _
    dsimp only [a]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc, hδSource]
    dsimp only [j]
    rw [simplicialJoinInl_naturality, Category.id_comp]
    dsimp only [Q]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryProjection_homEquiv,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · change X.δ 0 (SSet.yonedaEquiv a) = _
    dsimp only [a]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc, hδTarget]
    dsimp only [j]
    rw [simplicialJoinInr_naturality, Category.assoc]
    dsimp only [Q, k]
    rw [(simplicialOvercategoryVertexEquiv (cospanDiag f) v).property, Category.assoc,
      horn₂₂_ι₀₂_comp_cospanDiag, f.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]

/-- The projected diagonal of a cone over `x → y ← x` is invertible when
`x` is initial and every vertex admitting an edge to `x` is initial. -/
theorem isIso_selfPullbackDiagonal_of_strictInitialSource
    {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (f : Edge x y)
    (hx : LeanFormalizations.Quasicategories.IsInitial X x)
    (hStrict : ∀ {z : X _⦋0⦌}, Edge z x → LeanFormalizations.Quasicategories.IsInitial X z)
    {v : (simplicialOvercategory (cospanDiag f)) _⦋0⦌}
    (a : Edge (selfPullbackVertex f) v) :
    IsIso (SSet.HomotopyCategory.homMk (a.map (simplicialOvercategoryProjection (cospanDiag f)))) := by
  let π := simplicialOvercategoryProjection (cospanDiag f)
  have hSource : LeanFormalizations.Quasicategories.IsInitial X
      (π.app (op ⦋0⦌) (selfPullbackVertex f)) := by
    rw [selfPullbackVertex_projection]
    exact hx
  have hTarget := hStrict (selfPullbackConeFirstLeg f v)
  let hSourceHo := ((SimplicialMap.isHInitial_iff_isInitial _).2 hSource).isInitial_homotopyCategory.some
  let hTargetHo := ((SimplicialMap.isHInitial_iff_isInitial _).2 hTarget).isInitial_homotopyCategory.some
  let e := hSourceHo.uniqueUpToIso hTargetHo
  have he : SSet.HomotopyCategory.homMk (a.map π) = e.hom := hSourceHo.hom_ext _ _
  rw [he]
  infer_instance

/-- A map with strict initial source is monic whenever its self-pullback exists. -/
theorem isMonomorphism_of_strictInitialSource
    {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (f : Edge x y)
    (hx : LeanFormalizations.Quasicategories.IsInitial X x)
    (hStrict : ∀ {z : X _⦋0⦌}, Edge z x → LeanFormalizations.Quasicategories.IsInitial X z)
    {v : (simplicialOvercategory (cospanDiag f)) _⦋0⦌} (hv : IsInfinityLimit (cospanDiag f) v) :
    IsMonomorphism f := by
  obtain ⟨a, hSrc, hTgt⟩ := hv.exists_hom (selfPullbackVertex f)
  let eDiag : Edge (selfPullbackVertex f) v := ⟨a, hSrc, hTgt⟩
  exact (isTruncatedMorphism_iff_diagonal le_rfl f hv eDiag).2
    ((isTruncatedMorphism_neg_two_iff_isIso _).2
      (isIso_selfPullbackDiagonal_of_strictInitialSource f hx hStrict eDiag))

/-- HTT Lemma 7.3.2.2. An arrow from an initial object of an ∞-topos is
monic. Only universality of empty colimits and the self-pullback are used. -/
theorem isMonomorphism_of_isInitial_of_universalEmptyColimits
    {X : SSet.{u}} [X.Quasicategory] (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    {x y : X _⦋0⦌} (f : Edge x y) (hx : LeanFormalizations.Quasicategories.IsInitial X x)
    (hPullback : ∃ v, IsInfinityLimit (cospanDiag f) v) :
    IsMonomorphism f := by
  obtain ⟨v, hv⟩ := hPullback
  refine isMonomorphism_of_strictInitialSource f hx (fun {z} e ↦ ?_) hv
  let q : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have hSource : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z := by
    dsimp only [q]
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const,
      e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hTarget : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = x := by
    dsimp only [q]
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const,
      e.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
  exact hSource ▸ isInitial_of_edge_to_isInitial hUniv q (hTarget.symm ▸ hx)

private theorem isTruncatedKanMap_neg_one_of_isEmpty_source
    {A B : SSet.{u}} [B.KanComplex] [IsEmpty (A _⦋0⦌)] (f : A ⟶ B) :
    IsTruncatedKanMap (-1) f := by
  intro R b
  let : (pullback R.p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex :=
    kanComplex_vertexFiber R.p b
  obtain ⟨j, _, _⟩ := R.hasSimplicialHomotopyInverse
  have : IsEmpty ((pullback R.p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌) :=
    ⟨fun v ↦ isEmptyElim ((pullback.fst R.p (SSet.const b) ≫ j).app (op ⦋0⦌) v)⟩
  exact isHomotopyTruncated_of_isEmpty le_rfl

open LeanFormalizations.Quasicategories (IsInitial) in
private theorem isHomotopyTruncated_rightMappingSpace_neg_two_of_isInitial
    {X : SSet.{u}} [X.Quasicategory] {x : X _⦋0⦌} (y : X _⦋0⦌) (hx : IsInitial X x) :
    IsHomotopyTruncated (-2) (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro n _ a
  exact LeanFormalizations.Quasicategories.rightMappingSpace_boundaryFilling_of_isInitial x y hx n a

/-- An arrow out of a strict initial object is monic. At an initial test
object both right mapping spaces are contractible. Otherwise the domain of
the induced map has no vertices, and neither do its homotopy fibers. -/
theorem isMonomorphism_of_strictInitial
    {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (f : Edge x y)
    (hStrict : ∀ {z : X _⦋0⦌}, Edge z x → LeanFormalizations.Quasicategories.IsInitial X z) :
    IsMonomorphism f := by
  intro z
  let A := LeanFormalizations.Quasicategories.rightMappingSpace z x
  let B := LeanFormalizations.Quasicategories.rightMappingSpace z y
  let : A.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z x
  let : B.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
  by_cases h : Nonempty (A _⦋0⦌)
  · obtain ⟨v⟩ := h
    have hz := hStrict (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv z x v)
    have hA := isHomotopyTruncated_rightMappingSpace_neg_two_of_isInitial x hz
    have hB := isHomotopyTruncated_rightMappingSpace_neg_two_of_isInitial y hz
    have hMap := (isHomotopyTruncated_source_iff_isTruncatedKanMap hB (edgePostcompose z f)).1 hA
    exact hMap.mono (by decide)
  · let : IsEmpty (A _⦋0⦌) := not_nonempty_iff.mp h
    exact isTruncatedKanMap_neg_one_of_isEmpty_source (edgePostcompose z f)

/-- **HTT Lemma 6.4.4.8.** An arrow from an initial vertex is monic when
empty colimits are universal. This is the original mapping-space proof,
applied directly to postcomposition by the given arrow. -/
theorem isMonomorphism_of_isInitialSource
    {X : SSet.{u}} [X.Quasicategory] (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    {x y : X _⦋0⦌} (f : Edge x y) (hx : LeanFormalizations.Quasicategories.IsInitial X x) :
    IsMonomorphism f := by
  apply isMonomorphism_of_strictInitial f
  intro z e
  let q : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  obtain ⟨hSource, hTarget⟩ := edgeMapEndpoints e
  exact hSource ▸ isInitial_of_edge_to_isInitial hUniv q (hTarget.symm ▸ hx)

/-- The initial-source monomorphism criterion in the cone-cylinder
formulation of universal small colimits. -/
theorem HasUniversalSmallColimits.isMonomorphism_of_isInitialSource
    {X : SSet.{u}} [X.Quasicategory] (hUniv : HasUniversalSmallColimits X)
    {x y : X _⦋0⦌} (f : Edge x y) (hx : LeanFormalizations.Quasicategories.IsInitial X x) :
    IsMonomorphism f :=
  isMonomorphism_of_strictInitial f (fun e ↦ hUniv.isInitial_of_edge_to_isInitial e hx)

end HigherToposTheory

end
