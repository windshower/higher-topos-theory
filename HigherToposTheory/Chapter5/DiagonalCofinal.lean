module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter5.Filtered
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.ConeCylinderComparison
import HigherToposTheory.Chapter5.FilteredContractible
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.GeneralFatPointJoinEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Cofinal diagonals and filtered ∞-categories

HTT Proposition 5.3.1.22 (April 9, 2017, printed p. 388,
[PDF p. 406](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=406)): for a regular cardinal
`κ`, `κ`-filteredness of an ∞-category `C` is equivalent to cofinality of every diagonal
`d : C ⟶ Fun(K, C)` with `K` a `κ`-small simplicial set
(`isKappaFiltered_iff_isCofinal_functorDiagonal`).

`Fun(K, C)` is the Book functor simplicial set `functorSimplicialSet K C` of HTT Notation
1.2.7.2, the Cartesian internal hom. The diagonal `functorDiagonal K C` is the transpose of
the projection `K × C ⟶ C`, so it sends a vertex to the constant diagram at it
(`functorSimplicialSetVertexEquiv_functorDiagonal`).

## The converse

The argument is the printed one. Let `j : K ⟶ C` be a `κ`-small diagram.

* Cofinality of `d` and the Book form of HTT Theorem 4.1.3.1
  (`isCofinal_iff_isWeaklyContractible_pullback`) make the comma object
  `C ×_{Fun(K, C)} Fun(K, C)_{j/}` weakly contractible. A weakly contractible simplicial set
  has a vertex (`IsWeaklyContractible.nonempty`). Such a vertex is an object `c` with a
  morphism from `j` to `d(c)` in `Fun(K, C)`, which we present as a cylinder `Δ¹ × K ⟶ C`
  from `j` to the constant diagram at `c`.
* The printed proof then cites HTT Proposition A.2.3.1 to replace the cone `K ⋆ Δ⁰` by the
  categorically equivalent fat join `K ⋄ Δ⁰` (HTT Definition 4.2.1.1 and Proposition
  4.2.1.2), which is the cylinder with its end at `1` collapsed. We use A.2.3.1 only in its
  special case for a monomorphism that is a categorical equivalence: a map into a
  quasicategory extends along it (the shared `extends_of_mono_categoricalEquivalence`).
* We never form the comparison `K ⋄ Δ⁰ ⟶ K ⋆ Δ⁰`. We pass to opposites and work with the
  comparison `Δ⁰ ⋄ Kᵒᵖ ⟶ Δ⁰ ⋆ Kᵒᵖ`, the shared case of Proposition 4.2.1.2 with the point on
  the left (`categoricalEquivalences_pointFatJoinComparison`). That comparison need not be
  a monomorphism. We factor it as a monomorphism followed by a trivial Kan fibration, extend
  along the monomorphism, and restrict along a section of the trivial fibration that is
  compatible on `Kᵒᵖ`. We return along the shared join duality `simplicialJoinOpIso`, and the
  shared `cylinderReverse` identifies the opposite of the cylinder, with its interval
  reversed.

`exists_simplicialRightCone_of_cylinder` is that extension step, and
`isKappaFiltered_of_exists_cylinder` the resulting criterion: a quasicategory is
`κ`-filtered when every `κ`-small diagram maps to a constant diagram.

## The forward direction

The printed proof asserts, without citation, a natural equivalence of the comma object
`C ×_{Fun(K, C)} Fun(K, C)_{x/}` with the undercategory `C_{x/}` (a proof would pass through
the fat undercategory `C^{x/}` and HTT Proposition 4.2.1.5). That undercategory is
`κ`-filtered by HTT Lemma 5.3.1.21, and the proof concludes with HTT Lemma 5.3.1.20. We do not
use that equivalence. By the Book form of Theorem 4.1.3.1 it is enough that each comma object
is weakly contractible, and by the criterion behind Lemma 5.3.1.20
(`isWeaklyContractible_of_extend_simplicialRightCone`) it is enough that each of its finite
diagrams extends over the right cone. We build these cones directly.

A map from a finite `L` to the comma object is a map `σ : L ⟶ C` together with a map
`w : K × (Δ⁰ ⋆ L) ⟶ C` that is `x` on `K × Δ⁰` and `σ` composed with the projection on
`K × L`. The simplicial subset `I ⊆ C` covered by the images of `w` and `σ` is `κ`-small, so
its inclusion extends to `G : I ⋆ Δ⁰ ⟶ C`. Write `σ_I : L ⟶ I` and `w_I : K × (Δ⁰ ⋆ L) ⟶ I`
for the corestrictions of `σ` and `w`. The new map on `L ⋆ Δ⁰` is `(σ_I ⋆ Δ⁰) ≫ G` together
with the composite of the reassociation `Δ⁰ ⋆ (L ⋆ Δ⁰) ≅ (Δ⁰ ⋆ L) ⋆ Δ⁰`, the comparison
`coneCylinderComparison K (Δ⁰ ⋆ L)` into `(K × (Δ⁰ ⋆ L)) ⋆ Δ⁰`, the map `w_I ⋆ Δ⁰` and `G`.

The smallness of `I` uses a count of nondegenerate simplices: a product of two `κ`-small
simplicial sets is `κ`-small, as is a join, and so is a simplicial set covered by fewer than
`κ` maps out of `κ`-small simplicial sets.

## Hypothesis scope

The regular cardinal `κ` and the shapes `K` follow `IsKappaFiltered`: `K` ranges over
`SSet.{u}`, the universe of `C`, and is `κ`-small when it has fewer than `κ` nondegenerate
simplices (see `HigherToposTheory.Chapter5.Filtered`). Under the universe conventions of
ledger rows 4.1.1.1 and 5.3.1.7 this is the printed statement with `K` in the universe of `C`.
In the forward direction the restriction narrows the conclusion only when `κ` is at least the
size of the universe `u`; below it, every `κ`-small `K` is isomorphic to one in `SSet.{u}`.
For each `K` the converse uses cofinality only to obtain a vertex of each comma object, and
`isKappaFiltered_of_exists_cylinder` assumes only the resulting cylinders. The forward
direction uses `κ`-filteredness of `C` only through right cones on `κ`-small simplicial
subsets of `C`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Prod Simplicial
open SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)

universe u v

/-! The extension step is stated with the shared joins and the shared fat join, so its
private lemmas sit in the shared namespace. -/

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Relative extension across the left point comparison `Δ⁰ ⋄ T ⟶ Δ⁰ ⋆ T`. A map from the
fat join into a quasicategory gives a map from the join that agrees with it on `T`. -/
private theorem diagonalCofinal_extend_of_pointFatJoin {T Q : SSet.{u}} [Q.Quasicategory]
    (f : pointFatJoin T ⟶ Q) :
    ∃ b : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ Q,
      simplicialJoinInr Δ[0] T ≫ b = leftCylinderEndpoint 1 T ≫ pointFatJoinCylinder T ≫ f := by
  let φ := pointFatJoinComparison T
  let l := leftCylinderEndpoint 1 T ≫ pointFatJoinCylinder T
  have hl : l ≫ φ = simplicialJoinInr Δ[0] T := by
    simp only [l, φ, Category.assoc, pointFatJoinComparison_onCylinder,
      leftCylinderEndpoint_one_cylinderToPrefixJoin]
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp φ
  have : Mono d.i := d.hi
  have hi : categoricalEquivalences d.i := by
    apply categoricalEquivalences.of_postcomp _ d.p
      (categoricalEquivalence_of_rlp_monomorphisms d.hp)
    rw [d.fac]
    exact categoricalEquivalences_pointFatJoinComparison T
  obtain ⟨c, hc⟩ := extends_of_mono_categoricalEquivalence d.i hi f
  -- The private shared `mono_inr`, imported with `import all`.
  have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) T) := mono_inr _ _
  have sq : CommSq (l ≫ d.i) (simplicialJoinInr Δ[0] T) d.p (𝟙 _) := by
    constructor
    rw [Category.assoc, d.fac, hl, Category.comp_id]
  have := d.hp (simplicialJoinInr Δ[0] T) (monomorphisms.infer_property _)
  exact ⟨sq.lift ≫ c, by rw [← Category.assoc, sq.fac_left, Category.assoc, hc]; rfl⟩

/-- The extension step of `HigherToposTheory.exists_simplicialRightCone_of_cylinder`. -/
private theorem diagonalCofinal_exists_rightCone_of_cylinder {K Q : SSet.{u}} [Q.Quasicategory]
    (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) (q : Q _⦋0⦌)
    (h₁ : leftCylinderEndpoint 1 K ≫ h = SSet.const q) :
    ∃ g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Q,
      simplicialJoinInl K Δ[0] ≫ g = leftCylinderEndpoint 0 K ≫ h := by
  have : Q.op.Quasicategory := quasicategory_op
  let h' : (Δ[1] : SSet.{u}) ⊗ K.op ⟶ Q.op := (cylinderReverse K).hom ≫ opFunctor.map h
  let c' : (Δ[0] : SSet.{u}) ⟶ Q.op := SSet.const (opObjEquiv.symm q)
  have hend (i : Fin 2) : leftCylinderEndpoint i K.op ≫ h' =
      opFunctor.map (leftCylinderEndpoint i.rev K ≫ h) := by
    rw [Functor.map_comp, ← cylinderReverse_hom_endpoint, Category.assoc]
  have hpush : leftCylinderEndpoint 0 K.op ≫ h' = stdSimplex.isTerminalObj₀.from K.op ≫ c' := by
    rw [hend, show (0 : Fin 2).rev = 1 from rfl, h₁, op_const, SSet.comp_const]
  obtain ⟨b, hb⟩ := diagonalCofinal_extend_of_pointFatJoin (pushout.desc h' c' hpush)
  have hb' : simplicialJoinInr Δ[0] K.op ≫ b = opFunctor.map (leftCylinderEndpoint 0 K ≫ h) := by
    rw [hb]
    change leftCylinderEndpoint 1 K.op ≫ (pushout.inl _ _ ≫ pushout.desc h' c' hpush) = _
    rw [pushout.inl_desc, hend]
    rfl
  let ε := opFunctorCompOpFunctorIso.{u}
  let α : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialJoin K.op.op (Δ[0] : SSet.{u}).op :=
    simplicialJoinBifunctor.map ((ε.app K).inv ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).inv)
  refine ⟨α ≫ (simplicialJoinOpIso Δ[0] K.op).inv ≫ opFunctor.map b ≫ ε.hom.app Q, ?_⟩
  have hinl : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ α =
      (ε.app K).inv ≫ simplicialJoinInl K.op.op (Δ[0] : SSet.{u}).op :=
    simplicialJoinInl_naturality _ _
  have hiso : simplicialJoinInl K.op.op (Δ[0] : SSet.{u}).op ≫
      (simplicialJoinOpIso Δ[0] K.op).inv = opFunctor.map (simplicialJoinInr Δ[0] K.op) := by
    rw [Iso.comp_inv_eq, simplicialJoinOpIso_inr]
  rw [reassoc_of% hinl, reassoc_of% hiso, ← Functor.map_comp_assoc, hb']
  have nat := ε.hom.naturality (leftCylinderEndpoint 0 K ≫ h)
  change opFunctor.map (opFunctor.map _) ≫ ε.hom.app Q = ε.hom.app K ≫ _ at nat
  rw [nat]
  exact (ε.app K).inv_hom_id_assoc _

end

end LeanFormalizations.Quasicategories

namespace HigherToposTheory

noncomputable section

/-- The diagonal sends a vertex `c` to the constant diagram `K ⟶ C` at `c`. -/
theorem functorSimplicialSetVertexEquiv_functorDiagonal (K C : SSet.{u}) (c : C _⦋0⦌) :
    functorSimplicialSetVertexEquiv K C ((functorDiagonal K C).app (op ⦋0⦌) c) =
      SSet.const c := by
  have h : (functorDiagonal K C).app (op ⦋0⦌) c =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm c ≫ functorDiagonal K C) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h]
  change _ ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)) ≫ 𝟙 C = _
  rw [Equiv.symm_apply_apply, uncurry_natural_left, uncurry_functorDiagonal,
    CartesianMonoidalCategory.whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, Category.comp_id,
    ← Category.assoc, SSet.comp_const]

/-- A natural transformation from a diagram to a constant diagram yields a right cone on the
diagram. The transformation is a cylinder `h : Δ¹ × K ⟶ Q` whose end at `1` is constant at
`q`, and the cone restricts to the end of `h` at `0`. The cone point need not be `q`. This
is the step of HTT Proposition 5.3.1.22 that uses Proposition A.2.3.1 and the case
`K ⋄ Δ⁰ ⟶ K ⋆ Δ⁰` of Proposition 4.2.1.2 (proved here through the opposite, left-point
case). -/
theorem exists_simplicialRightCone_of_cylinder {K Q : SSet.{u}} [Q.Quasicategory]
    (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) (q : Q _⦋0⦌)
    (h₁ : leftCylinderEndpoint 1 K ≫ h = SSet.const q) :
    ∃ g : simplicialRightCone K ⟶ Q,
      simplicialRightConeDiagram.app K ≫ g = leftCylinderEndpoint 0 K ≫ h :=
  LeanFormalizations.Quasicategories.diagonalCofinal_exists_rightCone_of_cylinder h q h₁

/-- The criterion behind the converse of HTT Proposition 5.3.1.22. A quasicategory is
`κ`-filtered when every `κ`-small diagram `j` admits a natural transformation to a constant
diagram, given as a cylinder from `j` to the constant diagram at a vertex `c`. -/
theorem isKappaFiltered_of_exists_cylinder {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular)
    (h : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ j : K ⟶ C,
      ∃ (c : C _⦋0⦌) (w : (Δ[1] : SSet.{u}) ⊗ K ⟶ C),
        leftCylinderEndpoint 0 K ≫ w = j ∧ leftCylinderEndpoint 1 K ≫ w = SSet.const c) :
    IsKappaFiltered C κ := by
  refine ⟨inferInstance, hκ, fun K hK j ↦ ?_⟩
  obtain ⟨c, w, hw₀, hw₁⟩ := h hK j
  obtain ⟨g, hg⟩ := exists_simplicialRightCone_of_cylinder w c hw₁
  exact ⟨g, hg.trans hw₀⟩

section Comma

/-- The vertex of `Fun(K, C)` named by a diagram `x : K ⟶ C`, as a map from `Δ⁰`. -/
private abbrev diagonalCommaVertex {K C : SSet.{u}} (x : K ⟶ C) :
    (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C :=
  SSet.const (functionSpaceVertexEquiv K C x)

/-- The comma object `C ×_{Fun(K, C)} Fun(K, C)_{x/}` of HTT Proposition 5.3.1.22. -/
private abbrev diagonalComma {K C : SSet.{u}} (x : K ⟶ C) : SSet.{u} :=
  pullback (functorDiagonal K C) (simplicialUndercategoryProjection (diagonalCommaVertex x))

/-- The vertex of `Fun(K, C)` named by `x` transposes to `x`. -/
private theorem uncurry_diagonalCommaVertex {K C : SSet.{u}} (x : K ⟶ C) :
    uncurry (diagonalCommaVertex x) = fst K Δ[0] ≫ x := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀.{u}
  have hc : diagonalCommaVertex x = e.inv ≫ curry' x := by
    rw [diagonalCommaVertex, ← SSet.yonedaEquiv_symm_zero]
    simp [functionSpaceVertexEquiv, e]
  rw [hc, uncurry_natural_left, curry', uncurry_curry, ← Category.assoc]
  congr 1

/-- The map `K × (Δ⁰ ⋆ T) ⟶ C` of a `T`-point of the comma object, a natural transformation
from `x` to the component in `C`. -/
private abbrev diagonalCommaCylinder {K C T : SSet.{u}} (x : K ⟶ C) (t : T ⟶ diagonalComma x) :
    K ⊗ simplicialJoin (Δ[0] : SSet.{u}) T ⟶ C :=
  uncurry (simplicialUndercategoryHomEquiv (diagonalCommaVertex x) T (t ≫ pullback.snd _ _)).val

private theorem diagonalCommaCylinder_inl {K C T : SSet.{u}} (x : K ⟶ C)
    (t : T ⟶ diagonalComma x) :
    (K ◁ simplicialJoinInl Δ[0] T) ≫ diagonalCommaCylinder x t = fst K Δ[0] ≫ x := by
  rw [← uncurry_natural_left, (simplicialUndercategoryHomEquiv _ T _).property]
  exact uncurry_diagonalCommaVertex x

private theorem diagonalCommaCylinder_inr {K C T : SSet.{u}} (x : K ⟶ C)
    (t : T ⟶ diagonalComma x) :
    (K ◁ simplicialJoinInr Δ[0] T) ≫ diagonalCommaCylinder x t =
      snd K T ≫ t ≫ pullback.fst _ _ := by
  rw [← uncurry_natural_left, ← simplicialUndercategoryProjection_homEquiv, Category.assoc,
    ← pullback.condition, ← Category.assoc, uncurry_natural_left, uncurry_functorDiagonal]
  exact CartesianMonoidalCategory.whiskerLeft_snd _ _

/-- Restricting a point of the comma object along `f` restricts its cylinder along `Δ⁰ ⋆ f`. -/
private theorem diagonalCommaCylinder_comp {K C T T' : SSet.{u}} (x : K ⟶ C) (f : T' ⟶ T)
    (t : T ⟶ diagonalComma x) :
    diagonalCommaCylinder x (f ≫ t) =
      (K ◁ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ f)) ≫ diagonalCommaCylinder x t := by
  rw [diagonalCommaCylinder, diagonalCommaCylinder, Category.assoc,
    simplicialUndercategoryHomEquiv_naturality, uncurry_natural_left]

/-- Points of the comma object are determined by their component in `C` and their
cylinder. -/
private theorem diagonalComma_hom_ext {K C T : SSet.{u}} (x : K ⟶ C)
    {t t' : T ⟶ diagonalComma x} (h₁ : t ≫ pullback.fst _ _ = t' ≫ pullback.fst _ _)
    (h₂ : diagonalCommaCylinder x t = diagonalCommaCylinder x t') : t = t' :=
  pullback.hom_ext h₁
    ((simplicialUndercategoryHomEquiv _ T).injective (Subtype.ext (uncurry_injective h₂)))

/-- A point of the comma object from a map `σ : T ⟶ C` and a cylinder from `x` to `σ`. -/
private def diagonalCommaMk {K C T : SSet.{u}} (x : K ⟶ C) (σ : T ⟶ C)
    (w : K ⊗ simplicialJoin (Δ[0] : SSet.{u}) T ⟶ C)
    (h₀ : (K ◁ simplicialJoinInl Δ[0] T) ≫ w = fst K Δ[0] ≫ x)
    (h₁ : (K ◁ simplicialJoinInr Δ[0] T) ≫ w = snd K T ≫ σ) : T ⟶ diagonalComma x :=
  pullback.lift σ ((simplicialUndercategoryHomEquiv (diagonalCommaVertex x) T).symm
      ⟨curry w, by rw [← curry_natural_left, h₀, ← uncurry_diagonalCommaVertex, curry_uncurry]⟩)
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
        ← curry_natural_left, h₁, ← CartesianMonoidalCategory.whiskerLeft_snd,
        curry_natural_left]
      rfl)

private theorem diagonalCommaMk_fst {K C T : SSet.{u}} (x : K ⟶ C) (σ : T ⟶ C)
    (w : K ⊗ simplicialJoin (Δ[0] : SSet.{u}) T ⟶ C)
    (h₀ : (K ◁ simplicialJoinInl Δ[0] T) ≫ w = fst K Δ[0] ≫ x)
    (h₁ : (K ◁ simplicialJoinInr Δ[0] T) ≫ w = snd K T ≫ σ) :
    diagonalCommaMk x σ w h₀ h₁ ≫ pullback.fst _ _ = σ :=
  pullback.lift_fst _ _ _

private theorem diagonalCommaCylinder_mk {K C T : SSet.{u}} (x : K ⟶ C) (σ : T ⟶ C)
    (w : K ⊗ simplicialJoin (Δ[0] : SSet.{u}) T ⟶ C)
    (h₀ : (K ◁ simplicialJoinInl Δ[0] T) ≫ w = fst K Δ[0] ≫ x)
    (h₁ : (K ◁ simplicialJoinInr Δ[0] T) ≫ w = snd K T ≫ σ) :
    diagonalCommaCylinder x (diagonalCommaMk x σ w h₀ h₁) = w := by
  rw [diagonalCommaCylinder, diagonalCommaMk, pullback.lift_snd, Equiv.apply_symm_apply,
    uncurry_curry]

/-- The two vertices of `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`. -/
private theorem pointJoinPoint_inl_eq_const :
    SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 0 + 1]) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

private theorem pointJoinPoint_inr_eq_const :
    SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[0 + 0 + 1]) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- A vertex of the comma object of `x` is a cylinder from `x` to a constant diagram. -/
private theorem exists_cylinder_of_diagonalComma_vertex {K C : SSet.{u}} (x : K ⟶ C)
    (t : (diagonalComma x) _⦋0⦌) :
    ∃ (c : C _⦋0⦌) (w : (Δ[1] : SSet.{u}) ⊗ K ⟶ C),
      leftCylinderEndpoint 0 K ≫ w = x ∧ leftCylinderEndpoint 1 K ≫ w = SSet.const c := by
  let σ := SSet.yonedaEquiv.symm t ≫ pullback.fst _ _
  let w := diagonalCommaCylinder x (SSet.yonedaEquiv.symm t)
  have hw₀ : (K ◁ simplicialJoinInl Δ[0] Δ[0]) ≫ w = fst K Δ[0] ≫ x :=
    diagonalCommaCylinder_inl x _
  have hw₁ : (K ◁ simplicialJoinInr Δ[0] Δ[0]) ≫ w = snd K Δ[0] ≫ σ :=
    diagonalCommaCylinder_inr x _
  let e := simplicialJoinStdIso.{u} 0 0
  let hcyl : (Δ[1] : SSet.{u}) ⊗ K ⟶ C := (β_ _ _).hom ≫ (K ◁ e.inv) ≫ w
  have end_i (i : Fin 2) (a : (Δ[0] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0])
      (ha : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ e.inv = a) :
      leftCylinderEndpoint i K ≫ hcyl =
        lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ a) ≫ w := by
    simp only [hcyl, LeanFormalizations.Quasicategories.leftCylinderEndpoint, ← Category.assoc]
    congr 1
    ext : 1
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc, ← ha]
      simp
  have h₀ := end_i 0 (simplicialJoinInl Δ[0] Δ[0]) (by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl, pointJoinPoint_inl_eq_const])
  have h₁ := end_i 1 (simplicialJoinInr Δ[0] Δ[0]) (by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr, pointJoinPoint_inr_eq_const])
  rw [hw₀] at h₀
  rw [hw₁] at h₁
  refine ⟨SSet.yonedaEquiv σ, hcyl, ?_, ?_⟩
  · rw [h₀, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  · rw [h₁, ← Category.assoc, CartesianMonoidalCategory.lift_snd]
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply σ, SSet.yonedaEquiv_symm_zero]
    exact SSet.comp_const _ _

end Comma

/-- HTT Proposition 5.3.1.22, converse direction. For a regular cardinal `κ`, an
∞-category `C` is `κ`-filtered if every `κ`-small simplicial set `K` has a cofinal diagonal
`C ⟶ Fun(K, C)`. -/
theorem isKappaFiltered_of_isCofinal_functorDiagonal {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (h : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → IsCofinal (functorDiagonal K C)) :
    IsKappaFiltered C κ := by
  refine isKappaFiltered_of_exists_cylinder hκ fun K hK j ↦ ?_
  have hc := (isCofinal_iff_isWeaklyContractible_pullback (functorDiagonal K C)).1 (h hK)
    (functionSpaceVertexEquiv K C j)
  obtain ⟨t⟩ := hc.nonempty
  exact exists_cylinder_of_diagonalComma_vertex j t

section Smallness

/-- A simplicial set is `κ`-small when it is covered by fewer than `κ` maps out of `κ`-small
simplicial sets: each nondegenerate simplex is the image of a nondegenerate simplex of one of
them. -/
private theorem diagonalCofinal_hasCardinalLT_nonDegenerate_of_cover {Z : SSet.{u}}
    {ι : Type*} {Y : ι → SSet.{u}} (f : ∀ i, Y i ⟶ Z) {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hι : HasCardinalLT ι κ) (hY : ∀ i, HasCardinalLT (Y i).N κ)
    (hf : ∀ (n : ℕ) (z : Z _⦋n⦌), ∃ i y, (f i).app _ y = z) : HasCardinalLT Z.N κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have lift (z : Z.N) : ∃ p : Σ i, (Y i).N, SSet.S.map (f p.1) p.2.toS = z.toS := by
    obtain ⟨n, z, rfl⟩ := z.mk_surjective
    obtain ⟨i, y, hy⟩ := hf n z.val
    exact ⟨⟨i, SSet.N.mk y (SSet.nonDegenerate_of_app_apply (f i) (hy ▸ z.property))⟩,
      congrArg (fun z : Z _⦋n⦌ ↦ SSet.S.mk z) hy⟩
  choose g hg using lift
  refine (hasCardinalLT_sigma _ κ hι hY).of_injective g fun a b h ↦ ?_
  exact (SSet.N.ext_iff _ _).mpr ((hg a).symm.trans
    ((congrArg (fun p : Σ i, (Y i).N ↦ SSet.S.map (f p.1) p.2.toS) h).trans (hg b)))

/-- The product of two `κ`-small simplicial sets is `κ`-small. It is covered by the images of
the products of standard simplices `Δ[p] ⊗ Δ[q]`, one for each pair of nondegenerate
simplices. -/
private theorem diagonalCofinal_hasCardinalLT_nonDegenerate_tensor {X Y : SSet.{u}}
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hX : HasCardinalLT X.N κ) (hY : HasCardinalLT Y.N κ) :
    HasCardinalLT (X ⊗ Y).N κ := by
  refine diagonalCofinal_hasCardinalLT_nonDegenerate_of_cover (Y := fun p : X.N × Y.N ↦
      (Δ[p.1.dim] : SSet.{u}) ⊗ Δ[p.2.dim])
    (fun p ↦ SSet.yonedaEquiv.symm p.1.simplex ⊗ₘ SSet.yonedaEquiv.symm p.2.simplex) hκ
    (hasCardinalLT_prod hκ.aleph0_le hX hY)
    (fun _ ↦ hasCardinalLT_of_finite _ κ hκ.aleph0_le) fun n z ↦ ?_
  have hz : z ∈ (⊤ : (X ⊗ Y).Subcomplex).obj (op ⦋n⦌) := Set.mem_univ _
  rw [← SSet.iSup_subcomplexOfSimplex_prod_eq_top] at hz
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, SSet.Subcomplex.ofSimplexProd_eq_range] at hz
  obtain ⟨x₁, x₂, y, hy⟩ := hz
  exact ⟨(x₁, x₂), y, hy⟩

end Smallness

section Forward

/-- The associativity of the join, stated for the Book join. -/
private def diagonalJoinAssoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

private theorem simplicialJoinInl_diagonalJoinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫ (diagonalJoinAssoc X Y Z).inv =
      simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z := by
  have h : simplicialJoinInl (simplicialJoin X Y) Z ≫ (diagonalJoinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z
  rw [Iso.comp_inv_eq, Category.assoc, h]
  exact ((simplicialJoinInl_naturality (𝟙 X) (simplicialJoinInl Y Z)).trans
    (Category.id_comp _)).symm

private theorem map_inl_diagonalJoinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) ≫
        (diagonalJoinAssoc X Y Z).inv =
      simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z).symm

private theorem simplicialJoinInr_diagonalJoinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinInr X (simplicialJoin Y Z) ≫ (diagonalJoinAssoc X Y Z).inv =
      simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) := by
  rw [Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z).symm

@[reassoc]
private theorem diagonalJoin_map_left_comp {X X' X'' Y : SSet.{u}} (f : X ⟶ X')
    (g : X' ⟶ X'') :
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 Y) ≫ simplicialJoinBifunctor.map (g ×ₘ 𝟙 Y) =
      simplicialJoinBifunctor.map ((f ≫ g) ×ₘ 𝟙 Y) := by
  rw [← Functor.map_comp, prod_comp, Category.comp_id]

/-- The step of the forward direction of HTT Proposition 5.3.1.22. In the comma object of a
`κ`-small diagram `x` in a `κ`-filtered ∞-category, every finite diagram extends over its
right cone. -/
private theorem diagonalComma_extend_simplicialRightCone {K C L : SSet.{u}}
    {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ) (hK : HasCardinalLT K.N κ) (hL : L.Finite)
    (x : K ⟶ C) (t : L ⟶ diagonalComma x) :
    ∃ g : simplicialRightCone L ⟶ diagonalComma x, simplicialRightConeDiagram.app L ≫ g = t := by
  have hκ := hC.2.1
  let B := simplicialJoin (Δ[0] : SSet.{u}) L
  let σ := t ≫ pullback.fst _ _
  let w := diagonalCommaCylinder x t
  -- The simplicial subset covered by the images of `w` and `σ`, and a right cone on it.
  let I : C.Subcomplex := Subcomplex.range w ⊔ Subcomplex.range σ
  let wI : K ⊗ B ⟶ I := Subcomplex.lift w le_sup_left
  let σI : L ⟶ I := Subcomplex.lift σ le_sup_right
  have hwI : wI ≫ I.ι = w := rfl
  have hσI : σI ≫ I.ι = σ := rfl
  have hB : HasCardinalLT B.N κ :=
    LeanFormalizations.Quasicategories.IsKappaSmall.join hκ.aleph0_le
      (hasCardinalLT_of_finite _ κ hκ.aleph0_le) (hasCardinalLT_of_finite _ κ hκ.aleph0_le)
  have hI : HasCardinalLT (I : SSet.{u}).N κ := by
    refine diagonalCofinal_hasCardinalLT_nonDegenerate_of_cover
      (Y := fun b : Bool ↦ cond b (K ⊗ B) L)
      (fun b ↦ Bool.rec (motive := fun b ↦ cond b (K ⊗ B) L ⟶ I) σI wI b) hκ
      (hasCardinalLT_of_finite _ κ hκ.aleph0_le) (fun b ↦ ?_) ?_
    · cases b
      · exact hasCardinalLT_of_finite L.N κ hκ.aleph0_le
      · exact diagonalCofinal_hasCardinalLT_nonDegenerate_tensor hκ hK hB
    · rintro n ⟨z, (⟨y, hy⟩ | ⟨y, hy⟩)⟩
      · exact ⟨true, y, Subtype.ext hy⟩
      · exact ⟨false, y, Subtype.ext hy⟩
  obtain ⟨G, hG⟩ : ∃ G : simplicialJoin (I : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl _ Δ[0] ≫ G = I.ι :=
    hC.2.2 hI I.ι
  have hwσ : (K ◁ simplicialJoinInr Δ[0] L) ≫ wI = snd K L ≫ σI := by
    rw [← cancel_mono I.ι, Category.assoc, hwI, Category.assoc, hσI]
    exact diagonalCommaCylinder_inr x t
  -- The new point of the comma object on `L ⋆ Δ⁰`.
  let α := diagonalJoinAssoc (Δ[0] : SSet.{u}) L Δ[0]
  let σ' : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (σI ×ₘ 𝟙 Δ[0]) ≫ G
  let w' : K ⊗ simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin L Δ[0]) ⟶ C :=
    (K ◁ α.inv) ≫ coneCylinderComparison K B ≫ simplicialJoinBifunctor.map (wI ×ₘ 𝟙 Δ[0]) ≫ G
  have hw' : (K ◁ simplicialJoinInl B Δ[0]) ≫ coneCylinderComparison K B ≫
      simplicialJoinBifunctor.map (wI ×ₘ 𝟙 Δ[0]) ≫ G = w := by
    rw [whiskerLeft_simplicialJoinInl_coneCylinderComparison_assoc,
      reassoc_of% simplicialJoinInl_naturality wI (𝟙 Δ[0]), hG, hwI]
  have h₀ : (K ◁ simplicialJoinInl Δ[0] (simplicialJoin L Δ[0])) ≫ w' = fst K Δ[0] ≫ x := by
    rw [← whiskerLeft_comp_assoc, simplicialJoinInl_diagonalJoinAssoc_inv, whiskerLeft_comp_assoc,
      hw']
    exact diagonalCommaCylinder_inl x t
  have h₁ : (K ◁ simplicialJoinInr Δ[0] (simplicialJoin L Δ[0])) ≫ w' =
      snd K (simplicialJoin L Δ[0]) ≫ σ' := by
    rw [← whiskerLeft_comp_assoc, simplicialJoinInr_diagonalJoinAssoc_inv,
      coneCylinderComparison_naturality_right_assoc, diagonalJoin_map_left_comp_assoc, hwσ,
      ← diagonalJoin_map_left_comp, Category.assoc, coneCylinderComparison_snd_assoc]
  suffices h : ∃ g : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ diagonalComma x,
      simplicialJoinInl L Δ[0] ≫ g = t from h
  refine ⟨diagonalCommaMk x σ' w' h₀ h₁, diagonalComma_hom_ext x ?_ ?_⟩
  · rw [Category.assoc, diagonalCommaMk_fst,
      reassoc_of% simplicialJoinInl_naturality σI (𝟙 Δ[0]), hG, hσI]
  · rw [diagonalCommaCylinder_comp, diagonalCommaCylinder_mk, ← whiskerLeft_comp_assoc,
      map_inl_diagonalJoinAssoc_inv, hw']

end Forward

/-- HTT Proposition 5.3.1.22, forward direction. For a regular cardinal `κ`, every diagonal
`C ⟶ Fun(K, C)` of a `κ`-filtered ∞-category `C` with `K` a `κ`-small simplicial set is
cofinal. The proof differs from the printed one; see the module documentation. -/
theorem isCofinal_functorDiagonal_of_isKappaFiltered {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) {K : SSet.{u}} (hK : HasCardinalLT K.N κ) :
    IsCofinal (functorDiagonal K C) := by
  have : C.Quasicategory := hC.1
  refine (isCofinal_iff_isWeaklyContractible_pullback (functorDiagonal K C)).2 fun v ↦ ?_
  obtain ⟨x, rfl⟩ := (functionSpaceVertexEquiv K C).surjective v
  exact isWeaklyContractible_of_extend_simplicialRightCone fun L hL t ↦
    diagonalComma_extend_simplicialRightCone hC hK hL x t

/-- HTT Proposition 5.3.1.22. For a regular cardinal `κ`, an ∞-category `C` is `κ`-filtered
exactly when each diagonal `C ⟶ Fun(K, C)` with `K` a `κ`-small simplicial set is
cofinal. -/
theorem isKappaFiltered_iff_isCofinal_functorDiagonal {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered C κ ↔
      ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → IsCofinal (functorDiagonal K C) :=
  ⟨fun hC _ hK ↦ isCofinal_functorDiagonal_of_isKappaFiltered hC hK,
    isKappaFiltered_of_isCofinal_functorDiagonal hκ⟩

end

end HigherToposTheory
