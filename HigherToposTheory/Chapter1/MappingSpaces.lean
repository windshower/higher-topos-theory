module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import HigherToposTheory.Chapter4.FatUndercategoryFibres
public import HigherToposTheory.Chapter4.NecklaceNormalForm
public import LeanFormalizations.Quasicategories.MappingSpaceDuality
public import LeanFormalizations.Quasicategories.MappingSpaceTransport
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
-- For Keima Akasaka's private `oppositeCylinderHom`, `oppositeCylinderHom_isIso`,
-- `oppositeCylinderHom_comp` and `oppositeCylinderTests_computation` in
-- `LeanFormalizations/Quasicategories/MappingSpaceCylinderOpposite.lean`,
-- lean-formalizations add9228.
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Mapping spaces of simplicial sets

[HTT §1.2.2, Definition 1.2.2.1 to Remark 1.2.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=44),
printed pp. 26–28.

**Definition 1.2.2.1.** For vertices `x` and `y` of a simplicial set `S`, `Map_S(x, y)` is the
hom object from `x` to `y` of the H-enriched homotopy category `hS` of Definition 1.1.5.14
(`homotopyMappingSpace`). By construction it is the class in `H` of the coherent hom
`Map_{C[S]}(x, y)` (`homotopyMappingSpace_eq`). A simplicial map induces maps of these objects
(`homotopyMappingSpaceMap`), and these are all isomorphisms exactly when the map is fully faithful
in the sense of Definition 1.2.10.1 (`isFullyFaithful_iff_isIso_homotopyMappingSpaceMap`).

**Warning 1.2.2.2.** The same symbol also denotes, for objects `X` and `Y` of `(Set_Δ)/S`, the
simplicial set `Y^X ×_{S^X} {φ}` with `φ` the structure map of `X` (`overMappingSpace`). It is
the strict fibre of postcomposition `Y^X ⟶ S^X` over the vertex `φ`
(`overMappingSpace_isPullback`, `overMappingSpace_fiberPoint_vertex`). Its maps from `K` are the
maps `X × K ⟶ Y` over `S` (`overMappingSpaceHomEquiv`); its vertices are the maps `X ⟶ Y` over
`S` (`overMappingSpaceVertexEquiv`).

**Remark 1.2.2.4, the representation clause.** For an ∞-category `S`, the zigzag of §2.2 through
the Q-realization identifies `Hom^R_S(x, y)` with `Map_S(x, y)` in `H`
(`rightMappingSpaceIsoHomotopyMappingSpace`): the projection of Proposition 2.2.2.7 and the
comparison of Proposition 2.2.4.1 are both weak homotopy equivalences.

**Remark 1.2.2.5.** The three mapping spaces are
* `Hom^R_S(x, y)`, the Book's `rightMappingSpace x y` of Proposition 1.2.2.3;
* `Hom^L_S(x, y)`, the shared `leftMappingSpace x y`. It is the opposite of `Hom^R_{S^op}(y, x)`
  (`leftMappingSpaceIsoOpRightMappingSpace`), and its `n`-simplices are the `(n + 1)`-simplices of
  `S` with initial vertex `x` and the remaining face constant at `y`
  (`leftMappingSpaceStdSimplexEquiv`);
* `Hom_S(x, y) = {x} ×_S S^{Δ¹} ×_S {y}`, the shared `cylinderMappingFiber x y`. It is self-dual:
  its opposite is the same construction in `S^op` with the endpoints exchanged
  (`cylinderMappingFiberOpIso`).

The two inclusions `Hom^R_S(x, y) ⟶ Hom_S(x, y) ⟵ Hom^L_S(x, y)` are
`rightMappingSpaceCylinderInclusion` and the shared `leftMappingSpaceToCylinderFiber`. Both are
natural in `S` (`rightMappingSpaceCylinderInclusion_naturality` and the shared
`leftMappingSpaceToCylinderFiber_naturality`). For an ∞-category both have simplicial homotopy
inverses (Corollary 4.2.1.8, `hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions`), so
`Hom^R_S(x, y)` and `Hom^L_S(x, y)` are homotopy equivalent
(`exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace`).

The right construction is not self-dual and the two one-sided spaces differ in general. The
witness is the 2-simplex with its edge `{0, 1}` collapsed, from the collapsed vertex `a` to the
image `b` of the vertex `2`. There `Hom^R(a, b)` has an edge with distinct endpoints, namely the
2-simplex itself, while every edge of `Hom^L(a, b)` is a loop. This edge invariant is preserved by
isomorphisms and by passage to the opposite (`exists_isEmpty_iso_rightMappingSpace_op`,
`exists_isEmpty_iso_leftMappingSpace_rightMappingSpace`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.Quasicategories (leftMappingSpace leftMappingSpaceHomEquiv
  leftMappingSpaceHomEquiv_naturality leftMappingSpaceOpIso cylinderMappingFiber
  cylinderMappingFiberHomEquiv cylinderMappingFiberMap cylinderReverse
  leftMappingSpaceToCylinderFiber rightMappingSpaceToCylinderFiber_naturality
  HasSimplicialHomotopyInverse KanHomotopyCategory leftMappingSpace_kanComplex
  cylinderMappingFiber_kanComplex sectionSpace sectionSpaceHomEquiv functionSpaceDiagramPoint)
open LeanFormalizations.Quasicategories.KanHomotopyCategory (classOf classOf_comp
  isIso_classOf_iff_hasSimplicialHomotopyInverse)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Definition 1.2.2.1 -/

/-- **HTT Definition 1.2.2.1.** For vertices `x` and `y` of a simplicial set `S`, the object
`Map_S(x, y)` of `H` is the hom object from `x` to `y` in the H-enriched homotopy category of
`S` (Definition 1.1.5.14). -/
abbrev homotopyMappingSpace (S : SSet.{u}) (x y : S _⦋0⦌) :
    SimplicialGeometricHomotopyCategory.{u} :=
  SimplicialMap.homotopyEnrichmentVertex S x ⟶[SimplicialGeometricHomotopyCategory.{u}]
    SimplicialMap.homotopyEnrichmentVertex S y

/-- `Map_S(x, y)` is the class in `H` of the hom `Map_{C[S]}(x, y)` of the coherent realization
between the objects labelled by `x` and `y`. This is `SimplicialMap.homotopyEnrichment_hom`
stated for `Map_S(x, y)`. -/
theorem homotopyMappingSpace_eq (S : SSet.{u}) (x y : S _⦋0⦌) :
    homotopyMappingSpace S x y = toSimplicialGeometricHomotopyCategory.obj
      (realizedHom coherentRealization coherentRealizationObjectsIso x y) :=
  SimplicialMap.homotopyEnrichment_hom x y

/-- A simplicial map `f : S ⟶ T` induces `Map_S(x, y) ⟶ Map_T(f x, f y)`, the class of its
action on coherent homs. -/
@[expose]
def homotopyMappingSpaceMap {S T : SSet.{u}} (f : S ⟶ T) (x y : S _⦋0⦌) :
    homotopyMappingSpace S x y ⟶ homotopyMappingSpace T (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) :=
  toSimplicialGeometricHomotopyCategory.map
    (realizedHomMap coherentRealization coherentRealizationObjectsIso f rfl rfl)

/-- A simplicial map is fully faithful in the sense of Definition 1.2.10.1 exactly when it induces
isomorphisms of all the objects `Map_S(x, y)`. -/
theorem isFullyFaithful_iff_isIso_homotopyMappingSpaceMap {S T : SSet.{u}} (f : S ⟶ T) :
    SimplicialMap.IsFullyFaithful f ↔ ∀ x y : S _⦋0⦌, IsIso (homotopyMappingSpaceMap f x y) :=
  SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory f

/-- A categorical equivalence induces isomorphisms of all the objects `Map_S(x, y)`. -/
theorem SimplicialMap.IsCategoricalEquivalence.isIso_homotopyMappingSpaceMap {S T : SSet.{u}}
    {f : S ⟶ T} (hf : SimplicialMap.IsCategoricalEquivalence f) (x y : S _⦋0⦌) :
    IsIso (homotopyMappingSpaceMap f x y) :=
  (isFullyFaithful_iff_isIso_homotopyMappingSpaceMap f).1
    ((SimplicialMap.isGeometricEquivalence_iff f).1 hf).1 x y

/-! ### Remark 1.2.2.4: `Hom^R` represents `Map_S` for an ∞-category -/

/-- The Q-realization projection of Proposition 2.2.2.7 is invertible in `H`. -/
instance isIso_localized_coherentRightMappingProjection (K : SSet.{u}) :
    IsIso (toSimplicialGeometricHomotopyCategory.map (coherentRightMappingProjection.app K)) :=
  Localization.inverts toSimplicialGeometricHomotopyCategory simplicialGeometricWeakEquivalences _
    (coherentRightMappingProjection_geometricWeakEquivalence K)

/-- Over an ∞-category, the comparison of Proposition 2.2.4.1 is invertible in `H`. -/
instance isIso_localized_rightMappingComparison {S : SSet.{u}} [S.Quasicategory] (x y : S _⦋0⦌) :
    IsIso (toSimplicialGeometricHomotopyCategory.map (rightMappingComparison x y)) :=
  Localization.inverts toSimplicialGeometricHomotopyCategory simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_rightMappingComparison x y)

/-- For an ∞-category `S`, `Hom^R_S(x, y)` represents `Map_S(x, y)`: the isomorphism in `H`
inverts the Q-realization projection of Proposition 2.2.2.7 and then applies the comparison
`|Hom^R_S(x, y)|_Q ⟶ Map_{C[S]}(x, y)` of Proposition 2.2.4.1. -/
def rightMappingSpaceIsoHomotopyMappingSpace {S : SSet.{u}} [S.Quasicategory] (x y : S _⦋0⦌) :
    toSimplicialGeometricHomotopyCategory.obj (rightMappingSpace x y) ≅
      homotopyMappingSpace S x y :=
  (asIso (toSimplicialGeometricHomotopyCategory.map
      (coherentRightMappingProjection.app (rightMappingSpace x y)))).symm ≪≫
    asIso (toSimplicialGeometricHomotopyCategory.map (rightMappingComparison x y))

/-- The isomorphism is the inverse of the projection followed by the comparison. -/
theorem rightMappingSpaceIsoHomotopyMappingSpace_hom {S : SSet.{u}} [S.Quasicategory]
    (x y : S _⦋0⦌) :
    (rightMappingSpaceIsoHomotopyMappingSpace x y).hom =
      inv (toSimplicialGeometricHomotopyCategory.map
        (coherentRightMappingProjection.app (rightMappingSpace x y))) ≫
      toSimplicialGeometricHomotopyCategory.map (rightMappingComparison x y) := by
  simp only [rightMappingSpaceIsoHomotopyMappingSpace, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    asIso_hom]

/-! ### Warning 1.2.2.2 -/

/-- **HTT Warning 1.2.2.2.** For objects `X` and `Y` of `(Set_Δ)/S`, the simplicial mapping object
`Map_S(X, Y) = Y^X ×_{S^X} {φ}`, where `φ` is the structure map of `X`. -/
abbrev overMappingSpace {S : SSet.{u}} (X Y : Over S) : SSet.{u} :=
  sectionSpace Y.hom X.hom

/-- The vertex of `S^X` along which `Map_S(X, Y)` is the fibre corresponds to the structure map. -/
theorem overMappingSpace_fiberPoint_vertex {S : SSet.{u}} (X : Over S) :
    SSet.yonedaEquiv (functionSpaceDiagramPoint X.hom) =
      SSet.functionSpaceVertexEquiv X.left S X.hom :=
  Equiv.apply_symm_apply _ _

/-- `Map_S(X, Y)` is the pullback of postcomposition `Y^X ⟶ S^X` along the vertex `φ`. -/
theorem overMappingSpace_isPullback {S : SSet.{u}} (X Y : Over S) :
    IsPullback
      (pullback.fst _ _ : overMappingSpace X Y ⟶ (ihom X.left).obj Y.left)
      (pullback.snd _ _ : overMappingSpace X Y ⟶ (Δ[0] : SSet.{u}))
      ((ihom X.left).map Y.hom) (functionSpaceDiagramPoint X.hom) :=
  IsPullback.of_hasPullback _ _

/-- Maps `K ⟶ Map_S(X, Y)` are maps `X × K ⟶ Y` over `S`, where `X × K` lies over `S` through
`X`. -/
def overMappingSpaceHomEquiv {S : SSet.{u}} (X Y : Over S) (K : SSet.{u}) :
    (K ⟶ overMappingSpace X Y) ≃
      { f : X.left ⊗ K ⟶ Y.left // f ≫ Y.hom = CartesianMonoidalCategory.fst X.left K ≫ X.hom } :=
  sectionSpaceHomEquiv Y.hom X.hom K

/-- The vertices of `Map_S(X, Y)` are the maps `X ⟶ Y` over `S`. -/
def overMappingSpaceVertexEquiv {S : SSet.{u}} (X Y : Over S) :
    (overMappingSpace X Y) _⦋0⦌ ≃ (X ⟶ Y) := by
  let t : X.left ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from X.left
  let s : X.left ⟶ X.left ⊗ (Δ[0] : SSet.{u}) := CartesianMonoidalCategory.lift (𝟙 X.left) t
  have hs : CartesianMonoidalCategory.fst X.left Δ[0] ≫ s = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [s]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine SSet.yonedaEquiv.symm.trans ((overMappingSpaceHomEquiv X Y Δ[0]).trans
    { toFun := fun f ↦ Over.homMk (s ≫ f.val) (by
        rw [Category.assoc, f.property, ← Category.assoc]
        simp [s])
      invFun := fun g ↦ ⟨CartesianMonoidalCategory.fst X.left Δ[0] ≫ g.left, by
        rw [Category.assoc, Over.w]⟩
      left_inv := fun f ↦ Subtype.ext (by
        change CartesianMonoidalCategory.fst X.left Δ[0] ≫ s ≫ f.val = f.val
        rw [← Category.assoc, hs, Category.id_comp])
      right_inv := fun g ↦ Over.OverMorphism.ext (by
        change s ≫ CartesianMonoidalCategory.fst X.left Δ[0] ≫ g.left = g.left
        simp [s]) })

/-- The vertex attached to a map `g : X ⟶ Y` over `S` is the family `X × Δ⁰ ⟶ Y` obtained by
first projecting to `X`. -/
theorem overMappingSpaceVertexEquiv_symm_apply {S : SSet.{u}} (X Y : Over S) (g : X ⟶ Y) :
    (overMappingSpaceHomEquiv X Y Δ[0]
        (SSet.yonedaEquiv.symm ((overMappingSpaceVertexEquiv X Y).symm g))).val =
      CartesianMonoidalCategory.fst X.left Δ[0] ≫ g.left := by
  simp [overMappingSpaceVertexEquiv]

/-! ### Remark 1.2.2.5: the left and cylinder mapping spaces -/

section Remark

variable {C : SSet.{u}}

/-- `Hom^L_C(x, y)` is the opposite of the Book right mapping space `Hom^R_{C^op}(y, x)`, which is
the printed definition. -/
@[expose]
def leftMappingSpaceIsoOpRightMappingSpace (x y : C _⦋0⦌) :
    leftMappingSpace x y ≅
      (rightMappingSpace (C := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)).op :=
  (SSet.opFunctorCompOpFunctorIso.app (leftMappingSpace x y)).symm ≪≫
    SSet.opFunctor.mapIso (leftMappingSpaceOpIso x y ≪≫ (rightMappingSpaceIso _ _).symm)

/-- An `n`-simplex of `Hom^L_C(x, y)` is an `(n + 1)`-simplex of `C` whose initial vertex is `x`
and whose face opposite that vertex is constant at `y`. Here `0 + n + 1` is `n + 1`: the first
block is the vertex `0` and the second block is `{1, …, n + 1}`. -/
def leftMappingSpaceStdSimplexEquiv (x y : C _⦋0⦌) (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) ≃
      { a : (Δ[0 + n + 1] : SSet.{u}) ⟶ C //
        SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌) ≫ a = SSet.const x ∧
        SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌) ≫ a = SSet.const y } := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n
  refine (leftMappingSpaceHomEquiv Δ[n] x y).trans ((e.homCongr (Iso.refl C)).subtypeEquiv ?_)
  intro f
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
    ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  simp only [e, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The simplex of `C` attached to a simplex of `Hom^L_C(x, y)` is its join extension in
ordered-sum coordinates. -/
theorem leftMappingSpaceStdSimplexEquiv_val (x y : C _⦋0⦌) (n : ℕ)
    (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) :
    (leftMappingSpaceStdSimplexEquiv x y n f).val =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 n).inv ≫
        (leftMappingSpaceHomEquiv Δ[n] x y f).val := by
  change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 n).inv ≫
    (leftMappingSpaceHomEquiv Δ[n] x y f).val ≫ 𝟙 C = _
  rw [Category.comp_id]

/-- `Hom_C(x, y) = {x} ×_C C^{Δ¹} ×_C {y}` is self-dual: its opposite is `Hom_{C^op}(y, x)`.
On probes, the isomorphism reverses the cylinder (`cylinderMappingFiberOpIso_computation`).
This is Keima Akasaka's shared comparison, private in the shared library. -/
def cylinderMappingFiberOpIso (x y : C _⦋0⦌) :
    (cylinderMappingFiber x y).op ≅
      cylinderMappingFiber (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
  have := LeanFormalizations.Quasicategories.oppositeCylinderHom_isIso x y
  asIso (LeanFormalizations.Quasicategories.oppositeCylinderHom x y)

/-- The opposite of a cylinder `Δ¹ × T ⟶ C` constant at `x` and `y` on the two ends, with the
interval reversed, is the cylinder of the opposite probe. -/
theorem cylinderMappingFiberOpIso_computation {T : SSet.{u}} (x y : C _⦋0⦌)
    (f : T ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv _ _
        (SSet.opFunctor.map f ≫ (cylinderMappingFiberOpIso x y).hom)).val =
      (cylinderReverse T).hom ≫ SSet.opFunctor.map (cylinderMappingFiberHomEquiv x y f).val := by
  change (cylinderMappingFiberHomEquiv _ _ (SSet.opFunctor.map f ≫
    LeanFormalizations.Quasicategories.oppositeCylinderHom x y)).val = _
  rw [LeanFormalizations.Quasicategories.oppositeCylinderHom_comp,
    LeanFormalizations.Quasicategories.oppositeCylinderTests_computation]

/-- The inclusion `Hom^R_C(x, y) ⟶ Hom_C(x, y)` is natural in `C`. -/
theorem rightMappingSpaceCylinderInclusion_naturality {D : SSet.{u}} (f : C ⟶ D) (x y : C _⦋0⦌) :
    rightMappingSpaceCylinderInclusion x y ≫ cylinderMappingFiberMap f x y =
      rightMappingSpaceMap f x y ≫
        rightMappingSpaceCylinderInclusion (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  rw [rightMappingSpaceCylinderInclusion, Category.assoc,
    rightMappingSpaceToCylinderFiber_naturality, ← Category.assoc,
    ← rightMappingSpaceIso_naturality, Category.assoc,
    rightMappingSpaceCylinderInclusion]

/-- Over an ∞-category, `Hom^R_C(x, y)` and `Hom^L_C(x, y)` are homotopy equivalent: follow the
right inclusion into `Hom_C(x, y)` by a homotopy inverse of the left one (Corollary 4.2.1.8). -/
theorem exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace [C.Quasicategory]
    (x y : C _⦋0⦌) :
    ∃ f : rightMappingSpace x y ⟶ leftMappingSpace x y, HasSimplicialHomotopyInverse f := by
  obtain ⟨hR, t, hL₁, hL₂⟩ := hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions x y
  let R : KanHomotopyCategory.{u} := ⟨_, rightMappingSpace_kanComplex x y⟩
  let L : KanHomotopyCategory.{u} := ⟨_, leftMappingSpace_kanComplex x y⟩
  let H : KanHomotopyCategory.{u} := ⟨_, cylinderMappingFiber_kanComplex x y⟩
  have : IsIso (classOf (X := R) (Y := H) (rightMappingSpaceCylinderInclusion x y)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hR
  have : IsIso (classOf (X := H) (Y := L) t) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 ⟨_, hL₂, hL₁⟩
  refine ⟨rightMappingSpaceCylinderInclusion x y ≫ t,
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := R) (Y := L) _).1 ?_⟩
  rw [classOf_comp (Y := H)]
  infer_instance

end Remark

/-! ### Remark 1.2.2.5: the two one-sided spaces differ in general -/

section Witness

/-- Simplices of the 2-simplex with the edge `{0, 1}` collapsed: the collapsed vertex, or a simplex
of `Δ²` whose last vertex is `2`. -/
private abbrev CollapsedSimplex (n : SimplexCategory) : Type :=
  Option {f : n ⟶ ⦋2⦌ // f.toOrderHom (Fin.last n.len) = 2}

/-- Restriction along a simplex operator; a restriction missing the vertex `2` collapses. -/
private def collapsedMap {m n : SimplexCategory} (g : m ⟶ n) :
    CollapsedSimplex n → CollapsedSimplex m := fun s ↦
  s.bind fun f ↦ if h : (g ≫ f.1).toOrderHom (Fin.last m.len) = 2 then some ⟨g ≫ f.1, h⟩ else none

private theorem collapsedMap_id (n : SimplexCategory) (s : CollapsedSimplex n) :
    collapsedMap (𝟙 n) s = s := by
  rcases s with _ | ⟨f, hf⟩
  · rfl
  · simp [collapsedMap, hf]

private theorem last_eq_two_of_comp {k m : SimplexCategory} (h : k ⟶ m) (g : m ⟶ ⦋2⦌)
    (h₂ : (h ≫ g).toOrderHom (Fin.last k.len) = 2) : g.toOrderHom (Fin.last m.len) = 2 := by
  have hle := g.toOrderHom.monotone (Fin.le_last (h.toOrderHom (Fin.last k.len)))
  have h₃ : g.toOrderHom (h.toOrderHom (Fin.last k.len)) = 2 := h₂
  rw [h₃] at hle
  exact le_antisymm (Fin.le_last _) hle

private theorem collapsedMap_comp {k m n : SimplexCategory} (h : k ⟶ m) (g : m ⟶ n)
    (s : CollapsedSimplex n) : collapsedMap (h ≫ g) s = collapsedMap h (collapsedMap g s) := by
  rcases s with _ | ⟨f, hf⟩
  · rfl
  · simp only [collapsedMap, Option.bind_some]
    by_cases h₁ : (g ≫ f).toOrderHom (Fin.last m.len) = 2
    · simp only [h₁, ↓reduceDIte, Option.bind_some, Category.assoc]
    · have h₂ : ¬ (h ≫ g ≫ f).toOrderHom (Fin.last k.len) = 2 :=
        fun h₂ ↦ h₁ (last_eq_two_of_comp h _ h₂)
      simp only [h₁, ↓reduceDIte, Option.bind_none, Category.assoc, h₂]

/-- The 2-simplex with its edge `{0, 1}` collapsed to a vertex. -/
private def collapsedTriangle : SSet.{u} where
  obj n := ULift.{u} (CollapsedSimplex n.unop)
  map g := ↾fun s ↦ ⟨collapsedMap g.unop s.down⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro s
    exact congrArg ULift.up (collapsedMap_id _ s.down)
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro s
    exact congrArg ULift.up (collapsedMap_comp h.unop g.unop s.down)

private abbrev W : SSet.{u} := collapsedTriangle.{u}

/-- The collapsed vertex. -/
private abbrev wa : W.{u} _⦋0⦌ := ⟨none⟩

/-- The vertex `2`. -/
private abbrev wb : W.{u} _⦋0⦌ := ⟨some ⟨SimplexCategory.const ⦋0⦌ ⦋2⦌ 2, rfl⟩⟩

/-- The nondegenerate 2-simplex. -/
private abbrev wσ : W.{u} _⦋2⦌ := ⟨some ⟨𝟙 ⦋2⦌, rfl⟩⟩

private theorem W_map_down {m n : SimplexCategory} (g : m ⟶ n) (s : W.{u}.obj (op n)) :
    (W.{u}.map g.op s).down = collapsedMap g s.down := rfl

private theorem rightProbe_inl :
    SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ SSet.yonedaEquiv.symm wσ.{u} =
      SSet.const wa := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
  apply ULift.ext
  rw [W_map_down]
  have : ¬ ((AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ 𝟙 ⦋2⦌).toOrderHom (Fin.last 1) = 2 := by
    decide
  simp only [collapsedMap, Option.bind_some, this, ↓reduceDIte]
  rfl

private theorem rightProbe_inr :
    SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ SSet.yonedaEquiv.symm wσ.{u} =
      SSet.const wb := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  apply ULift.ext
  rw [W_map_down]
  have : ((AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ 𝟙 ⦋2⦌).toOrderHom (Fin.last 0) = 2 := by
    decide
  simp only [collapsedMap, Option.bind_some, this, ↓reduceDIte, Option.some.injEq]
  apply Subtype.ext
  ext i
  fin_cases i
  rfl

/-- Every edge of `K` has equal endpoints. Isomorphisms and opposites preserve this. -/
private def EdgesAreLoops (K : SSet.{u}) : Prop := ∀ e : K _⦋1⦌, K.δ 0 e = K.δ 1 e

private theorem EdgesAreLoops.of_iso {K L : SSet.{u}} (i : K ≅ L) (h : EdgesAreLoops K) :
    EdgesAreLoops L := by
  intro e
  have h' := congrArg (i.hom.app _) (h (i.inv.app _ e))
  simp only [SimplicialObject.δ] at h' ⊢
  simp only [← NatTrans.naturality_apply, Iso.inv_hom_id_app_apply] at h'
  exact h'

private theorem EdgesAreLoops.op {K : SSet.{u}} (h : EdgesAreLoops K) : EdgesAreLoops K.op := by
  intro e
  rw [SSet.op_δ, SSet.op_δ]
  exact congrArg SSet.opObjEquiv.symm (h (SSet.opObjEquiv e)).symm

/-- The 2-simplex gives an edge of `Hom^R(a, b)` between its two other edges. -/
private theorem not_edgesAreLoops_right : ¬ EdgesAreLoops (rightMappingSpace wa.{u} wb) := by
  intro h
  let f := (rightMappingSpaceStdSimplexEquiv wa.{u} wb 1).symm
    ⟨SSet.yonedaEquiv.symm wσ, rightProbe_inl, rightProbe_inr⟩
  have hf : (rightMappingSpaceStdSimplexEquiv wa.{u} wb 1 f).val = SSet.yonedaEquiv.symm wσ := by
    simp only [f, Equiv.apply_symm_apply]
  have h₁ := h (SSet.yonedaEquiv f)
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp] at h₁
  have h₂ := congrArg (fun g ↦ (rightMappingSpaceStdSimplexEquiv wa.{u} wb 0 g).val)
    (SSet.yonedaEquiv.injective h₁)
  simp only [CosimplicialObject.δ] at h₂
  rw [rightMappingSpaceStdSimplexEquiv_naturality, rightMappingSpaceStdSimplexEquiv_naturality, hf,
    SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left] at h₂
  have h₃ := congrArg ULift.down (SSet.yonedaEquiv.symm.injective h₂)
  rw [W_map_down, W_map_down] at h₃
  have c₀ : (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) (𝟙 ⦋0⦌) ≫
    𝟙 ⦋2⦌).toOrderHom (Fin.last 1) = 2 := by decide
  have c₁ : (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) (𝟙 ⦋0⦌) ≫
    𝟙 ⦋2⦌).toOrderHom (Fin.last 1) = 2 := by decide
  simp only [collapsedMap, Option.bind_some, c₀, c₁, ↓reduceDIte, Option.some.injEq] at h₃
  have h₄ : (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) (𝟙 ⦋0⦌) ≫
      𝟙 ⦋2⦌).toOrderHom 0 = (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌)
        (𝟙 ⦋0⦌) ≫ 𝟙 ⦋2⦌).toOrderHom 0 :=
    congrArg (fun g : {f : ⦋1⦌ ⟶ ⦋2⦌ // _} ↦ g.1.toOrderHom 0) h₃
  exact absurd h₄ (by decide)

/-- Every edge of `Hom^L(a, b)` comes from a 2-simplex whose last edge is degenerate at `b`. -/
private theorem edgesAreLoops_left : EdgesAreLoops (leftMappingSpace wa.{u} wb) := by
  intro e
  let f : Δ[1] ⟶ leftMappingSpace wa.{u} wb := SSet.yonedaEquiv.symm e
  have hf : SSet.yonedaEquiv f = e := Equiv.apply_symm_apply _ _
  rw [← hf, ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
  congr 1
  apply (leftMappingSpaceHomEquiv Δ[0] wa wb).injective
  apply Subtype.ext
  rw [leftMappingSpaceHomEquiv_naturality, leftMappingSpaceHomEquiv_naturality]
  let g := leftMappingSpaceHomEquiv Δ[1] wa wb f
  let J := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1
  let g' : Δ[0 + 1 + 1] ⟶ W.{u} := J.inv ≫ g.val
  have hg : g.val = J.hom ≫ g' := by simp [g']
  have hinr : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫ g' = SSet.const wb := by
    rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Category.assoc, ← hg]
    exact g.property.2
  have hstep (i : Fin 2) :
      ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map (SSet.stdSimplex.δ i)).right ≫ g.val =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
          SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
            (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)) ≫ g' := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌)
      (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)
    rw [CategoryTheory.Functor.map_id] at h
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)) ≫ g.val = _
    rw [hg, ← Category.assoc, h, Category.assoc]
  change ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map (SSet.stdSimplex.δ 0)).right ≫ g.val =
    ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map (SSet.stdSimplex.δ 1)).right ≫ g.val
  rw [hstep, hstep]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality]
  have hz := congrArg (fun k : Δ[1] ⟶ W.{u} ↦ (SSet.yonedaEquiv k).down) hinr
  simp only [← SSet.yonedaEquiv_naturality] at hz
  have hcv : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).toOrderHom
      (Fin.last 1) = 2 := by decide
  have hb : (SSet.yonedaEquiv (SSet.const wb : Δ[1] ⟶ W.{u})).down =
      some ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 2, hcv⟩ := by
    have hb' : (SSet.const wb : Δ[1] ⟶ W.{u}) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm wb := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hb', SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
    change collapsedMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (some ⟨SimplexCategory.const ⦋0⦌ ⦋2⦌ 2, rfl⟩) = _
    simp only [collapsedMap, Option.bind_some, hcv, ↓reduceDIte]
  rw [hb] at hz
  generalize SSet.yonedaEquiv g' = z at hz ⊢
  obtain ⟨_ | ⟨φ, hφ⟩⟩ := z
  · change collapsedMap (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) none = _ at hz
    simp [collapsedMap] at hz
  change collapsedMap (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) (some ⟨φ, hφ⟩) = _ at hz
  have ev {m : SimplexCategory} (t : m ⟶ ⦋0 + 1 + 1⦌) (j) :
      (t ≫ φ).toOrderHom j = φ.toOrderHom (t.toOrderHom j) := rfl
  have hφ₁ : φ.toOrderHom 1 = 2 := by
    by_cases hc : (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ φ).toOrderHom (Fin.last 1) = 2
    · simp only [collapsedMap, Option.bind_some, hc, ↓reduceDIte, Option.some.injEq] at hz
      have h0 := congrArg (fun t : {f : ⦋1⦌ ⟶ ⦋2⦌ // _} ↦ t.1.toOrderHom 0) hz
      simp only [ev] at h0
      rwa [show (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌).toOrderHom 0 = 1 by decide] at h0
    · simp only [collapsedMap, Option.bind_some, hc, ↓reduceDIte, reduceCtorEq] at hz
  apply ULift.ext
  change collapsedMap
      (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌))
      (some ⟨φ, hφ⟩) = collapsedMap (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
        (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌)) (some ⟨φ, hφ⟩)
  have c₀ : (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) ≫
      φ).toOrderHom (Fin.last 1) = 2 := by
    rw [ev, show (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
      (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌)).toOrderHom (Fin.last 1) = Fin.last 2 by decide]
    exact hφ
  have c₁ : (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) ≫
      φ).toOrderHom (Fin.last 1) = 2 := by
    rw [ev, show (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
      (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌)).toOrderHom (Fin.last 1) = 1 by decide]
    exact hφ₁
  simp only [collapsedMap, Option.bind_some, c₀, c₁, ↓reduceDIte, Option.some.injEq]
  apply Subtype.ext
  ext j
  simp only [ev]
  let t₀ := AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌)
  let t₁ := AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌)
  fin_cases j
  · change (φ.toOrderHom (t₀.toOrderHom 0) : ℕ) = φ.toOrderHom (t₁.toOrderHom 0)
    rw [show t₀.toOrderHom 0 = 0 by decide, show t₁.toOrderHom 0 = 0 by decide]
  · change (φ.toOrderHom (t₀.toOrderHom 1) : ℕ) = φ.toOrderHom (t₁.toOrderHom 1)
    rw [show t₀.toOrderHom 1 = Fin.last 2 by decide, show t₁.toOrderHom 1 = 1 by decide, hφ₁]
    exact congrArg Fin.val hφ

/-- **HTT Remark 1.2.2.5, the right construction is not self-dual.** There are a simplicial set `S`
and vertices `x` and `y` with `Hom^R_{S^op}(x, y)` not isomorphic to `Hom^R_S(y, x)`. -/
theorem exists_isEmpty_iso_rightMappingSpace_op :
    ∃ (S : SSet.{u}) (x y : S _⦋0⦌), IsEmpty
      (rightMappingSpace (C := S.op) (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm y) ≅
        rightMappingSpace y x) := by
  refine ⟨W.{u}, wb, wa, ⟨fun i ↦ not_edgesAreLoops_right (EdgesAreLoops.of_iso i ?_)⟩⟩
  exact (EdgesAreLoops.op edgesAreLoops_left).of_iso
    (leftMappingSpaceOpIso wa wb ≪≫ (rightMappingSpaceIso _ _).symm)

/-- **HTT Remark 1.2.2.5, the two one-sided spaces differ.** There are a simplicial set `S` and
vertices `x` and `y` with `Hom^L_S(x, y)` not isomorphic to `Hom^R_S(x, y)`. -/
theorem exists_isEmpty_iso_leftMappingSpace_rightMappingSpace :
    ∃ (S : SSet.{u}) (x y : S _⦋0⦌), IsEmpty (leftMappingSpace x y ≅ rightMappingSpace x y) :=
  ⟨W.{u}, wa, wb, ⟨fun i ↦ not_edgesAreLoops_right (edgesAreLoops_left.of_iso i)⟩⟩

/-- **HTT Remark 1.2.2.5, the reading with opposites.** There are a simplicial set `S` and vertices
`x` and `y` with `Hom^R_{S^op}(x, y)` not isomorphic to the opposite of `Hom^R_S(y, x)`. Such an
isomorphism would give `Hom^L_S(y, x) ≅ Hom^R_S(y, x)` through
`leftMappingSpaceIsoOpRightMappingSpace`. -/
theorem exists_isEmpty_iso_rightMappingSpace_op_op :
    ∃ (S : SSet.{u}) (x y : S _⦋0⦌), IsEmpty
      (rightMappingSpace (C := S.op) (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm y) ≅
        (rightMappingSpace y x).op) := by
  obtain ⟨S, a, b, h⟩ := exists_isEmpty_iso_leftMappingSpace_rightMappingSpace.{u}
  refine ⟨S, b, a, ⟨fun i ↦ h.false ?_⟩⟩
  exact leftMappingSpaceIsoOpRightMappingSpace a b ≪≫ SSet.opFunctor.mapIso i ≪≫
    SSet.opFunctorCompOpFunctorIso.app _

end Witness

end

end HigherToposTheory
