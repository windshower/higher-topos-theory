module

public import HigherToposTheory.Chapter4.ConstantConeMappingSpace
public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import HigherToposTheory.Chapter2.HFinalInvariance
import all HigherToposTheory.Chapter4.ConstantConeMappingSpace
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence

/-!
# Tensors over spaces

[HTT Remark 5.5.1.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=478),
printed pp. 460–461. We use the colimit of the actual constant diagram and
the composition comparison of Corollary 4.4.4.9.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-- A specified colimit of the constant diagram at `x` indexed by `K`. -/
structure SpaceTensor (C : SSet.{u}) (x : C _⦋0⦌) (K : SSet.{u}) where
  cone : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C
  diagram : colimitConeDiagram cone = SSet.const x
  isColimit : IsColimitDiagram cone

namespace SpaceTensor

variable {C A K : SSet.{u}} {x : C _⦋0⦌}

/-- The tensor exists as soon as the ambient category admits small colimits. -/
def ofSmallColimits (hC : HasSmallColimits C) (x : C _⦋0⦌) (K : SSet.{u}) :
    SpaceTensor C x K :=
  ⟨(hC K (SSet.const x)).choose, (hC K (SSet.const x)).choose_spec.1,
    (hC K (SSet.const x)).choose_spec.2⟩

/-- A tensor by a shape small in the specified universe of indexing shapes. -/
def ofAdmitsSmallColimits (hC : PresheafAmbient.AdmitsSmallColimits.{v, u} C)
    (x : C _⦋0⦌) (K : SSet.{u}) [FunctorToTypes.Small.{v} K] : SpaceTensor C x K :=
  let q := hC (SSet.const x : K ⟶ C)
  ⟨q.choose, q.choose_spec.1, q.choose_spec.2⟩

/-- The object of the ambient category at the apex of the actual tensor cone. -/
abbrev apex (t : SpaceTensor C x K) : C _⦋0⦌ := colimitConeApex t.cone

/-- The mapping-space comparison is composition with the specified cone,
with the target expressed as the actual exponential. -/
@[expose] def mappingSpaceIso [C.Quasicategory] (t : SpaceTensor C x K) (z : C _⦋0⦌) :
    toKanHomotopyCategory.obj (leftMappingSpace t.apex z) ≅
      toKanHomotopyCategory.obj ((ihom K).obj (cylinderMappingFiber x z)) := by
  letI := (isColimitDiagram_iff_constantConeMappingSpaceComposition t.cone t.diagram).1 t.isColimit z
  exact asIso (toKanHomotopyCategory.map (constantConeMappingSpaceComposition t.cone t.diagram z))

/-- The forward map of the tensor isomorphism is the original composition map. -/
theorem mappingSpaceIso_hom [C.Quasicategory] (t : SpaceTensor C x K) (z : C _⦋0⦌) :
    (t.mappingSpaceIso z).hom =
      toKanHomotopyCategory.map (constantConeMappingSpaceComposition t.cone t.diagram z) := rfl

/-- The category of extensions of the tensor cone, over its free
target in the original ambient category. -/
abbrev extensions (t : SpaceTensor C x K) : Over C :=
  Over.mk (simplicialUndercategoryProjection t.cone)

/-- Restrict extensions to the specified apex, with the free target fixed.
This is the left leg of the natural mapping-space comparison over `C`. -/
def extensionsToApex (t : SpaceTensor C x K) :
    t.extensions ⟶
      Over.mk (simplicialUndercategoryProjection (simplicialJoinInr K Δ[0] ≫ t.cone)) :=
  Over.homMk (simplicialUndercategoryChange t.cone (simplicialJoinInr K Δ[0]) (𝟙 C) (by simp))
    (by
      change _ ≫ simplicialUndercategoryProjection _ = simplicialUndercategoryProjection _
      rw [simplicialUndercategoryChange_projection, Category.comp_id])

/-- Restrict extensions to the literal constant diagram, with the free
target fixed. This is the right leg of the natural comparison over `C`. -/
def extensionsToDiagram (t : SpaceTensor C x K) :
    t.extensions ⟶ Over.mk (simplicialUndercategoryProjection (colimitConeDiagram t.cone)) :=
  Over.homMk (simplicialUndercategoryChange t.cone (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp))
    (by
      change _ ≫ simplicialUndercategoryProjection _ = simplicialUndercategoryProjection _
      rw [simplicialUndercategoryChange_projection, Category.comp_id])

/-- Both legs of the natural mapping-space comparison over the original
category are trivial Kan fibrations on their total spaces. -/
theorem extensions_trivialKanFibrations [C.Quasicategory] (t : SpaceTensor C x K) :
    trivialKanFibrations t.extensionsToApex.left ∧
      trivialKanFibrations t.extensionsToDiagram.left := by
  constructor
  · exact trivialKanFibrations_simplicialUndercategoryRestrict _
      (isRightAnodyne_simplicialRightConePoint K) t.cone
  · exact (isColimitDiagram_iff_trivialKanFibrations_coneRestriction t.cone).1 t.isColimit

/-- The two actual restrictions identify the representing cone and the
constant diagram in the covariant localization over the moving target. -/
def covariantComparison [C.Quasicategory] (t : SpaceTensor C x K) :
    (covariantHEquivalences C).Q.obj
      (Over.mk (simplicialUndercategoryProjection (simplicialJoinInr K Δ[0] ≫ t.cone))) ≅
    (covariantHEquivalences C).Q.obj
      (Over.mk (simplicialUndercategoryProjection (colimitConeDiagram t.cone))) := by
  let W := covariantHEquivalences C
  have hl : W t.extensionsToApex :=
    covariantHEquivalences_of_rlp_monomorphisms _ (trivialKanFibrations_eq_rlp_monomorphisms ▸
      t.extensions_trivialKanFibrations.1)
  have hr : W t.extensionsToDiagram :=
    covariantHEquivalences_of_rlp_monomorphisms _ (trivialKanFibrations_eq_rlp_monomorphisms ▸
      t.extensions_trivialKanFibrations.2)
  letI := Localization.inverts W.Q W _ hl
  letI := Localization.inverts W.Q W _ hr
  exact (asIso (W.Q.map t.extensionsToApex)).symm ≪≫ asIso (W.Q.map t.extensionsToDiagram)

/-- Restrict the actual cone to a new indexing simplicial set. -/
def restrictCone (t : SpaceTensor C x K) (k : A ⟶ K) : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ C :=
  simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ t.cone

theorem restrictCone_diagram (t : SpaceTensor C x K) (k : A ⟶ K) :
    colimitConeDiagram (t.restrictCone k) = SSet.const x := by
  simp only [colimitConeDiagram, restrictCone, ← Category.assoc, simplicialJoinInl_naturality]
  change k ≫ colimitConeDiagram t.cone = SSet.const x
  rw [t.diagram, SSet.comp_const]

theorem restrictCone_apex (t : SpaceTensor C x K) (k : A ⟶ K) :
    colimitConeApex (t.restrictCone k) = t.apex := by
  simp only [colimitConeApex, restrictCone, ← Category.assoc, simplicialJoinInr_naturality,
    Category.id_comp]

end SpaceTensor

section ShapeChange

variable {A K C : SSet.{u}}

/-- On the actual strict cone fiber, forgetting part of the indexing shape
is induced by precomposition of the thin join. -/
abbrev constantConeFiberRestrict (k : A ⟶ K) (x z : C _⦋0⦌) :
    simplicialUndercategoryFiber (SSet.const x : K ⟶ C) (SSet.const z) ⟶
      simplicialUndercategoryFiber (SSet.const x : A ⟶ C) (SSet.const z) :=
  simplicialUndercategoryFiberChange (SSet.const x : K ⟶ C) k (𝟙 C) (by simp)
    (SSet.const z) (by simp)

private abbrev coneCylinderCoordinates (K T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ T) ⟶ (K ⊗ T) ⊗ Δ[1] :=
  (constantDiagramCylinderReorder K T).hom ≫ (cylinderReorder K T).inv

private theorem coneCylinderCoordinates_shape {T : SSet.{u}} (k : A ⟶ K) :
    (Δ[1] ◁ (k ▷ T)) ≫ coneCylinderCoordinates K T =
      coneCylinderCoordinates A T ≫ ((k ▷ T) ▷ (Δ[1] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp [coneCylinderCoordinates, constantDiagramCylinderReorder, cylinderReorder]
  · simp [coneCylinderCoordinates, constantDiagramCylinderReorder, cylinderReorder]

private theorem coneCylinderCoordinates_endpoint (K T : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i (K ⊗ T) ≫ coneCylinderCoordinates K T =
      lift (𝟙 (K ⊗ T)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp [coneCylinderCoordinates, constantDiagramCylinderReorder, cylinderReorder, leftCylinderEndpoint]
  · simp [coneCylinderCoordinates, constantDiagramCylinderReorder, cylinderReorder, leftCylinderEndpoint]

private theorem coneCylinderCoordinates_parameter (K : SSet.{u}) {T U : SSet.{u}} (f : T ⟶ U) :
    (Δ[1] ◁ (K ◁ f)) ≫ coneCylinderCoordinates K U =
      coneCylinderCoordinates K T ≫ ((K ◁ f) ▷ (Δ[1] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp [coneCylinderCoordinates, constantDiagramCylinderReorder, cylinderReorder]
  · simp [coneCylinderCoordinates, constantDiagramCylinderReorder, cylinderReorder]

private def fatConstantArrows (x : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ fatUndercategory (SSet.const x : K ⟶ C)) : K ⊗ T ⟶ fixedSourceArrows x :=
  (fixedSourceArrowsHomEquiv x).symm
    ⟨coneCylinderCoordinates K T ≫ fatJoinCylinder K T ≫
      (fatUndercategoryHomEquiv (SSet.const x) T f).val, by
      rw [← Category.assoc, coneCylinderCoordinates_endpoint]
      change SSet.ι₀ ≫ fatJoinCylinder K T ≫ _ = _
      rw [ι₀_fatJoinCylinder_assoc, (fatUndercategoryHomEquiv _ _ f).property, SSet.comp_const]⟩

private theorem fatConstantArrows_target (x : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ fatUndercategory (SSet.const x : K ⟶ C)) :
    fatConstantArrows x f ≫ fixedSourceArrowsTarget x =
      snd K T ≫ f ≫ fatUndercategoryProjection (SSet.const x) := by
  rw [← fixedSourceArrowsHomEquiv_target, fatConstantArrows, Equiv.apply_symm_apply]
  change leftCylinderEndpoint 1 (K ⊗ T) ≫
    (coneCylinderCoordinates K T ≫ fatJoinCylinder K T ≫ _) = _
  rw [← Category.assoc, coneCylinderCoordinates_endpoint]
  change SSet.ι₁ ≫ fatJoinCylinder K T ≫ _ = _
  rw [ι₁_fatJoinCylinder_assoc, fatUndercategoryProjection_homEquiv]

private theorem fatConstantArrows_natural (x : C _⦋0⦌) {T U : SSet.{u}} (k : T ⟶ U)
    (f : U ⟶ fatUndercategory (SSet.const x : K ⟶ C)) :
    fatConstantArrows x (k ≫ f) = (K ◁ k) ≫ fatConstantArrows x f := by
  apply (fixedSourceArrowsHomEquiv x).injective
  apply Subtype.ext
  rw [fixedSourceArrowsHomEquiv_naturality, fatConstantArrows, Equiv.apply_symm_apply,
    fatConstantArrows, Equiv.apply_symm_apply]
  change coneCylinderCoordinates K T ≫ fatJoinCylinder K T ≫
      (fatUndercategoryHomEquiv (SSet.const x) T (k ≫ f)).val =
    (Δ[1] ◁ (K ◁ k)) ≫ coneCylinderCoordinates K U ≫ fatJoinCylinder K U ≫
      (fatUndercategoryHomEquiv (SSet.const x) U f).val
  rw [fatUndercategoryHomEquiv_naturality, ← Category.assoc (Δ[1] ◁ (K ◁ k)),
    coneCylinderCoordinates_parameter]
  simp only [Category.assoc]
  rw [fatJoin.cylinder_map_assoc]
  simp only [tensorHom_def, id_whiskerRight, Category.id_comp]

/-- A constant fat cone with moving target is a family of fixed-source
arrows with a common target. The map keeps the free target over `C`. -/
def fatConstantConeToCotensor (x : C _⦋0⦌) :
    Over.mk (fatUndercategoryProjection (SSet.const x : K ⟶ C)) ⟶
      Over.mk (leftFibrationCotensorProjection (fixedSourceArrowsTarget x) K) :=
  let p := fatUndercategoryProjection (SSet.const x : K ⟶ C)
  let a := (cotensorProbeEquiv (fixedSourceArrowsTarget x) K p).symm
    ⟨fatConstantArrows x (𝟙 _), by simpa only [Category.id_comp] using fatConstantArrows_target x (𝟙 _)⟩
  Over.homMk a.val a.property

private theorem fatConstantConeToCotensor_probe (x : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ fatUndercategory (SSet.const x : K ⟶ C)) :
    uncurry (f ≫ (fatConstantConeToCotensor (K := K) x).left ≫ cotensorFst (fixedSourceArrowsTarget x) K) =
      fatConstantArrows x f := by
  have h := congrArg Subtype.val ((cotensorProbeEquiv (fixedSourceArrowsTarget x) K
    (fatUndercategoryProjection (SSet.const x : K ⟶ C))).apply_symm_apply
      ⟨fatConstantArrows x (𝟙 _), by simpa only [Category.id_comp] using fatConstantArrows_target x (𝟙 _)⟩)
  change uncurry ((fatConstantConeToCotensor (K := K) x).left ≫ _) = _ at h
  rw [uncurry_natural_left, h, ← fatConstantArrows_natural, Category.comp_id]

private def fatConstantConeFromArrows (x : C _⦋0⦌) {T : SSet.{u}}
    (g : K ⊗ T ⟶ fixedSourceArrows x) (b : T ⟶ C)
    (hg : g ≫ fixedSourceArrowsTarget x = snd K T ≫ b) :
    T ⟶ fatUndercategory (SSet.const x : K ⟶ C) := by
  let e := (constantDiagramCylinderReorder K T) ≪≫ (cylinderReorder K T).symm
  let a := (fixedSourceArrowsHomEquiv x g).val
  have he (i : Fin 2) :
      lift (𝟙 (K ⊗ T)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ e.inv =
        leftCylinderEndpoint i (K ⊗ T) := by
    rw [← coneCylinderCoordinates_endpoint, Category.assoc]
    change leftCylinderEndpoint i (K ⊗ T) ≫ e.hom ≫ e.inv = _
    rw [e.hom_inv_id, Category.comp_id]
  have h₀ : SSet.ι₀ ≫ e.inv ≫ a = fst K T ≫ SSet.const x := by
    change lift (𝟙 (K ⊗ T)) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ e.inv ≫ a = _
    rw [← Category.assoc, he 0, (fixedSourceArrowsHomEquiv x g).property, SSet.comp_const]
  have h₁ : SSet.ι₁ ≫ e.inv ≫ a = snd K T ≫ b := by
    change lift (𝟙 (K ⊗ T)) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ e.inv ≫ a = _
    rw [← Category.assoc, he 1, fixedSourceArrowsHomEquiv_target, hg]
  exact (fatUndercategoryHomEquiv _ T).symm
    ⟨fatJoin.desc (SSet.const x) (e.inv ≫ a) b h₀ h₁, fatJoin.inl_desc _ _ _ _ _⟩

private theorem fatConstantConeFromArrows_cylinder (x : C _⦋0⦌) {T : SSet.{u}}
    (g : K ⊗ T ⟶ fixedSourceArrows x) (b : T ⟶ C)
    (hg : g ≫ fixedSourceArrowsTarget x = snd K T ≫ b) :
    fatJoinCylinder K T ≫
      (fatUndercategoryHomEquiv _ T (fatConstantConeFromArrows x g b hg)).val =
      ((constantDiagramCylinderReorder K T) ≪≫ (cylinderReorder K T).symm).inv ≫
        (fixedSourceArrowsHomEquiv x g).val := by
  unfold fatConstantConeFromArrows
  rw [Equiv.apply_symm_apply, fatJoin.cylinder_desc]

private theorem fatConstantConeFromArrows_target (x : C _⦋0⦌) {T : SSet.{u}}
    (g : K ⊗ T ⟶ fixedSourceArrows x) (b : T ⟶ C)
    (hg : g ≫ fixedSourceArrowsTarget x = snd K T ≫ b) :
    fatConstantConeFromArrows x g b hg ≫ fatUndercategoryProjection _ = b := by
  rw [fatUndercategoryProjection_homEquiv, fatConstantConeFromArrows, Equiv.apply_symm_apply,
    fatJoin.inr_desc]

private theorem fatConstantArrows_fromArrows (x : C _⦋0⦌) {T : SSet.{u}}
    (g : K ⊗ T ⟶ fixedSourceArrows x) (b : T ⟶ C)
    (hg : g ≫ fixedSourceArrowsTarget x = snd K T ≫ b) :
    fatConstantArrows x (fatConstantConeFromArrows x g b hg) = g := by
  apply (fixedSourceArrowsHomEquiv x).injective
  apply Subtype.ext
  conv_lhs => rw [fatConstantArrows, Equiv.apply_symm_apply]
  change coneCylinderCoordinates K T ≫ fatJoinCylinder K T ≫
    (fatUndercategoryHomEquiv _ T (fatConstantConeFromArrows x g b hg)).val = _
  rw [fatConstantConeFromArrows_cylinder]
  exact ((constantDiagramCylinderReorder K T) ≪≫ (cylinderReorder K T).symm).hom_inv_id_assoc _

private theorem fatConstantArrows_ext (x : C _⦋0⦌) {T : SSet.{u}}
    {f g : T ⟶ fatUndercategory (SSet.const x : K ⟶ C)}
    (h : fatConstantArrows x f = fatConstantArrows x g)
    (hb : f ≫ fatUndercategoryProjection _ = g ≫ fatUndercategoryProjection _) : f = g := by
  apply (fatUndercategoryHomEquiv _ T).injective
  apply Subtype.ext
  apply fatJoin.hom_ext
  · exact (fatUndercategoryHomEquiv _ T f).property.trans
      (fatUndercategoryHomEquiv _ T g).property.symm
  · have he := congrArg (fun a ↦ (fixedSourceArrowsHomEquiv x a).val) h
    simp only [fatConstantArrows, Equiv.apply_symm_apply] at he
    exact (cancel_epi (coneCylinderCoordinates K T)).1 he
  · simpa only [fatUndercategoryProjection_homEquiv] using hb

/-- The constant fat cone left fibration is the actual cotensor of the
fixed-source arrow left fibration over the original target. -/
def fatConstantConeCotensorIso (x : C _⦋0⦌) :
    Over.mk (fatUndercategoryProjection (SSet.const x : K ⟶ C)) ≅
      Over.mk (leftFibrationCotensorProjection (fixedSourceArrowsTarget x) K) := by
  let p := fixedSourceArrowsTarget x
  let b := leftFibrationCotensorProjection p K
  let a := cotensorProbeEquiv p K b ⟨𝟙 _, Category.id_comp _⟩
  let m := fatConstantConeFromArrows x a.val b a.property
  let r := fatConstantConeToCotensor (K := K) x
  have hm : m ≫ fatUndercategoryProjection (SSet.const x) = b :=
    fatConstantConeFromArrows_target x _ _ _
  have ha : a.val = uncurry (cotensorFst p K) := by
    change uncurry (𝟙 _ ≫ _) = _
    rw [Category.id_comp]
  have hr : r.left ≫ b = fatUndercategoryProjection (SSet.const x) := Over.w r
  refine ⟨r, Over.homMk m hm, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    change r.left ≫ m = 𝟙 _
    apply fatConstantArrows_ext x
    · rw [fatConstantArrows_natural, fatConstantArrows_fromArrows, ha,
        ← uncurry_natural_left]
      change uncurry ((fatConstantConeToCotensor (K := K) x).left ≫
        cotensorFst (fixedSourceArrowsTarget x) K) =
        fatConstantArrows x (𝟙 (fatUndercategory (SSet.const x : K ⟶ C)))
      simpa only [Category.id_comp] using fatConstantConeToCotensor_probe (K := K) x (𝟙 _)
    · rw [Category.assoc, hm, hr, Category.id_comp]
  · apply Over.OverMorphism.ext
    change m ≫ r.left = 𝟙 _
    apply pullback.hom_ext
    · apply uncurry_injective
      rw [Category.assoc, fatConstantConeToCotensor_probe, fatConstantArrows_fromArrows,
        ha, Category.id_comp]
    · change (m ≫ r.left) ≫ b = 𝟙 _ ≫ b
      rw [Category.assoc, hr, hm, Category.id_comp]

private def thinToFatOver (p : K ⟶ C) :
    Over.mk (simplicialUndercategoryProjection p) ⟶ Over.mk (fatUndercategoryProjection p) :=
  Over.homMk (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p)

/-- The original thin constant cone maps to the cotensor over its actual target. -/
def constantConeToCotensor (x : C _⦋0⦌) :
    Over.mk (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)) ⟶
      Over.mk (leftFibrationCotensorProjection (fixedSourceArrowsTarget x) K) :=
  thinToFatOver (SSet.const x) ≫ fatConstantConeToCotensor x

private theorem covariantHEquivalences_thinToFat [C.Quasicategory] (p : K ⟶ C) :
    covariantHEquivalences C (thinToFatOver p) := by
  let f := thinToFatOver p
  apply (covariantHEquivalences_iff_geometric_vertexFibres f
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p))
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p))).2
  intro z
  have h : ((Over.pullback z).map f).left = fatUndercategoryFiberComparison p z := by
    apply pullback.hom_ext <;> simp [f, thinToFatOver]
  rw [h]
  let := kanComplex_simplicialUndercategoryFiber p z
  let := kanComplex_fatUndercategoryFiber p z
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p z)

/-- The constant cone comparison becomes invertible over the moving target. -/
theorem covariantHEquivalences_constantConeToCotensor [C.Quasicategory] (x : C _⦋0⦌) :
    covariantHEquivalences C (constantConeToCotensor (K := K) x) := by
  apply covariantHEquivalences_comp (covariantHEquivalences_thinToFat (SSet.const x : K ⟶ C))
  let : IsIso (fatConstantConeToCotensor (K := K) x) :=
    (fatConstantConeCotensorIso (K := K) x).isIso_hom
  exact covariantHEquivalences_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)

/-- Corepresentability over the original moving target, in the covariant
localization, using the cotensor of the fixed-source arrow fibration. -/
def SpaceTensor.covariantCotensorComparison [C.Quasicategory] {x : C _⦋0⦌}
    (t : SpaceTensor C x K) :
    (covariantHEquivalences C).Q.obj
      (Over.mk (simplicialUndercategoryProjection (simplicialJoinInr K Δ[0] ≫ t.cone))) ≅
    (covariantHEquivalences C).Q.obj
      (Over.mk (leftFibrationCotensorProjection (fixedSourceArrowsTarget x) K)) := by
  let W := covariantHEquivalences C
  letI := Localization.inverts W.Q W _ (covariantHEquivalences_constantConeToCotensor (K := K) x)
  exact t.covariantComparison ≪≫ W.Q.mapIso
    (eqToIso (congrArg (fun p ↦ Over.mk (simplicialUndercategoryProjection p)) t.diagram)) ≪≫
    asIso (W.Q.map (constantConeToCotensor (K := K) x))

private theorem constantConeFiberComparison_probe (x z : C _⦋0⦌) {T : SSet.{u}}
    (a : T ⟶ simplicialUndercategoryFiber (SSet.const x : K ⟶ C) (SSet.const z)) :
    (cylinderMappingFiberHomEquiv x z
      (uncurry (a ≫ constantConeFiberComparison x z))).val =
        coneCylinderCoordinates K T ≫ fatJoinCylinder K T ≫
          (fatUndercategoryHomEquiv (SSet.const x : K ⟶ C) T
            (a ≫ pullback.fst _ _ ≫ fatUndercategoryComparison (SSet.const x))).val := by
  let p : K ⟶ C := SSet.const x
  let g := a ≫ fatUndercategoryFiberComparison p (SSet.const z)
  have h (p : K ⟶ C) (g : T ⟶ fatUndercategoryFiber p (SSet.const z)) :
      (cylinderMappingFiberHomEquiv (SSet.functionSpaceVertexEquiv K C p)
        (SSet.functionSpaceVertexEquiv K C (SSet.const z))
          (g ≫ (fatUndercategoryFiberIsoMappingSpaceToConstant p z).hom)).val =
        curry ((cylinderReorder K T).inv ≫ fatJoinCylinder K T ≫
          (fatConeFiberHomEquiv p z T g).val) := by
    rw [fatUndercategoryFiberIsoMappingSpaceToConstant]
    rw [← fatConeCylinderHomEquiv_naturality, Category.comp_id, fatConeCylinderHomEquiv_probe]
  simp only [constantConeFiberComparison, ← Category.assoc]
  change (cylinderMappingFiberHomEquiv x z
    (uncurry (g ≫ (fatUndercategoryFiberIsoMappingSpaceToConstant p z).hom ≫
      (constantDiagramMappingSpaceIso x z).hom))).val = _
  rw [← Category.assoc g, constantDiagramMappingSpaceIso_cylinder, h, uncurry_curry]
  simp only [coneCylinderCoordinates, Category.assoc]
  have hg : g ≫ pullback.fst (fatUndercategoryProjection p) (SSet.const z) =
      a ≫ pullback.fst (simplicialUndercategoryProjection p) (SSet.const z) ≫
        fatUndercategoryComparison p := by
    simp [g, Category.assoc]
  simp only [fatConeFiberHomEquiv, Equiv.coe_fn_mk]
  rw [hg]

/-- The over-target cotensor comparison restricts to the existing exponential
comparison at each testing vertex. -/
theorem constantConeToCotensor_fiber (x z : C _⦋0⦌) :
    ((Over.pullback (SSet.const z : Δ[0] ⟶ C)).map (constantConeToCotensor (K := K) x)).left ≫
      (leftFibrationCotensorFibreIso (fixedSourceArrowsTarget x) K (SSet.const z)).hom ≫
      (ihom K).map (fixedSourceTargetFiberIso x z).hom = constantConeFiberComparison x z := by
  let b : (Δ[0] : SSet.{u}) ⟶ C := SSet.const z
  let p := fixedSourceArrowsTarget x
  let q := simplicialUndercategoryProjection (SSet.const x : K ⟶ C)
  let f := ((Over.pullback b).map (constantConeToCotensor (K := K) x)).left
  let g := (leftFibrationCotensorFibreIso p K b).hom
  let h := fatUndercategoryComparison (SSet.const x : K ⟶ C)
  change f ≫ g ≫ (ihom K).map (fixedSourceTargetFiberIso x z).hom = _
  have hf : f ≫ pullback.fst (leftFibrationCotensorProjection p K) b =
      pullback.fst q b ≫ (constantConeToCotensor (K := K) x).left :=
    pullback.lift_fst _ _ _
  have hg : uncurry (f ≫ g) ≫ pullback.fst p b =
      fatConstantArrows x (pullback.fst q b ≫ h) := by
    rw [← uncurry_natural_right, Category.assoc, leftFibrationCotensorFibreIso_hom_fst,
      ← Category.assoc f, hf]
    change uncurry ((pullback.fst q b ≫ h ≫ (fatConstantConeToCotensor x).left) ≫
      cotensorFst p K) = _
    rw [← Category.assoc (pullback.fst q b), Category.assoc,
      fatConstantConeToCotensor_probe]
  apply uncurry_injective
  apply (cylinderMappingFiberHomEquiv x z).injective
  apply Subtype.ext
  rw [← Category.assoc f, uncurry_natural_right, fixedSourceTargetFiberIso_computation,
    hg, fatConstantArrows, Equiv.apply_symm_apply,
    ← Category.id_comp (constantConeFiberComparison x z), constantConeFiberComparison_probe]
  rfl

/-- The vertex comparison of the moving cotensor recovers the original
mapping-space composition across the actual apex section and diagram restriction. -/
theorem SpaceTensor.constantConeMappingSpaceComposition_factor [C.Quasicategory]
    {x : C _⦋0⦌} (t : SpaceTensor C x K) (z : C _⦋0⦌) :
    constantConeMappingSpaceComposition t.cone t.diagram z =
      (colimitConeApexFiberIso t.cone z).inv ≫ colimitConeFiberComposition t.cone z ≫
        eqToHom (congrArg (fun p ↦ simplicialUndercategoryFiber p (SSet.const z)) t.diagram) ≫
        ((Over.pullback (SSet.const z : Δ[0] ⟶ C)).map (constantConeToCotensor (K := K) x)).left ≫
        (leftFibrationCotensorFibreIso (fixedSourceArrowsTarget x) K (SSet.const z)).hom ≫
        (ihom K).map (fixedSourceTargetFiberIso x z).hom := by
  rw [constantConeToCotensor_fiber]
  have h (p p' : K ⟶ C) (e : p = p') {U : SSet.{u}}
      (g : diagramMappingSpaceToConstant p' z ⟶ U) :
      fatUndercategoryFiberComparison p (SSet.const z) ≫
      (fatUndercategoryFiberIsoMappingSpaceToConstant p z).hom ≫
      eqToHom (congrArg (fun d ↦ diagramMappingSpaceToConstant d z) e) ≫ g =
      eqToHom (congrArg (fun d ↦ simplicialUndercategoryFiber d (SSet.const z)) e) ≫
      fatUndercategoryFiberComparison p' (SSet.const z) ≫
      (fatUndercategoryFiberIsoMappingSpaceToConstant p' z).hom ≫ g := by
    subst p'
    simp
  simp only [constantConeMappingSpaceComposition, colimitMappingSpaceComposition, eqToIso.hom,
    Category.assoc, constantConeFiberComparison]
  rw [h (colimitConeDiagram t.cone) (SSet.const x) t.diagram]

/-- The comparison with the exponential sends actual shape restriction
to precomposition on the entire mapping-space exponential. -/
theorem constantConeFiberComparison_restrict (k : A ⟶ K) (x z : C _⦋0⦌) :
    constantConeFiberRestrict k x z ≫ constantConeFiberComparison (K := A) x z =
      constantConeFiberComparison (K := K) x z ≫ (pre k).app (cylinderMappingFiber x z) := by
  apply uncurry_injective
  apply (cylinderMappingFiberHomEquiv x z).injective
  apply Subtype.ext
  rw [← Category.id_comp (constantConeFiberRestrict k x z),
    constantConeFiberComparison_probe, Category.id_comp]
  rw [uncurry_pre_app, cylinderMappingFiberHomEquiv_naturality,
    ← Category.id_comp (constantConeFiberComparison (K := K) x z),
    constantConeFiberComparison_probe]
  simp only [Category.assoc, Category.id_comp]
  let T := simplicialUndercategoryFiber (SSet.const x : K ⟶ C) (SSet.const z)
  have hShape (b : (K ⊗ T) ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
      (Δ[1] ◁ (k ▷ T)) ≫ (constantDiagramCylinderReorder K T).hom ≫
          (cylinderReorder K T).inv ≫ b =
        coneCylinderCoordinates A T ≫ ((k ▷ T) ▷ (Δ[1] : SSet.{u})) ≫ b := by
    simpa only [coneCylinderCoordinates, Category.assoc] using congrArg (· ≫ b) (coneCylinderCoordinates_shape (T := T) k)
  have hTensor : k ▷ T = k ⊗ₘ 𝟙 T := by simp [tensorHom_def]
  rw [hShape, hTensor, ← fatJoin.cylinder_map_assoc]
  simp only [Category.assoc, constantConeFiberRestrict, simplicialUndercategoryFiberChange_fst_assoc]
  rw [← fatUndercategoryComparison_change]
  have hFat := fatUndercategoryHomEquiv_change (SSet.const x : K ⟶ C)
    (r := (SSet.const x : A ⟶ C)) k (𝟙 C) (by simp)
    (pullback.fst (simplicialUndercategoryProjection (SSet.const x : K ⟶ C))
      (SSet.const z : Δ[0] ⟶ C) ≫ fatUndercategoryComparison (SSet.const x))
  simp only [Category.assoc, Category.comp_id] at hFat
  rw [hFat]

/-- Weak equivalences of indexing simplicial sets induce invertible maps
on all actual constant cone fibers. -/
theorem isIso_map_constantConeFiberRestrict [C.Quasicategory] (k : A ⟶ K)
    (hk : simplicialGeometricWeakEquivalences k) (x z : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (constantConeFiberRestrict k x z)) := by
  let := cylinderMappingFiber_kanComplex x z
  let := isIso_map_constantConeFiberComparison (K := K) x z
  let := isIso_map_constantConeFiberComparison (K := A) x z
  let := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_pre_app (cylinderMappingFiber x z) hk)
  have h := congrArg (fun f ↦ toKanHomotopyCategory.map f) (constantConeFiberComparison_restrict k x z)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  let : IsIso (toKanHomotopyCategory.map (constantConeFiberRestrict k x z) ≫
      toKanHomotopyCategory.map (constantConeFiberComparison (K := A) x z)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (constantConeFiberComparison (K := A) x z))

/-- The actual change of shape for constant cones keeps the original
projection to their apex. -/
abbrev constantConeRestrict (k : A ⟶ K) (x : C _⦋0⦌) :
    simplicialUndercategory (SSet.const x : K ⟶ C) ⟶
      simplicialUndercategory (SSet.const x : A ⟶ C) :=
  simplicialUndercategoryChange (SSet.const x : K ⟶ C) k (𝟙 C) (by simp)

theorem constantConeRestrict_projection (k : A ⟶ K) (x : C _⦋0⦌) :
    constantConeRestrict k x ≫ simplicialUndercategoryProjection (SSet.const x : A ⟶ C) =
      simplicialUndercategoryProjection (SSet.const x : K ⟶ C) := by
  rw [constantConeRestrict, simplicialUndercategoryChange_projection, Category.comp_id]

@[simp]
theorem constantConeRestrict_id (x : C _⦋0⦌) :
    constantConeRestrict (𝟙 K) x =
      𝟙 (simplicialUndercategory (SSet.const x : K ⟶ C)) :=
  simplicialUndercategoryChange_id _

theorem constantConeRestrict_comp {B : SSet.{u}} (i : A ⟶ B) (j : B ⟶ K)
    (x : C _⦋0⦌) :
    constantConeRestrict j x ≫ constantConeRestrict i x =
      constantConeRestrict (i ≫ j) x := by
  simpa only [constantConeRestrict, Category.id_comp] using
    simplicialUndercategoryChange_comp (SSet.const x : K ⟶ C)
      (r := (SSet.const x : B ⟶ C)) (s := (SSet.const x : A ⟶ C))
      j (𝟙 C) (by simp) i (𝟙 C) (by simp)

/-- The actual constant cone categories over the ambient category agree
up to categorical equivalence when the indexing spaces are equivalent. -/
theorem categoricalEquivalences_constantConeRestrict [C.Quasicategory] (k : A ⟶ K)
    (hk : simplicialGeometricWeakEquivalences k) (x : C _⦋0⦌) :
    categoricalEquivalences (constantConeRestrict k x) := by
  let P := Over.mk (simplicialUndercategoryProjection (SSet.const x : K ⟶ C))
  let Q := Over.mk (simplicialUndercategoryProjection (SSet.const x : A ⟶ C))
  let f : P ⟶ Q := Over.homMk (constantConeRestrict k x) (constantConeRestrict_projection k x)
  change categoricalEquivalences f.left
  apply categoricalEquivalences_of_leftFibrations_of_vertexFibers f
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
  intro v
  let z := SSet.yonedaEquiv v
  have hv : v = SSet.const z := SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const z).symm
  rw [hv]
  have hmap : ((Over.pullback (SSet.const z : Δ[0] ⟶ C)).map f).left =
      constantConeFiberRestrict k x z := by
    apply pullback.hom_ext
    · simp [P, Q, f, constantConeRestrict, constantConeFiberRestrict]
    · simp [P, Q, f, constantConeFiberRestrict]
  rw [hmap]
  exact isIso_map_constantConeFiberRestrict k hk x z

end ShapeChange

namespace SpaceTensor

variable {A K C : SSet.{u}} {x : C _⦋0⦌}

/-- The original tensor cone as a vertex of the constant undercategory. -/
abbrev vertex (t : SpaceTensor C x K) :
    (simplicialUndercategory (SSet.const x : K ⟶ C)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv (SSet.const x)).symm ⟨t.cone, t.diagram⟩

/-- The actual cone vertex is initial in the original undercategory. -/
theorem isInitial_vertex (t : SpaceTensor C x K) :
    IsInfinityColimit (SSet.const x : K ⟶ C) t.vertex := by
  apply (isInfinityColimit_iff_isColimitDiagram _ _).2
  exact (congrArg Subtype.val
    ((simplicialUndercategoryVertexEquiv (SSet.const x)).apply_symm_apply
      ⟨t.cone, t.diagram⟩)).symm ▸ t.isColimit

/-- Restricting the cone vertex gives the vertex of the literal restricted cone. -/
theorem restrict_vertex (t : SpaceTensor C x K) (k : A ⟶ K) :
    (constantConeRestrict k x).app (op ⦋0⦌) t.vertex =
      (simplicialUndercategoryVertexEquiv (SSet.const x)).symm
        ⟨t.restrictCone k, t.restrictCone_diagram k⟩ := by
  rw [vertex, simplicialUndercategoryVertexEquiv_symm_apply,
    simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  apply (simplicialUndercategoryHomEquiv (SSet.const x) Δ[0]).injective
  apply Subtype.ext
  rw [constantConeRestrict, simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Category.comp_id]
  rfl

section InputEdge

variable {y : C _⦋0⦌}

private abbrev inputCylinder (K : SSet.{u}) (e : C.Edge x y) : K ⊗ Δ[1] ⟶ C :=
  snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge

private theorem inputCylinder_source (K : SSet.{u}) (e : C.Edge x y) :
    SSet.ι₀ ≫ inputCylinder K e = SSet.const x := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      (SSet.const x : Δ[0] ⟶ C) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
  have h' := congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) h
  rw [← Category.assoc, stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const] at h'
  rw [inputCylinder, SSet.ι₀_snd_assoc]
  exact h'

private theorem inputCylinder_target (K : SSet.{u}) (e : C.Edge x y) :
    SSet.ι₁ ≫ inputCylinder K e = SSet.const y := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      (SSet.const y : Δ[0] ⟶ C) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]
  have h' := congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) h
  rw [← Category.assoc, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const] at h'
  rw [inputCylinder, SSet.ι₁_snd_assoc]
  exact h'

private abbrev inputRestrictionTarget (K : SSet.{u}) (e : C.Edge x y) :
    simplicialUndercategory (inputCylinder K e) ⟶
      simplicialUndercategory (SSet.const y : K ⟶ C) :=
  simplicialUndercategoryChange (inputCylinder K e) SSet.ι₁ (𝟙 C)
    (by rw [Category.comp_id, inputCylinder_target])

private abbrev inputRestrictionSource (K : SSet.{u}) (e : C.Edge x y) :
    simplicialUndercategory (inputCylinder K e) ⟶
      simplicialUndercategory (SSet.const x : K ⟶ C) :=
  simplicialUndercategoryChange (inputCylinder K e) SSet.ι₀ (𝟙 C)
    (by rw [Category.comp_id, inputCylinder_source])

private theorem trivialKanFibrations_inputRestrictionTarget [C.Quasicategory] (K : SSet.{u})
    (e : C.Edge x y) : trivialKanFibrations (inputRestrictionTarget K e) := by
  suffices ∀ (d : K ⟶ C) (hd : SSet.ι₁ ≫ inputCylinder K e = d),
      trivialKanFibrations (simplicialUndercategoryChange (r := d) (inputCylinder K e)
        SSet.ι₁ (𝟙 C) (by rw [Category.comp_id, hd])) from
    this _ (inputCylinder_target K e)
  intro d hd
  subst d
  exact trivialKanFibrations_simplicialUndercategoryRestrict SSet.ι₁
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      (rightAnodyneExtensions_terminalCylinderEndpoint K)) (inputCylinder K e)

end InputEdge

/-- If the original indexing map is a weak equivalence of spaces,
the actual restricted cone is colimiting with the same apex. -/
def restrictOfWeakEquivalence [C.Quasicategory] (t : SpaceTensor C x K) (k : A ⟶ K)
    (hk : simplicialGeometricWeakEquivalences k) : SpaceTensor C x A where
  cone := t.restrictCone k
  diagram := t.restrictCone_diagram k
  isColimit := by
    have h := (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_constantConeRestrict k hk x)) t.vertex).2
        t.isInitial_vertex.isHInitial
    rw [restrict_vertex] at h
    have hi := (isInfinityColimit_iff_isColimitDiagram _ _).1
      ((isInfinityColimit_iff_isHInitial _ _).2 h)
    rwa [Equiv.apply_symm_apply] at hi

/-- Weak-equivalence restriction keeps the actual cone apex. -/
theorem restrictOfWeakEquivalence_apex [C.Quasicategory] (t : SpaceTensor C x K) (k : A ⟶ K)
    (hk : simplicialGeometricWeakEquivalences k) :
    (t.restrictOfWeakEquivalence k hk).apex = t.apex :=
  t.restrictCone_apex k

/-- The strict undercategory projection sends the tensor cone vertex
to the original colimit apex. -/
theorem vertex_projection (t : SpaceTensor C x K) :
    (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌) t.vertex = t.apex := by
  let p : K ⟶ C := SSet.const x
  let a := (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨t.cone, t.diagram⟩
  have ht : t.vertex = SSet.yonedaEquiv a :=
    simplicialUndercategoryVertexEquiv_symm_apply p _
  rw [ht, ← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv,
    Equiv.apply_symm_apply]

/-- The homotopy category of the actual cone category sees the tensor
cone as initial. -/
private def homotopyInitial (t : SpaceTensor C x K) :
    Limits.IsInitial (SSet.HomotopyCategory.mk t.vertex) :=
  t.isInitial_vertex.isHInitial.isInitial_homotopyCategory.some

/-- The map between chosen tensors induced by a map of indexing spaces.
It is the apex projection of the unique homotopy class of maps out of
the first universal cone into the actual restriction of the second. -/
def map (s : SpaceTensor C x A) (t : SpaceTensor C x K) (k : A ⟶ K) :
    SSet.HomotopyCategory.mk s.apex ⟶ SSet.HomotopyCategory.mk t.apex := by
  let π := SSet.mapHomotopyCategory
    (simplicialUndercategoryProjection (SSet.const x : A ⟶ C))
  let γ := s.homotopyInitial.to
    (SSet.HomotopyCategory.mk ((constantConeRestrict k x).app (op ⦋0⦌) t.vertex))
  have ht :
      (simplicialUndercategoryProjection (SSet.const x : A ⟶ C)).app (op ⦋0⦌)
          ((constantConeRestrict k x).app (op ⦋0⦌) t.vertex) = t.apex := by
    rw [← NatTrans.comp_app_apply, constantConeRestrict_projection, t.vertex_projection]
  have hs' : π.obj (SSet.HomotopyCategory.mk s.vertex) = SSet.HomotopyCategory.mk s.apex := by
    dsimp only [π]
    rw [SSet.mapHomotopyCategory_obj_mk, s.vertex_projection]
  have ht' : π.obj (SSet.HomotopyCategory.mk ((constantConeRestrict k x).app (op ⦋0⦌) t.vertex)) =
      SSet.HomotopyCategory.mk t.apex := by
    dsimp only [π]
    rw [SSet.mapHomotopyCategory_obj_mk, ht]
  exact eqToHom hs'.symm ≫ π.map γ ≫ eqToHom ht'

/-- The input edge acts on an actual tensor by extending the target cone
over the constant-diagram cylinder and comparing with the source colimit. -/
def mapInput [C.Quasicategory] {y : C _⦋0⦌} (s : SpaceTensor C x K)
    (t : SpaceTensor C y K) (e : C.Edge x y) :
    SSet.HomotopyCategory.mk s.apex ⟶ SSet.HomotopyCategory.mk t.apex := by
  let sect := (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_inputRestrictionTarget K e)).choose
  let w := sect.app (op ⦋0⦌) t.vertex
  let a := (inputRestrictionSource K e).app (op ⦋0⦌) w
  let p := simplicialUndercategoryProjection (SSet.const x : K ⟶ C)
  let P := SSet.mapHomotopyCategory p
  have ht : (inputRestrictionTarget K e).app (op ⦋0⦌) w = t.vertex := by
    change (sect ≫ inputRestrictionTarget K e).app (op ⦋0⦌) t.vertex = t.vertex
    rw [(exists_section_of_trivialKanFibrations
      (trivialKanFibrations_inputRestrictionTarget K e)).choose_spec]
    rfl
  have ha : p.app (op ⦋0⦌) a = t.apex := by
    have h₀ : inputRestrictionSource K e ≫ p = simplicialUndercategoryProjection (inputCylinder K e) := by
      rw [inputRestrictionSource, simplicialUndercategoryChange_projection, Category.comp_id]
    have h₁ : inputRestrictionTarget K e ≫
        simplicialUndercategoryProjection (SSet.const y : K ⟶ C) =
        simplicialUndercategoryProjection (inputCylinder K e) := by
      rw [inputRestrictionTarget, simplicialUndercategoryChange_projection, Category.comp_id]
    change (inputRestrictionSource K e ≫ p).app (op ⦋0⦌) w = _
    rw [h₀, ← h₁, NatTrans.comp_app_apply, ht, t.vertex_projection]
  exact eqToHom (by rw [SSet.mapHomotopyCategory_obj_mk, s.vertex_projection]) ≫
    P.map (s.homotopyInitial.to (SSet.HomotopyCategory.mk a)) ≫
      eqToHom (by rw [SSet.mapHomotopyCategory_obj_mk, ha])

/-- Two choices of actual tensor cone have equivalent apex objects,
and the isomorphism is obtained by projecting the initial-cone comparison. -/
def apexIso (s t : SpaceTensor C x K) :
    SSet.HomotopyCategory.mk s.apex ≅ SSet.HomotopyCategory.mk t.apex :=
  eqToIso (congrArg SSet.HomotopyCategory.mk s.vertex_projection).symm ≪≫
    (SSet.mapHomotopyCategory (simplicialUndercategoryProjection (SSet.const x : K ⟶ C))).mapIso
      (s.homotopyInitial.uniqueUpToIso t.homotopyInitial) ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk t.vertex_projection)

/-- A weak equivalence of indexing shapes induces an isomorphism on
the chosen tensors via the actual map of cones. -/
theorem isIso_map_of_weakEquivalence [C.Quasicategory] (s : SpaceTensor C x A)
    (t : SpaceTensor C x K) (k : A ⟶ K) (hk : simplicialGeometricWeakEquivalences k) :
    IsIso (s.map t k) := by
  have h : Limits.IsInitial
      (SSet.HomotopyCategory.mk ((constantConeRestrict k x).app (op ⦋0⦌) t.vertex)) := by
    rw [t.restrict_vertex]
    exact (t.restrictOfWeakEquivalence k hk).homotopyInitial
  unfold map
  let e := s.homotopyInitial.uniqueUpToIso h
  have he : s.homotopyInitial.to _ = e.hom := s.homotopyInitial.hom_ext _ _
  rw [he]
  dsimp only
  let : IsIso e.hom := Iso.isIso_hom e
  infer_instance

@[simp]
theorem map_id (t : SpaceTensor C x K) : t.map t (𝟙 K) = 𝟙 _ := by
  have hv : t.vertex = (constantConeRestrict (𝟙 K) x).app (op ⦋0⦌) t.vertex := by
    rw [constantConeRestrict_id]
    rfl
  unfold map
  let e := eqToHom (congrArg SSet.HomotopyCategory.mk hv)
  have he : t.homotopyInitial.to _ = e := t.homotopyInitial.hom_ext _ _
  rw [he]
  dsimp only [e]
  simp only [eqToHom_map, eqToHom_trans, eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
/-- The maps of tensors compose by restricting the original cones along
the composite indexing map. -/
theorem map_comp {B : SSet.{u}} (r : SpaceTensor C x A)
    (s : SpaceTensor C x B) (t : SpaceTensor C x K) (i : A ⟶ B) (j : B ⟶ K) :
    r.map t (i ≫ j) = r.map s i ≫ s.map t j := by
  let P := SSet.mapHomotopyCategory (simplicialUndercategoryProjection (SSet.const x : A ⟶ C))
  let Q := SSet.mapHomotopyCategory (simplicialUndercategoryProjection (SSet.const x : B ⟶ C))
  let R := SSet.mapHomotopyCategory (constantConeRestrict i x)
  let Z := SSet.HomotopyCategory.mk
    ((constantConeRestrict j x).app (op ⦋0⦌) t.vertex)
  let W := SSet.HomotopyCategory.mk
    ((constantConeRestrict (i ≫ j) x).app (op ⦋0⦌) t.vertex)
  let f := r.homotopyInitial.to (R.obj (SSet.HomotopyCategory.mk s.vertex))
  let g := s.homotopyInitial.to Z
  let h := r.homotopyInitial.to W
  have hR : R ⋙ P = Q :=
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _).symm).trans
      (congrArg SSet.mapHomotopyCategory (constantConeRestrict_projection i x))
  have hW : R.obj Z = W := by
    dsimp only [R, Z, W]
    rw [SSet.mapHomotopyCategory_obj_mk, ← NatTrans.comp_app_apply, constantConeRestrict_comp]
  have hCompose : f ≫ R.map g ≫ eqToHom hW = h := r.homotopyInitial.hom_ext _ _
  have hProject := congrArg P.map hCompose
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hProject
  have hProjection := CategoryTheory.Functor.congr_hom hR g
  simp only [CategoryTheory.Functor.comp_map] at hProjection
  rw [hProjection] at hProject
  unfold map
  change eqToHom _ ≫ P.map h ≫ eqToHom _ =
    (eqToHom _ ≫ P.map f ≫ eqToHom _) ≫ (eqToHom _ ≫ Q.map g ≫ eqToHom _)
  rw [← hProject]
  simp only [Category.assoc, eqToHom_trans]
  have hTransport {U V X Y : C.HomotopyCategory} (a : U = V) (b : V = X) (m : X ⟶ Y) :
      eqToHom a ≫ eqToHom b ≫ m = eqToHom (a.trans b) ≫ m := by
    rw [← Category.assoc, eqToHom_trans]
  rw [hTransport]

/-- For a fixed object, the selected colimit cones give the tensor functor
on the actual simplicial indexing shapes. -/
def ofSmallColimitsFunctor (hC : HasSmallColimits C) (x : C _⦋0⦌) :
    SSet.{u} ⥤ C.HomotopyCategory where
  obj K := SSet.HomotopyCategory.mk (ofSmallColimits hC x K).apex
  map k := (ofSmallColimits hC x _).map (ofSmallColimits hC x _) k
  map_id K := map_id (ofSmallColimits hC x K)
  map_comp i j := map_comp _ _ _ i j

/-- The same-universe choice functor uses the actual projected cone map. -/
theorem ofSmallColimitsFunctor_map (hC : HasSmallColimits C) (x : C _⦋0⦌) (k : A ⟶ K) :
    HEq ((ofSmallColimitsFunctor hC x).map k)
      ((ofSmallColimits hC x A).map (ofSmallColimits hC x K) k) := by
  rfl

/-- The tensor of a fixed object descends to the homotopy category of spaces. -/
def homotopyFunctor [C.Quasicategory] (hC : HasSmallColimits C) (x : C _⦋0⦌) :
    KanHomotopyCategory.{u} ⥤ C.HomotopyCategory :=
  Localization.lift (ofSmallColimitsFunctor hC x)
    (fun _ _ k hk ↦ isIso_map_of_weakEquivalence _ _ k hk) toKanHomotopyCategory

/-- The localized tensor functor recovers the actual constant-colimit
functor on simplicial indexing shapes. -/
def homotopyFunctorFactors [C.Quasicategory] (hC : HasSmallColimits C) (x : C _⦋0⦌) :
    toKanHomotopyCategory ⋙ homotopyFunctor hC x ≅ ofSmallColimitsFunctor hC x :=
  Localization.fac _ _ _

section SmallShapes

variable {C : SSet.{max u v}}

/-- Choose the literal constant colimit on the ambient lift of a small shape. -/
abbrev ofLiftedShape (hC : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C)
    (x : C _⦋0⦌) (K : SSet.{u}) :
    SpaceTensor C x ((SSet.uliftFunctor.{v, u}).obj K) :=
  letI : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{v, u}).obj K) := IndAmbient.small_lift K
  ofAdmitsSmallColimits hC x _

set_option backward.isDefEq.respectTransparency false in
/-- The actual apex maps on the ambient lifts of the small indexing shapes. -/
def smallShapeFunctor (hC : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C)
    (x : C _⦋0⦌) : SSet.{u} ⥤ C.HomotopyCategory where
  obj K := SSet.HomotopyCategory.mk (ofLiftedShape hC x K).apex
  map k := (ofLiftedShape hC x _).map (ofLiftedShape hC x _) (SSet.uliftFunctor.{v, u}.map k)
  map_id K := by rw [(SSet.uliftFunctor.{v, u}).map_id, map_id]
  map_comp i j := by rw [(SSet.uliftFunctor.{v, u}).map_comp, map_comp]

/-- The small-shape functor computes on the original apex map along the lifted shape map. -/
theorem smallShapeFunctor_map (hC : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C)
    (x : C _⦋0⦌) {A K : SSet.{u}} (k : A ⟶ K) :
    HEq ((smallShapeFunctor hC x).map k)
      ((ofLiftedShape hC x A).map (ofLiftedShape hC x K) (SSet.uliftFunctor.{v, u}.map k)) := by
  rfl

/-- The chosen tensor descends at the universe of small shapes. -/
def smallShapeHomotopyFunctor [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C) (x : C _⦋0⦌) :
    KanHomotopyCategory.{u} ⥤ C.HomotopyCategory :=
  Localization.lift (smallShapeFunctor hC x)
    (fun _ _ k hk ↦ isIso_map_of_weakEquivalence _ _ _
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, v} k).2 hk))
    toKanHomotopyCategory

/-- Factorization recovers the small-shape action on the chosen ambient cones. -/
def smallShapeHomotopyFunctorFactors [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C) (x : C _⦋0⦌) :
    toKanHomotopyCategory ⋙ smallShapeHomotopyFunctor hC x ≅ smallShapeFunctor hC x :=
  Localization.fac _ _ _

end SmallShapes

end SpaceTensor

end

end HigherToposTheory
