module

public import HigherToposTheory.Chapter1.ReedySimplexCategory
public import HigherToposTheory.Chapter1.ReedySieveColimitComparison
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The standard cosimplicial simplex as a Reedy cofibrant replacement

The opening assertion of HTT Example A.2.9.29 identifies the covariant standard simplex
as a Reedy cofibrant replacement of the constant point in the Kan–Quillen setting.
The actual direct latching colimit is the boundary. In each simplicial degree, a boundary
simplex has a canonical presentation through its image in the simplex category. This image
presentation maps to every presentation of that simplex through a proper face.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open ReedyCategory

/-- The direct latching indices for the covariant standard simplex in degree `n`. -/
abbrev simplexLatchingIndex (n : ℕ) :=
  (simplexReedyCategory.latchingObjects ⦋n⦌).FullSubcategory

/-- The actual restricted standard simplex diagram used to form the latching object. -/
abbrev simplexLatchingDiagram (n : ℕ) : simplexLatchingIndex n ⥤ SSet.{u} :=
  rightSieveDiagram stdSimplex (simplexReedyCategory.latchingObjects ⦋n⦌)

/-- A proper injection into `[n]` is an object of the direct latching index. -/
abbrev simplexLatchingFace {n : ℕ} {a : SimplexCategory} (f : a ⟶ ⦋n⦌)
    [Mono f] (ha : a ≠ ⦋n⦌) : simplexLatchingIndex n :=
  ⟨Over.mk ⟨f, (simplexReedyCategory_right_iff f).mpr
    (SimplexCategory.mono_iff_injective.mp inferInstance)⟩, ha⟩

private instance face_mono {n : ℕ} (a : simplexLatchingIndex n) : Mono a.obj.hom.hom :=
  SimplexCategory.mono_iff_injective.mpr
    ((simplexReedyCategory_right_iff _).mp a.obj.hom.property)

private theorem face_not_surjective {n : ℕ} (a : simplexLatchingIndex n) :
    ¬Function.Surjective a.obj.hom.hom.toOrderHom := by
  intro h
  let : Epi a.obj.hom.hom := SimplexCategory.epi_iff_surjective.mpr h
  have hlt := SimplexCategory.len_lt_of_mono a.obj.hom.hom (Ne.symm a.property)
  have hle := SimplexCategory.len_le_of_epi a.obj.hom.hom
  exact (not_le_of_gt hlt) hle

private noncomputable abbrev imageFace {n : ℕ} {m : SimplexCategory} (f : m ⟶ ⦋n⦌)
    (hf : ¬Function.Surjective f.toOrderHom) : simplexLatchingIndex n :=
  simplexLatchingFace (image.ι f) fun h ↦ hf <| SimplexCategory.epi_iff_surjective.mp <| by
    have : IsIso (image.ι f) := (SimplexCategory.isIso_iff_of_mono _).mpr (congrArg _ h)
    rw [← image.fac f]
    infer_instance

private noncomputable def imageFaceHom {n : ℕ} {m : SimplexCategory} (f : m ⟶ ⦋n⦌)
    (hf : ¬Function.Surjective f.toOrderHom) (a : simplexLatchingIndex n)
    (g : m ⟶ a.obj.left.obj) (hg : g ≫ a.obj.hom.hom = f) : imageFace f hf ⟶ a := by
  let factor : MonoFactorisation f := ⟨_, a.obj.hom.hom, g, hg⟩
  let lift := image.lift factor
  have hmono : Mono lift := mono_of_mono_fac (image.lift_fac factor)
  refine ⟨Over.homMk ⟨lift, (simplexReedyCategory_right_iff _).mpr
    (SimplexCategory.mono_iff_injective.mp hmono)⟩ ?_⟩
  exact WideSubcategory.hom_ext _ (image.lift_fac factor)

private noncomputable def leg {n : ℕ} {m : SimplexCategoryᵒᵖ} (a : simplexLatchingIndex n)
    (g : m.unop ⟶ a.obj.left.obj) : (colimit (simplexLatchingDiagram.{u} n)).obj m :=
  (colimit.ι (simplexLatchingDiagram.{u} n) a).app m (stdSimplex.objEquiv.symm g)

private theorem latchingMap_leg {n : ℕ} {m : SimplexCategoryᵒᵖ} (a : simplexLatchingIndex n)
    (g : m.unop ⟶ a.obj.left.obj) :
    (latchingMap stdSimplex.{u} simplexReedyCategory ⦋n⦌).app m (leg.{u} a g) =
      stdSimplex.objEquiv.symm (g ≫ a.obj.hom.hom) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (latchingMap_ι stdSimplex.{u} simplexReedyCategory ⦋n⦌ a) m) _

private theorem exists_leg {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (x : (colimit (simplexLatchingDiagram.{u} n)).obj m) :
    ∃ (a : simplexLatchingIndex n) (g : m.unop ⟶ a.obj.left.obj), leg.{u} a g = x := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj m
  obtain ⟨a, y, hy⟩ :=
    Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ev (colimit.isColimit (simplexLatchingDiagram.{u} n))) x
  change (colimit.ι (simplexLatchingDiagram.{u} n) a).app m y = x at hy
  refine ⟨a, stdSimplex.objEquiv.{u} y, ?_⟩
  change (colimit.ι (simplexLatchingDiagram.{u} n) a).app m
    (stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv.{u} y)) = x
  rw [Equiv.symm_apply_apply]
  exact hy

private theorem image_leg {n : ℕ} {m : SimplexCategoryᵒᵖ} (a : simplexLatchingIndex n)
    (g : m.unop ⟶ a.obj.left.obj) (f : m.unop ⟶ ⦋n⦌)
    (hf : ¬Function.Surjective f.toOrderHom) (hg : g ≫ a.obj.hom.hom = f) :
    leg.{u} (imageFace f hf) (factorThruImage f) = leg.{u} a g := by
  let h := imageFaceHom f hf a g hg
  have key : factorThruImage f ≫ h.hom.left.hom = g := by
    apply (cancel_mono a.obj.hom.hom).mp
    change (factorThruImage f ≫ image.lift (⟨_, a.obj.hom.hom, g, hg⟩ :
      MonoFactorisation f)) ≫ a.obj.hom.hom = g ≫ a.obj.hom.hom
    rw [Category.assoc, image.lift_fac, image.fac, hg]
  have eq := ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.w (simplexLatchingDiagram.{u} n) h) m)
    (stdSimplex.objEquiv.symm (factorThruImage f))
  change leg.{u} a (factorThruImage f ≫ h.hom.left.hom) = leg.{u} (imageFace f hf) (factorThruImage f) at eq
  rw [key] at eq
  exact eq.symm

private theorem latchingMap_range_le (n : ℕ) :
    Subfunctor.range (latchingMap stdSimplex.{u} simplexReedyCategory ⦋n⦌) ≤ boundary n := by
  rintro m _ ⟨x, rfl⟩
  obtain ⟨a, g, rfl⟩ := exists_leg x
  rw [latchingMap_leg]
  change ¬Function.Surjective (g ≫ a.obj.hom.hom).toOrderHom
  exact fun h ↦ face_not_surjective a (Function.Surjective.of_comp h)

private noncomputable def latchingToBoundary (n : ℕ) :
    colimit (simplexLatchingDiagram.{u} n) ⟶ (boundary n).toSSet :=
  Subfunctor.lift _ (latchingMap_range_le n)

private theorem latchingToBoundary_bijective (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((latchingToBoundary.{u} n).app m) := by
  constructor
  · intro x y eq
    obtain ⟨a, g, rfl⟩ := exists_leg x
    obtain ⟨b, k, rfl⟩ := exists_leg y
    have same := congrArg Subtype.val eq
    change (latchingMap stdSimplex.{u} simplexReedyCategory ⦋n⦌).app m (leg.{u} a g) =
      (latchingMap stdSimplex.{u} simplexReedyCategory ⦋n⦌).app m (leg.{u} b k) at same
    rw [latchingMap_leg, latchingMap_leg] at same
    have hk := stdSimplex.objEquiv.symm.injective same
    let f := g ≫ a.obj.hom.hom
    have hf : ¬Function.Surjective f.toOrderHom :=
      fun h ↦ face_not_surjective a (Function.Surjective.of_comp h)
    exact (image_leg.{u} a g f hf rfl).symm.trans (image_leg.{u} b k f hf hk.symm)
  · intro x
    let f := stdSimplex.objEquiv x.val
    have hf : ¬Function.Surjective f.toOrderHom := x.property
    refine ⟨leg.{u} (imageFace f hf) (factorThruImage f), Subtype.ext ?_⟩
    change (latchingMap stdSimplex.{u} simplexReedyCategory ⦋n⦌).app m
      (leg.{u} (imageFace f hf) (factorThruImage f)) = x.val
    calc
      _ = stdSimplex.objEquiv.symm (factorThruImage f ≫ image.ι f) :=
        latchingMap_leg (imageFace f hf) (factorThruImage f)
      _ = x.val := by rw [image.fac]; exact stdSimplex.objEquiv.symm_apply_apply x.val

/-- The actual latching colimit of the covariant simplex is its standard boundary. -/
noncomputable def simplexLatchingIsoBoundary (n : ℕ) :
    colimit (simplexLatchingDiagram.{u} n) ≅ (boundary n).toSSet := by
  haveI (m : SimplexCategoryᵒᵖ) : IsIso ((latchingToBoundary.{u} n).app m) :=
    (isIso_iff_bijective _).mpr (latchingToBoundary_bijective n m)
  haveI := NatIso.isIso_of_isIso_app (latchingToBoundary.{u} n)
  exact asIso (latchingToBoundary n)

/-- Under the comparison, the native map into the simplex is the literal boundary inclusion. -/
@[reassoc]
theorem simplexLatchingIsoBoundary_hom_ι (n : ℕ) :
    (simplexLatchingIsoBoundary n).hom ≫ (boundary.{u} n).ι =
      latchingMap stdSimplex.{u} simplexReedyCategory ⦋n⦌ := by
  unfold simplexLatchingIsoBoundary
  rfl

/-- The original colimit legs become the original proper face maps after inclusion. -/
@[reassoc]
theorem simplexLatchingIsoBoundary_leg_ι (n : ℕ) (a : simplexLatchingIndex n) :
    colimit.ι (simplexLatchingDiagram.{u} n) a ≫ (simplexLatchingIsoBoundary n).hom ≫
      (boundary n).ι = stdSimplex.map a.obj.hom.hom := by
  rw [simplexLatchingIsoBoundary_hom_ι, latchingMap_ι]

private noncomputable def initialLatching (n : ℕ) :
    IsInitial (colimit (rightSieveDiagram (⊥_ (SimplexCategory ⥤ SSet.{u}))
      (simplexReedyCategory.latchingObjects ⦋n⦌))) := by
  let restrict := (Functor.whiskeringLeft _ _ SSet.{u}).obj
    ((simplexReedyCategory.latchingObjects ⦋n⦌).ι ⋙ simplexReedyCategory.rightSliceDomain ⦋n⦌)
  exact ((initialIsInitial.isInitialObj restrict).isInitialObj colim)

private theorem initialLatchingMap_isIso (n : ℕ) :
    IsIso (latchingMap (⊥_ (SimplexCategory ⥤ SSet.{u})) simplexReedyCategory ⦋n⦌) := by
  let h₁ := initialLatching.{u} n
  let h₂ := initialIsInitial.isInitialObj ((evaluation SimplexCategory SSet.{u}).obj ⦋n⦌)
  have eq : latchingMap (⊥_ (SimplexCategory ⥤ SSet.{u})) simplexReedyCategory ⦋n⦌ =
      (h₁.uniqueUpToIso h₂).hom := h₁.hom_ext _ _
  rw [eq]
  infer_instance

/-- The actual relative latching pushout from the initial diagram also has the boundary
as its source. Its second leg identifies it with the latching colimit. -/
noncomputable def simplexRelativeLatchingIsoBoundary (n : ℕ) :
    pushout (latchingMap (⊥_ (SimplexCategory ⥤ SSet.{u})) simplexReedyCategory ⦋n⦌)
      (rightSieveColimitMap (initial.to stdSimplex.{u})
        (simplexReedyCategory.latchingObjects ⦋n⦌)) ≅ (boundary n).toSSet := by
  let : IsIso (latchingMap (⊥_ (SimplexCategory ⥤ SSet.{u})) simplexReedyCategory ⦋n⦌) :=
    initialLatchingMap_isIso n
  let : IsIso (pushout.inr
      (latchingMap (⊥_ (SimplexCategory ⥤ SSet.{u})) simplexReedyCategory ⦋n⦌)
      (rightSieveColimitMap (initial.to stdSimplex.{u})
        (simplexReedyCategory.latchingObjects ⦋n⦌))) :=
    (IsPushout.of_hasPushout _ _).isIso_inr_of_isIso
  exact (asIso (pushout.inr _ _)).symm ≪≫ simplexLatchingIsoBoundary n

/-- The relative map from the initial diagram also identifies with the literal inclusion. -/
@[reassoc]
theorem simplexRelativeLatchingIsoBoundary_hom_ι (n : ℕ) :
    (simplexRelativeLatchingIsoBoundary n).hom ≫ (boundary.{u} n).ι =
      relativeLatchingMap (initial.to stdSimplex.{u}) simplexReedyCategory ⦋n⦌ := by
  unfold simplexRelativeLatchingIsoBoundary
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    simplexLatchingIsoBoundary_hom_ι]
  symm
  rw [Iso.eq_inv_comp]
  exact pushout.inr_desc
    ((initial.to stdSimplex.{u}).app ⦋n⦌) (latchingMap stdSimplex.{u} simplexReedyCategory ⦋n⦌)
    (latchingSquare (initial.to stdSimplex.{u}) simplexReedyCategory ⦋n⦌)

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

/-- The original relative latching maps from the initial diagram are Kan–Quillen cofibrations. -/
theorem stdSimplex_relativeLatching_cofibration (n : ℕ) :
    letI := kanQuillenModelCategory.{u}
    Cofibration (relativeLatchingMap (initial.to stdSimplex.{u}) simplexReedyCategory ⦋n⦌) := by
  let := kanQuillenModelCategory.{u}
  apply (SSet.modelCategoryQuillen.cofibration_iff _).mpr
  rw [← simplexRelativeLatchingIsoBoundary_hom_ι]
  infer_instance

/-- The terminal diagram used by the standard cosimplicial simplex replacement. -/
abbrev simplexTerminalDiagram : SimplexCategory ⥤ SSet.{u} :=
  (Functor.const SimplexCategory).obj Δ[0]

/-- The constant standard zero-simplex is terminal in the actual diagram category. -/
noncomputable def simplexTerminalDiagramIsTerminal :
    IsTerminal simplexTerminalDiagram.{u} :=
  Functor.isTerminalConst _ stdSimplex.isTerminalObj₀

/-- The actual natural map from the covariant simplex to the constant point. -/
noncomputable def simplexTerminalAugmentation : stdSimplex.{u} ⟶ simplexTerminalDiagram.{u} :=
  simplexTerminalDiagramIsTerminal.from _

/-- Each component is the original map to the terminal standard simplex. -/
@[simp]
theorem simplexTerminalAugmentation_app (n : SimplexCategory) :
    simplexTerminalAugmentation.{u}.app n = stdSimplex.isTerminalObj₀.from (stdSimplex.obj n) := by
  unfold simplexTerminalAugmentation simplexTerminalDiagramIsTerminal
  exact Functor.isTerminalConst_from_app _ _ _ _

/-- The standard cosimplicial simplex has a pointwise Kan–Quillen weak equivalence to the point. -/
theorem stdSimplex_terminalAugmentation_weakEquivalence :
    letI := kanQuillenModelCategory.{u}
    diagramWeakEquivalences SimplexCategory SSet.{u} simplexTerminalAugmentation.{u} := by
  let := kanQuillenModelCategory.{u}
  intro n
  exact simplicialGeometricWeakEquivalences_stdSimplex (simplexTerminalAugmentation.app n)

/-- The replacement assertion of HTT A.2.9.29, expressed by its original relative latching
cofibrations and the pointwise weak equivalence to the terminal diagram. -/
theorem stdSimplex_reedyCofibrantReplacement :
    letI := kanQuillenModelCategory.{u}
    (∀ n : ℕ, Cofibration
      (relativeLatchingMap (initial.to stdSimplex.{u}) simplexReedyCategory ⦋n⦌)) ∧
      diagramWeakEquivalences SimplexCategory SSet.{u} simplexTerminalAugmentation.{u} :=
  ⟨stdSimplex_relativeLatching_cofibration, stdSimplex_terminalAugmentation_weakEquivalence⟩

end HigherToposTheory
