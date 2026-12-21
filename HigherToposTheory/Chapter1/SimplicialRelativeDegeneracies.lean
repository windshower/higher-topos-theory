module

public import HigherToposTheory.Chapter1.ReedyOpposite
public import HigherToposTheory.Chapter1.ReedySimplexCategory
public import HigherToposTheory.Chapter1.ReedySieveColimitComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The simplicial latching object and degenerate simplices

[HTT Example A.2.9.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=854)
identifies the native Reedy latching map with the inclusion of degenerate
simplices and detects monomorphisms by the original relative latching maps.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace SimplicialRelativeDegeneracies

variable {X Y : SSet.{u}}

/-- The map induced by a simplicial map on the subtypes of degenerate simplices. -/
@[expose] def mapDegenerate (f : X ⟶ Y) (n : ℕ) : (X.degenerate n : Type u) ⟶ Y.degenerate n :=
  ↾fun x ↦ ⟨f.app _ x.val, SSet.degenerate_app_apply x.property f⟩

/-- The inclusion of degenerate simplices into all simplices of degree `n`. -/
@[expose] def degenerateInclusion (X : SSet.{u}) (n : ℕ) :
    (X.degenerate n : Type u) ⟶ X _⦋n⦌ :=
  ↾Subtype.val

theorem degenerateSquare (f : X ⟶ Y) (n : ℕ) :
    mapDegenerate f n ≫ degenerateInclusion Y n =
      degenerateInclusion X n ≫ f.app (op ⦋n⦌) := rfl

/-- The canonical map from the relative pushout of degenerate simplices. -/
noncomputable def relativeMap (f : X ⟶ Y) (n : ℕ) :
    pushout (mapDegenerate f n) (degenerateInclusion X n) ⟶ Y _⦋n⦌ :=
  pushout.desc (degenerateInclusion Y n) (f.app (op ⦋n⦌)) (degenerateSquare f n)

@[reassoc (attr := simp)]
theorem inl_relativeMap (f : X ⟶ Y) (n : ℕ) :
    pushout.inl (mapDegenerate f n) (degenerateInclusion X n) ≫ relativeMap f n =
      degenerateInclusion Y n :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_relativeMap (f : X ⟶ Y) (n : ℕ) :
    pushout.inr (mapDegenerate f n) (degenerateInclusion X n) ≫ relativeMap f n =
      f.app (op ⦋n⦌) :=
  pushout.inr_desc _ _ _

/-- A simplicial monomorphism pulls back the subset of degenerate simplices. -/
theorem isPullback_degenerate (f : X ⟶ Y) [Mono f] (n : ℕ) :
    IsPullback (mapDegenerate f n) (degenerateInclusion X n)
      (degenerateInclusion Y n) (f.app (op ⦋n⦌)) := by
  refine (Types.isPullback_iff _ _ _ _).2
    ⟨degenerateSquare f n, fun _ _ h ↦ Subtype.ext h.2, ?_⟩
  intro y x h
  have hx : x ∈ X.degenerate n :=
    (SSet.degenerate_iff_of_mono f x).1 (h ▸ y.property)
  exact ⟨⟨x, hx⟩, Subtype.ext h.symm, rfl⟩

private theorem relativeMap_injective_of_mono (f : X ⟶ Y) [Mono f] (n : ℕ) :
    Function.Injective (relativeMap f n) := by
  have : Mono (degenerateInclusion Y n) :=
    (mono_iff_injective _).2 Subtype.val_injective
  -- The pullback supplies the common degenerate source for mixed representatives.
  exact (mono_iff_injective _).1
    (Types.mono_of_isPushout_of_isPullback (IsPushout.of_hasPushout _ _)
      (isPullback_degenerate f n) (inl_relativeMap f n) (inr_relativeMap f n)
      (fun _ _ _ _ h ↦ (mono_iff_injective (f.app (op ⦋n⦌))).1 inferInstance h))

-- Restricting a degenerate image along a section recovers its lower-dimensional
-- simplex. Injectivity in the current degree then recovers the original simplex.
private theorem degenerate_of_app_mem (f : X ⟶ Y) {n : ℕ}
    (hf : Function.Injective (f.app (op ⦋n⦌))) {x : X _⦋n⦌}
    (hx : f.app _ x ∈ Y.degenerate n) : x ∈ X.degenerate n := by
  obtain ⟨m, hm, a, ha, y, hy⟩ := (Y.mem_degenerate_iff _).1 hx
  obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi a
  have hs : f.app _ (X.map s.section_.op x) = y := by
    rw [NatTrans.naturality_apply, ← hy, ← comp_apply, ← Functor.map_comp, ← op_comp,
      s.id, op_id]
    simp
  refine ⟨m, hm, a, X.map s.section_.op x, hf ?_⟩
  rw [NatTrans.naturality_apply, hs, hy]

private theorem exists_lower_nonDegenerate {n : ℕ} (x : X.degenerate n) :
    ∃ (m : ℕ) (_ : m < n) (a : ⦋n⦌ ⟶ ⦋m⦌) (_ : Epi a)
      (z : X.nonDegenerate m), x.val = X.map a.op z.val := by
  obtain ⟨k, hk, a, ha, y, hy⟩ := (X.mem_degenerate_iff x.val).1 x.property
  obtain ⟨m, b, hb, z, rfl⟩ := X.exists_nonDegenerate y
  exact ⟨m, (SimplexCategory.len_le_of_epi b).trans_lt hk, a ≫ b, inferInstance, z,
    by rw [op_comp, Functor.map_comp, comp_apply, hy]⟩

private theorem mapDegenerate_injective_of_lower (f : X ⟶ Y) (n : ℕ)
    (hf : ∀ m < n, Function.Injective (f.app (op ⦋m⦌))) :
    Function.Injective (mapDegenerate f n) := by
  intro x₁ x₂ h
  obtain ⟨m₁, hm₁, a₁, ha₁, z₁, hz₁⟩ := exists_lower_nonDegenerate x₁
  obtain ⟨m₂, hm₂, a₂, ha₂, z₂, hz₂⟩ := exists_lower_nonDegenerate x₂
  have hnonDeg {m : ℕ} (hm : m < n) (z : X.nonDegenerate m) :
      f.app _ z.val ∈ Y.nonDegenerate m :=
    fun hdeg ↦ z.property (degenerate_of_app_mem f (hf m hm) hdeg)
  let w₁ : Y.nonDegenerate m₁ := ⟨f.app _ z₁.val, hnonDeg hm₁ z₁⟩
  let w₂ : Y.nonDegenerate m₂ := ⟨f.app _ z₂.val, hnonDeg hm₂ z₂⟩
  have h₁ : f.app _ x₁.val = Y.map a₁.op w₁.val := by
    rw [hz₁, NatTrans.naturality_apply]
  have h₂ : f.app _ x₁.val = Y.map a₂.op w₂.val := by
    rw [show f.app _ x₁.val = f.app _ x₂.val from congrArg Subtype.val h,
      hz₂, NatTrans.naturality_apply]
  obtain rfl := Y.unique_nonDegenerate_dim _ a₁ w₁ h₁ a₂ w₂ h₂
  have ha : a₁ = a₂ := Y.unique_nonDegenerate_map _ a₁ w₁ h₁ a₂ w₂ h₂
  have hz : z₁.val = z₂.val :=
    hf _ hm₁ (congrArg Subtype.val (Y.unique_nonDegenerate_simplex _ a₁ w₁ h₁ a₂ w₂ h₂))
  exact Subtype.ext (by rw [hz₁, hz₂, ha, hz])

/-- A simplicial map is mono exactly when the relative Type pushout map is
injective in every degree. -/
theorem mono_iff_relativeMap_injective (f : X ⟶ Y) :
    Mono f ↔ ∀ n : ℕ, Function.Injective (relativeMap f n) := by
  constructor
  · intro hf n
    exact relativeMap_injective_of_mono f n
  · intro hf
    rw [NatTrans.mono_iff_mono_app]
    suffices H : ∀ n : ℕ, Function.Injective (f.app (op ⦋n⦌)) by
      intro j
      change Mono (f.app (op j.unop))
      induction j.unop using SimplexCategory.rec with | _ n
      exact (mono_iff_injective _).2 (H n)
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      -- Lower-degree injectivity prevents the pushout from identifying source simplices.
      have : Mono (mapDegenerate f n) :=
        (mono_iff_injective _).2 (mapDegenerate_injective_of_lower f n ih)
      have hi := (mono_iff_injective
        (pushout.inr (mapDegenerate f n) (degenerateInclusion X n))).1 inferInstance
      intro x y h
      apply hi (hf n ?_)
      simpa only [← comp_apply, inr_relativeMap] using h

/-- The original Reedy latching index at `[n]` in the opposite simplex category. -/
abbrev LatchingIndex (n : ℕ) :=
  (simplexReedyCategory.op.latchingObjects (op ⦋n⦌)).FullSubcategory

/-- The native latching diagram on the given simplicial set. -/
abbrev latchingDiagram (X : SSet.{u}) (n : ℕ) : LatchingIndex n ⥤ Type u :=
  ReedyCategory.rightSieveDiagram X (simplexReedyCategory.op.latchingObjects (op ⦋n⦌))

private theorem epi_of_right {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (h : simplexReedyCategory.op.right f) : Epi f.unop :=
  SimplexCategory.epi_iff_surjective.mpr ((simplexReedyCategory_left_iff f.unop).mp h)

private theorem right_of_epi {a b : SimplexCategory} (f : a ⟶ b) [Epi f] :
    simplexReedyCategory.op.right f.op :=
  (simplexReedyCategory_left_iff f).mpr (SimplexCategory.epi_iff_surjective.mp inferInstance)

/-- A strict simplex surjection represents the corresponding original latching object. -/
@[expose]
def degeneracyIndex {m n : ℕ} (h : m < n) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] : LatchingIndex n :=
  ⟨Over.mk ⟨f.op, (simplexReedyCategory_left_iff f).mpr
    (SimplexCategory.epi_iff_surjective.mp inferInstance)⟩, fun e ↦
    (Nat.ne_of_lt h) (congrArg (fun a : SimplexCategoryᵒᵖ ↦ a.unop.len) e)⟩

private theorem index_dim_lt {n : ℕ} (a : LatchingIndex n) : a.obj.left.obj.unop.len < n := by
  have := epi_of_right a.obj.hom.hom a.obj.hom.property
  apply lt_of_le_of_ne (SimplexCategory.len_le_of_epi a.obj.hom.hom.unop)
  intro h
  exact a.property (congrArg (fun k : ℕ ↦ op ⦋k⦌) h)

private abbrev indexEpi {n : ℕ} (a : LatchingIndex n) : ⦋n⦌ ⟶ ⦋a.obj.left.obj.unop.len⦌ :=
  a.obj.hom.hom.unop

private theorem index_value_degenerate (X : SSet.{u}) {n : ℕ} (a : LatchingIndex n)
    (x : (latchingDiagram X n).obj a) : X.map a.obj.hom.hom x ∈ X.degenerate n := by
  have := epi_of_right a.obj.hom.hom a.obj.hom.property
  exact (X.mem_degenerate_iff _).2 ⟨_, index_dim_lt a, indexEpi a, inferInstance, x, rfl⟩

private def degeneracyCocone (X : SSet.{u}) (n : ℕ) : Cocone (latchingDiagram X n) where
  pt := X.degenerate n
  ι :=
    { app := fun a ↦ ↾fun x ↦ ⟨X.map a.obj.hom.hom x, index_value_degenerate X a x⟩
      naturality := fun a b g ↦ by
        ext x
        apply Subtype.ext
        change X.map b.obj.hom.hom (X.map g.hom.left.hom x) = X.map a.obj.hom.hom x
        have h := congrArg (fun f ↦ X.map f.hom x) (Over.w g.hom)
        erw [WideSubcategory.comp_def, Functor.map_comp, comp_apply] at h
        exact h }

private noncomputable def toDegenerate (X : SSet.{u}) (n : ℕ) :
    colimit (latchingDiagram X n) ⟶ X.degenerate n :=
  colimit.desc _ (degeneracyCocone X n)

private theorem toDegenerate_ι (X : SSet.{u}) {n : ℕ} (a : LatchingIndex n)
    (x : (latchingDiagram X n).obj a) :
    (toDegenerate X n (colimit.ι (latchingDiagram X n) a x)).val = X.map a.obj.hom.hom x :=
  congrArg (fun g : (latchingDiagram X n).obj a ⟶ X.degenerate n ↦ (g x).val)
    (colimit.ι_desc (degeneracyCocone X n) a)

private theorem toDegenerate_surjective (X : SSet.{u}) (n : ℕ) :
    Function.Surjective (toDegenerate X n) := by
  intro y
  obtain ⟨m, hm, f, hf, x, hx⟩ := (X.mem_degenerate_iff y.val).1 y.property
  refine ⟨colimit.ι (latchingDiagram X n) (degeneracyIndex hm f) x, Subtype.ext ?_⟩
  exact (toDegenerate_ι X (degeneracyIndex hm f) x).trans hx

private def refineIndex {n m : ℕ} (a : LatchingIndex n) (h : m < n)
    (b : ⦋a.obj.left.obj.unop.len⦌ ⟶ ⦋m⦌) [Epi b]
    [Epi (indexEpi a)] : degeneracyIndex h (indexEpi a ≫ b) ⟶ a :=
  ObjectProperty.homMk (Over.homMk ⟨b.op, right_of_epi b⟩ (by
    apply WideSubcategory.hom_ext
    rfl))

-- Factoring a representative through a smaller nondegenerate simplex gives
-- an actual arrow in the right slice and hence the same colimit point.
private theorem exists_nonDegenerate_representative (X : SSet.{u}) {n : ℕ}
    (a : LatchingIndex n) (x : (latchingDiagram X n).obj a) :
    ∃ (m : ℕ) (h : m < n) (f : ⦋n⦌ ⟶ ⦋m⦌) (hf : Epi f) (z : X.nonDegenerate m),
      colimit.ι (latchingDiagram X n) a x =
        colimit.ι (latchingDiagram X n) (@degeneracyIndex m n h f hf) z.val := by
  have : Epi (indexEpi a) := epi_of_right a.obj.hom.hom a.obj.hom.property
  obtain ⟨m, b, hb, z, hx⟩ := X.exists_nonDegenerate
    (n := a.obj.left.obj.unop.len) x
  have hm := (SimplexCategory.len_le_of_epi b).trans_lt (index_dim_lt a)
  refine ⟨m, hm, indexEpi a ≫ b, inferInstance, z, ?_⟩
  let g := refineIndex a hm b
  have h := congrArg (fun t ↦ t z.val) (colimit.w (latchingDiagram X n) g)
  change colimit.ι (latchingDiagram X n) a (X.map b.op z.val) = _ at h
  exact (congrArg (colimit.ι (latchingDiagram X n) a) hx).trans h

private theorem toDegenerate_injective (X : SSet.{u}) (n : ℕ) :
    Function.Injective (toDegenerate X n) := by
  intro s t h
  obtain ⟨a, x, rfl⟩ := Types.jointly_surjective' s
  obtain ⟨b, y, rfl⟩ := Types.jointly_surjective' t
  obtain ⟨m, hm, f, hf, z, hz⟩ := exists_nonDegenerate_representative X a x
  obtain ⟨k, hk, g, hg, w, hw⟩ := exists_nonDegenerate_representative X b y
  rw [hz, hw] at h ⊢
  have e : X.map f.op z.val = X.map g.op w.val := by
    exact (toDegenerate_ι X (degeneracyIndex hm f) z.val).symm.trans
      ((congrArg Subtype.val h).trans (toDegenerate_ι X (degeneracyIndex hk g) w.val))
  obtain rfl := X.unique_nonDegenerate_dim _ f z rfl g w e
  obtain rfl : f = g := X.unique_nonDegenerate_map _ f z rfl g w e
  obtain rfl : z = w := X.unique_nonDegenerate_simplex _ f z rfl f w e
  rfl

/-- HTT A.2.9.8. The actual Reedy latching object of a simplicial set is
canonically isomorphic to its subtype of degenerate simplices. -/
noncomputable def latchingIsoDegenerate (X : SSet.{u}) (n : ℕ) :
    colimit (latchingDiagram X n) ≅ (X.degenerate n : Type u) := by
  let : IsIso (toDegenerate X n) := (isIso_iff_bijective _).2
    ⟨toDegenerate_injective X n, toDegenerate_surjective X n⟩
  exact asIso (toDegenerate X n)

/-- On each original colimit injection the isomorphism applies the given
surjection in the simplicial set. -/
theorem latchingIsoDegenerate_ι (X : SSet.{u}) {n : ℕ} (a : LatchingIndex n)
    (x : (latchingDiagram X n).obj a) :
    ((latchingIsoDegenerate X n).hom (colimit.ι (latchingDiagram X n) a x)).val =
      X.map a.obj.hom.hom x :=
  toDegenerate_ι X a x

/-- The original latching map factors through the inclusion of degenerate simplices. -/
@[reassoc (attr := simp)]
theorem latchingIsoDegenerate_hom_comp (X : SSet.{u}) (n : ℕ) :
    (latchingIsoDegenerate X n).hom ≫ degenerateInclusion X n =
      ReedyCategory.latchingMap X simplexReedyCategory.op (op ⦋n⦌) := by
  apply colimit.hom_ext
  intro a
  rw [ReedyCategory.latchingMap_ι]
  ext x
  exact latchingIsoDegenerate_ι X a x

/-- The native Reedy latching map of every simplicial set is mono. -/
theorem mono_latchingMap (X : SSet.{u}) (n : ℕ) :
    Mono (ReedyCategory.latchingMap X simplexReedyCategory.op (op ⦋n⦌)) := by
  rw [← latchingIsoDegenerate_hom_comp]
  let : Mono (degenerateInclusion X n) := (mono_iff_injective _).mpr Subtype.val_injective
  infer_instance

/-- Naturality for the actual map on native latching colimits. -/
@[reassoc]
theorem latchingIsoDegenerate_natural (f : X ⟶ Y) (n : ℕ) :
    ReedyCategory.rightSieveColimitMap f (simplexReedyCategory.op.latchingObjects (op ⦋n⦌)) ≫
        (latchingIsoDegenerate Y n).hom = (latchingIsoDegenerate X n).hom ≫ mapDegenerate f n := by
  have : Mono (degenerateInclusion Y n) := (mono_iff_injective _).mpr Subtype.val_injective
  apply (cancel_mono (degenerateInclusion Y n)).mp
  rw [Category.assoc, latchingIsoDegenerate_hom_comp, Category.assoc, degenerateSquare,
    latchingIsoDegenerate_hom_comp_assoc, ReedyCategory.latchingSquare]

/-- The original relative latching pushout identifies with the relative
pushout of degenerate simplices, including both original inclusions. -/
noncomputable def relativeLatchingIsoDegenerate (f : X ⟶ Y) (n : ℕ) :
    pushout (ReedyCategory.latchingMap X simplexReedyCategory.op (op ⦋n⦌))
        (ReedyCategory.rightSieveColimitMap f (simplexReedyCategory.op.latchingObjects (op ⦋n⦌))) ≅
      pushout (mapDegenerate f n) (degenerateInclusion X n) :=
  asIso (pushout.map _ _ (degenerateInclusion X n) (mapDegenerate f n) (𝟙 _)
    (latchingIsoDegenerate Y n).hom (latchingIsoDegenerate X n).hom
    (by rw [Category.comp_id, latchingIsoDegenerate_hom_comp])
    (latchingIsoDegenerate_natural f n)) ≪≫ pushoutSymmetry _ _

/-- The actual map out of the native relative latching pushout is the
explicit degreewise map out of the pushout of degenerate simplices. -/
@[reassoc]
theorem relativeLatchingIsoDegenerate_hom_comp (f : X ⟶ Y) (n : ℕ) :
    (relativeLatchingIsoDegenerate f n).hom ≫ relativeMap f n =
      ReedyCategory.relativeLatchingMap f simplexReedyCategory.op (op ⦋n⦌) := by
  apply pushout.hom_ext
  · simp [relativeLatchingIsoDegenerate, ReedyCategory.relativeLatchingMap]
  · simp [relativeLatchingIsoDegenerate, ReedyCategory.relativeLatchingMap]

/-- HTT A.2.9.8. A simplicial map is mono exactly when every original
relative Reedy latching map is mono. -/
theorem mono_iff_mono_relativeLatchingMap (f : X ⟶ Y) :
    Mono f ↔ ∀ n : ℕ, Mono (ReedyCategory.relativeLatchingMap f simplexReedyCategory.op (op ⦋n⦌)) := by
  rw [mono_iff_relativeMap_injective]
  apply forall_congr'
  intro n
  rw [← mono_iff_injective, ← relativeLatchingIsoDegenerate_hom_comp]
  constructor
  · intro h
    let := h
    infer_instance
  · intro h
    let := h
    let e := relativeLatchingIsoDegenerate f n
    have hc : Mono (e.inv ≫ e.hom ≫ relativeMap f n) := inferInstance
    rwa [Iso.inv_hom_id_assoc] at hc

end SimplicialRelativeDegeneracies
end HigherToposTheory
