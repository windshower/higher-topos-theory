module

public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter5.ProductColimits
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import all HigherToposTheory.Chapter4.SectionSpaceGluing
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter6.LTopSubcategory
import all LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import all LeanFormalizations.Quasicategories.CategoricalEquivalences
import all LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all LeanFormalizations.Quasicategories.MappingSpacesKan
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Small products of ∞-topoi (HTT Proposition 6.3.2.1)

This module proves [HTT Proposition 6.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620):
1. Any `u`-small product `∏ᶜ X` of ∞-topoi in `SSet.{u + 1}` is again an ∞-topos
   (`LTopProducts.isInfinityTopos_pi`), directly from Definition 6.1.0.4 using the coproduct of small
   indexing quasicategories `∐ C_i` and the pointwise product of accessible left exact
   localizations.
2. The ∞-category `LTop.{u}` of ∞-topoi admits all `u`-small products
   (`admitsSmallProducts_LTop`), and the inclusion `LTop.{u}.ι : LTop.{u} ⟶ largeCatInfinity.{u}`
   preserves all `u`-small products (`preservesSmallProducts_LTop_ι`).
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### General product lemmas for simplicial sets and quasicategories -/

/-- The opposite of a simplicial product is canonically isomorphic to the product of the
opposites. -/
def opPiIso {ι : Type v} (C : ι → SSet.{v}) :
    (∏ᶜ C).op ≅ ∏ᶜ (fun i ↦ (C i).op) := by
  let : PreservesLimits opFunctor.{v} :=
    opEquivalence.{v}.symm.toAdjunction.rightAdjoint_preservesLimits
  exact PreservesProduct.iso opFunctor.{v} C

@[reassoc (attr := simp)]
theorem opPiIso_hom_π {ι : Type v} (C : ι → SSet.{v}) (i : ι) :
    (opPiIso C).hom ≫ Pi.π (fun j ↦ (C j).op) i = opFunctor.map (Pi.π C i) := by
  dsimp only [opPiIso, PreservesProduct.iso]
  exact piComparison_comp_π opFunctor.{v} C i

private theorem isColimitDiagram_postcomp_iso_iff {K C D : SSet.{v}}
    (c : simplicialRightCone K ⟶ C) (e : C ≅ D) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ e.hom) := by
  let b : K ⟶ C := simplicialRightConeDiagram.app K ≫ c
  have hT : ∀ (b' : K ⟶ C) (hb : b' = b),
      (simplicialUndercategoryHomEquiv b (simplicialUndercategory b')
        (eqToHom (congrArg simplicialUndercategory hb))).val =
        (simplicialUndercategoryHomEquiv b' (simplicialUndercategory b') (𝟙 _)).val := by
    rintro b' rfl; rfl
  have hPost1 : (simplicialUndercategoryHomEquiv (b ≫ e.hom) _
      (simplicialUndercategoryPostcomp b e.hom)).val =
      (simplicialUndercategoryHomEquiv b _ (𝟙 _)).val ≫ e.hom := by
    simpa only [Category.id_comp] using simplicialUndercategoryHomEquiv_postcomp b e.hom (𝟙 _)
  have hPost2 : (simplicialUndercategoryHomEquiv ((b ≫ e.hom) ≫ e.inv) _
      (simplicialUndercategoryPostcomp (b ≫ e.hom) e.inv)).val =
      (simplicialUndercategoryHomEquiv (b ≫ e.hom) _ (𝟙 _)).val ≫ e.inv := by
    simpa only [Category.id_comp] using simplicialUndercategoryHomEquiv_postcomp (b ≫ e.hom) e.inv (𝟙 _)
  let eSlice : simplicialUndercategory b ≅ simplicialUndercategory (b ≫ e.hom) :=
    { hom := simplicialUndercategoryPostcomp b e.hom
      inv := simplicialUndercategoryPostcomp (b ≫ e.hom) e.inv ≫
        eqToHom (congrArg simplicialUndercategory (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]))
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv b _).injective
        apply Subtype.ext
        rw [← Category.assoc, simplicialUndercategoryHomEquiv_naturality,
          hT _ (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]),
          ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id,
          simplicialUndercategoryHomEquiv_naturality, hPost2,
          ← Category.assoc, ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id,
          hPost1, Category.assoc, e.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv (b ≫ e.hom) _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_postcomp,
          simplicialUndercategoryHomEquiv_naturality,
          hT _ (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]),
          ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id, hPost2]
        simp only [Category.assoc, e.inv_hom_id, Category.comp_id] }
  have hcb : simplicialJoinInl K Δ[0] ≫ c = b := rfl
  have hcbe : simplicialJoinInl K Δ[0] ≫ c ≫ e.hom = b ≫ e.hom := by
    rw [← Category.assoc]; rfl
  have hV : eSlice.hom.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv b).symm ⟨c, hcb⟩) =
      (simplicialUndercategoryVertexEquiv (b ≫ e.hom)).symm ⟨c ≫ e.hom, hcbe⟩ := by
    apply (simplicialUndercategoryVertexEquiv (b ≫ e.hom)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_postcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h1 : IsColimitDiagram c ↔ IsInitial (simplicialUndercategory b)
      ((simplicialUndercategoryVertexEquiv b).symm ⟨c, hcb⟩) := by
    change _ ↔ IsInfinityColimit b _
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have h2 : IsColimitDiagram (c ≫ e.hom) ↔ IsInitial (simplicialUndercategory (b ≫ e.hom))
      ((simplicialUndercategoryVertexEquiv (b ≫ e.hom)).symm ⟨c ≫ e.hom, hcbe⟩) := by
    change _ ↔ IsInfinityColimit (b ≫ e.hom) _
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  rw [h1, h2, ← hV]
  exact isInitial_iff_of_iso eSlice _

/-- A simplicial limit diagram in a product is detected pointwise in each factor. -/
theorem LTopProducts.isLimitDiagram_pi_iff {ι : Type v} {C : ι → SSet.{v}} {K : SSet.{v}}
    (q : simplicialLeftCone K ⟶ ∏ᶜ C) :
    IsLimitDiagram q ↔ ∀ i : ι, IsLimitDiagram (q ≫ Pi.π C i) := by
  rw [isLimitDiagram_iff_isColimitDiagram_opposite,
    isColimitDiagram_postcomp_iso_iff (oppositeLimitConeDiagram q) (opPiIso C),
    isColimitDiagram_pi_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Category.assoc, opPiIso_hom_π, isLimitDiagram_iff_isColimitDiagram_opposite]
  have hEq : oppositeLimitConeDiagram q ≫ opFunctor.map (Pi.π C i) =
      oppositeLimitConeDiagram (q ≫ Pi.π C i) := by
    dsimp only [oppositeLimitConeDiagram]
    rw [Category.assoc, ← opFunctor.map_comp]
  rw [hEq]

/-- Pointwise existence of limits in a simplicial product. -/
theorem exists_isInfinityLimit_pi {ι : Type v} {C : ι → SSet.{v}} {K : SSet.{v}}
    (p : K ⟶ ∏ᶜ C) (h : ∀ i : ι, ∃ c, IsInfinityLimit (p ≫ Pi.π C i) c) :
    ∃ c, IsInfinityLimit p c := by
  have hCone : ∀ i : ι, ∃ q : simplicialLeftCone K ⟶ C i,
      simplicialLeftConeDiagram.app K ≫ q = p ≫ Pi.π C i ∧ IsLimitDiagram q := fun i ↦ by
    obtain ⟨c, hc⟩ := h i
    exact ⟨(simplicialOvercategoryVertexEquiv _ c).val,
      (simplicialOvercategoryVertexEquiv _ c).property,
      (isInfinityLimit_iff_isLimitDiagram _ c).1 hc⟩
  choose q hq hLim using hCone
  let qProd : simplicialLeftCone K ⟶ ∏ᶜ C := Pi.lift q
  have hDiag : simplicialLeftConeDiagram.app K ≫ qProd = p := by
    apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, hq i]
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨qProd, hDiag⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  apply (LTopProducts.isLimitDiagram_pi_iff qProd).2
  intro i
  rw [Pi.lift_comp_π]
  exact hLim i

/-- If a functor `F : C ⟶ D` between quasicategories preserves SOME limit cone of a given
diagram `p` in `C`, then it preserves EVERY limit cone of `p`. -/
theorem isLimitDiagram_postcomp_of_exists_preserved_limit {K C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {q₁ q₂ : simplicialLeftCone K ⟶ C}
    (hBase : simplicialLeftConeDiagram.app K ≫ q₁ = simplicialLeftConeDiagram.app K ≫ q₂)
    (h₁ : IsLimitDiagram q₁) (h₂ : IsLimitDiagram q₂) (hF₁ : IsLimitDiagram (q₁ ≫ F)) :
    IsLimitDiagram (q₂ ≫ F) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  apply (isLimitDiagram_iff_isColimitDiagram_opposite (q₂ ≫ F)).2
  have hOp₁ : IsColimitDiagram (oppositeLimitConeDiagram q₁) :=
    (isLimitDiagram_iff_isColimitDiagram_opposite q₁).1 h₁
  have hOp₂ : IsColimitDiagram (oppositeLimitConeDiagram q₂) :=
    (isLimitDiagram_iff_isColimitDiagram_opposite q₂).1 h₂
  have hOpF₁ : IsColimitDiagram (oppositeLimitConeDiagram q₁ ≫ opFunctor.map F) := by
    have hEq : oppositeLimitConeDiagram q₁ ≫ opFunctor.map F = oppositeLimitConeDiagram (q₁ ≫ F) := by
      dsimp only [oppositeLimitConeDiagram]; rw [Category.assoc, ← opFunctor.map_comp]
    rw [hEq]
    exact (isLimitDiagram_iff_isColimitDiagram_opposite (q₁ ≫ F)).1 hF₁
  have hOpF₂ : oppositeLimitConeDiagram q₂ ≫ opFunctor.map F = oppositeLimitConeDiagram (q₂ ≫ F) := by
    dsimp only [oppositeLimitConeDiagram]; rw [Category.assoc, ← opFunctor.map_comp]
  rw [← hOpF₂]
  let p : K.op ⟶ C.op := simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q₁
  have hBaseOp : simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q₂ = p := by
    dsimp only [p, oppositeLimitConeDiagram]
    rw [← Category.assoc, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
      ← opFunctor.map_comp, ← opFunctor.map_comp, hBase]
  let c₁ : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨oppositeLimitConeDiagram q₁, rfl⟩
  let c₂ : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨oppositeLimitConeDiagram q₂, hBaseOp⟩
  have hc₁ : IsInitial (simplicialUndercategory p) c₁ := by
    change IsInfinityColimit p c₁
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hOp₁
  have hc₂ : IsInitial (simplicialUndercategory p) c₂ := by
    change IsInfinityColimit p c₂
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hOp₂
  obtain ⟨eSimp, heSrc, heTgt, ⟨invE⟩⟩ := exists_edge_invStruct_of_isInitial hc₁ hc₂
  let e : Edge c₁ c₂ := Edge.mk eSimp heSrc heTgt
  have heInv : Nonempty e.InvStruct := by
    have hCast : ∀ {X : SSet.{v}} {x₀ x₁ y₀ y₁ : X _⦋0⦌} {a : Edge x₀ x₁} {b : Edge y₀ y₁},
        a.edge = b.edge → Nonempty a.InvStruct → Nonempty b.InvStruct := by
      rintro X _ _ _ _ ⟨ed, rfl, rfl⟩ ⟨ed', rfl, rfl⟩ h; dsimp only at h; subst h; exact id
    exact hCast (a := Edge.mk' eSimp) (b := e) rfl ⟨invE⟩
  let post := simplicialUndercategoryPostcomp p (opFunctor.map F)
  let : (simplicialUndercategory (p ≫ opFunctor.map F)).Quasicategory :=
    quasicategory_simplicialUndercategory (p ≫ opFunctor.map F)
  have hImg₁ : IsInitial (simplicialUndercategory (p ≫ opFunctor.map F)) (post.app (op ⦋0⦌) c₁) := by
    change IsInfinityColimit (p ≫ opFunctor.map F) (post.app (op ⦋0⦌) c₁)
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
    dsimp only [c₁]
    rw [Equiv.apply_symm_apply]
    exact hOpF₁
  have hImg₂ : IsInitial (simplicialUndercategory (p ≫ opFunctor.map F)) (post.app (op ⦋0⦌) c₂) :=
    isInitial_of_invStruct hImg₁ (e.map post) ⟨heInv.some.map post⟩
  have hFinal := (isInfinityColimit_iff_isColimitDiagram (p ≫ opFunctor.map F) (post.app (op ⦋0⦌) c₂)).1 hImg₂
  rw [simplicialUndercategoryVertexEquiv_postcomp] at hFinal
  dsimp only [c₂] at hFinal
  rwa [Equiv.apply_symm_apply] at hFinal

/-! ### Coproducts of quasicategories and presheaves on a coproduct -/

/-- Any small coproduct of quasicategories is a quasicategory. -/
theorem quasicategory_sigma {ι : Type u} (C : ι → SSet.{u}) (hC : ∀ i, (C i).Quasicategory) :
    (∐ C).Quasicategory where
  hornFilling' n k f hk0 hkn := by
    let evCoprod (d : SimplexCategoryᵒᵖ) : (∐ C).obj d ≅ (Σ i : ι, (C i).obj d) :=
      PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C ≪≫
        Types.coproductIso.{u, u} (fun i ↦ (C i).obj d)
    have hComp (d : SimplexCategoryᵒᵖ) (i : ι) (x : (C i).obj d) :
        (evCoprod d).hom ((Sigma.ι C i).app d x) = ⟨i, x⟩ := by
      have hIso : ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d).map (Sigma.ι C i) ≫
          (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C).hom =
          Sigma.ι (fun j ↦ (C j).obj d) i :=
        ((Iso.comp_inv_eq (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C)).1
          (ι_comp_sigmaComparison ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C i)).symm
      change (Types.coproductIso.{u, u} (fun j ↦ (C j).obj d)).hom
        (((PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C).hom)
          (((evaluation SimplexCategoryᵒᵖ (Type u)).obj d).map (Sigma.ι C i) x)) = ⟨i, x⟩
      rw [← ConcreteCategory.comp_apply, hIso]
      exact ConcreteCategory.congr_hom
        (Types.coproductIso_ι_comp_hom.{u, u} (fun j ↦ (C j).obj d) i) x
    have hNat (d e : SimplexCategoryᵒᵖ) (α : d ⟶ e) (x : (∐ C).obj d) :
        ((evCoprod e).hom ((∐ C).map α x)).1 = ((evCoprod d).hom x).1 := by
      rcases hEq : (evCoprod d).hom x with ⟨i, y⟩
      have hx : x = (Sigma.ι C i).app d y := by
        apply (evCoprod d).toEquiv.injective
        change (evCoprod d).hom x = (evCoprod d).hom ((Sigma.ι C i).app d y)
        rw [hEq, hComp]
      rw [hx]
      have hN := NatTrans.naturality_apply (Sigma.ι C i) α y
      rw [← hN, hComp]
    let vk : (Λ[n + 2, k] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm k, by
        rw [mem_horn_iff_notMem_range]
        refine ⟨0, ne_of_lt hk0, ?_⟩
        rintro ⟨t, ht⟩
        exact ne_of_gt hk0 ht⟩
    let i₀ : ι := ((evCoprod (op ⦋0⦌)).hom (f.app (op ⦋0⦌) vk)).1
    have hVert (v : Fin (n + 3)) (hv : stdSimplex.obj₀Equiv.symm v ∈ Λ[n + 2, k].obj (op ⦋0⦌)) :
        ((evCoprod (op ⦋0⦌)).hom (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm v, hv⟩)).1 = i₀ := by
      have hOther : ∃ j : Fin (n + 3), j ≠ k ∧ j ≠ v := by
        by_cases hvk : v = k
        · exact ⟨0, ne_of_lt hk0, hvk ▸ ne_of_lt hk0⟩
        · by_cases hv0 : v = 0
          · exact ⟨Fin.last (n + 2), ne_of_gt hkn, hv0 ▸ ne_of_gt (lt_trans hk0 hkn)⟩
          · exact ⟨0, ne_of_lt hk0, Ne.symm hv0⟩
      obtain ⟨j, hjk, hjv⟩ := hOther
      by_cases hle : v ≤ k
      · let α : ⦋1⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.mkOfLe v k hle
        have hMem : SSet.yonedaEquiv (stdSimplex.map α) ∈ Λ[n + 2, k].obj (op ⦋1⦌) := by
          rw [mem_horn_iff_notMem_range]
          refine ⟨j, hjk, ?_⟩
          rintro ⟨t, ht⟩
          fin_cases t
          · exact hjv ht.symm
          · exact hjk ht.symm
        let ed : (Λ[n + 2, k] : SSet.{u}) _⦋1⦌ := ⟨SSet.yonedaEquiv (stdSimplex.map α), hMem⟩
        have h0 : (Λ[n + 2, k] : SSet.{u}).δ (1 : Fin 2) ed = ⟨stdSimplex.obj₀Equiv.symm v, hv⟩ := by
          apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
        have h1 : (Λ[n + 2, k] : SSet.{u}).δ (0 : Fin 2) ed = vk := by
          apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
        have e0 := hNat (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)).op (f.app (op ⦋1⦌) ed)
        have e1 := hNat (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)).op (f.app (op ⦋1⦌) ed)
        rw [← NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op ed] at e0
        rw [← NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op ed] at e1
        change ((evCoprod (op ⦋0⦌)).hom (f.app (op ⦋0⦌) ((Λ[n + 2, k] : SSet.{u}).δ (1 : Fin 2) ed))).1 = _ at e0
        change ((evCoprod (op ⦋0⦌)).hom (f.app (op ⦋0⦌) ((Λ[n + 2, k] : SSet.{u}).δ (0 : Fin 2) ed))).1 = _ at e1
        rw [h0] at e0; rw [h1] at e1
        exact e0.trans e1.symm
      · have hle' : k ≤ v := le_of_not_ge hle
        let α : ⦋1⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.mkOfLe k v hle'
        have hMem : SSet.yonedaEquiv (stdSimplex.map α) ∈ Λ[n + 2, k].obj (op ⦋1⦌) := by
          rw [mem_horn_iff_notMem_range]
          refine ⟨j, hjk, ?_⟩
          rintro ⟨t, ht⟩
          fin_cases t
          · exact hjk ht.symm
          · exact hjv ht.symm
        let ed : (Λ[n + 2, k] : SSet.{u}) _⦋1⦌ := ⟨SSet.yonedaEquiv (stdSimplex.map α), hMem⟩
        have h0 : (Λ[n + 2, k] : SSet.{u}).δ (1 : Fin 2) ed = vk := by
          apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
        have h1 : (Λ[n + 2, k] : SSet.{u}).δ (0 : Fin 2) ed = ⟨stdSimplex.obj₀Equiv.symm v, hv⟩ := by
          apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
        have e0 := hNat (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)).op (f.app (op ⦋1⦌) ed)
        have e1 := hNat (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)).op (f.app (op ⦋1⦌) ed)
        rw [← NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op ed] at e0
        rw [← NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op ed] at e1
        change ((evCoprod (op ⦋0⦌)).hom (f.app (op ⦋0⦌) ((Λ[n + 2, k] : SSet.{u}).δ (1 : Fin 2) ed))).1 = _ at e0
        change ((evCoprod (op ⦋0⦌)).hom (f.app (op ⦋0⦌) ((Λ[n + 2, k] : SSet.{u}).δ (0 : Fin 2) ed))).1 = _ at e1
        rw [h0] at e0; rw [h1] at e1
        exact e1.trans e0.symm
    have hAll (d : SimplexCategoryᵒᵖ) (x : (Λ[n + 2, k] : SSet.{u}).obj d) :
        ((evCoprod d).hom (f.app d x)).1 = i₀ := by
      let α : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop 0
      have e := hNat d (op ⦋0⦌) α.op (f.app d x)
      have hN := NatTrans.naturality_apply f α.op x
      rw [← hN] at e
      let y : (Λ[n + 2, k] : SSet.{u}) _⦋0⦌ := (Λ[n + 2, k] : SSet.{u}).map α.op x
      have hy : y = ⟨stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv y.val), by
          rw [Equiv.symm_apply_apply]; exact y.property⟩ := Subtype.ext (Equiv.symm_apply_apply _ _).symm
      rw [← e]
      change ((evCoprod (op ⦋0⦌)).hom (f.app (op ⦋0⦌) y)).1 = i₀
      rw [hy]
      exact hVert _ _
    let f₀ : (Λ[n + 2, k] : SSet.{u}) ⟶ C i₀ :=
      { app := fun d ↦ ↾fun x ↦
          cast (congrArg (fun i ↦ (C i).obj d) (hAll d x)) ((evCoprod d).hom (f.app d x)).2
        naturality := fun {d e} α ↦ by
          apply ConcreteCategory.hom_ext; intro x
          have hL : (Sigma.ι C i₀).app d
              (cast (congrArg (fun i ↦ (C i).obj d) (hAll d x)) ((evCoprod d).hom (f.app d x)).2) =
              f.app d x := by
            apply (evCoprod d).toEquiv.injective
            change (evCoprod d).hom _ = (evCoprod d).hom _
            rw [hComp]
            exact Sigma.ext (hAll d x).symm (cast_heq _ _)
          have hR : (Sigma.ι C i₀).app e
              (cast (congrArg (fun i ↦ (C i).obj e) (hAll e ((Λ[n + 2, k] : SSet.{u}).map α x)))
                ((evCoprod e).hom (f.app e ((Λ[n + 2, k] : SSet.{u}).map α x))).2) =
              f.app e ((Λ[n + 2, k] : SSet.{u}).map α x) := by
            apply (evCoprod e).toEquiv.injective
            change (evCoprod e).hom _ = (evCoprod e).hom _
            rw [hComp]
            exact Sigma.ext (hAll e _).symm (cast_heq _ _)
          have hStep : (Sigma.ι C i₀).app e ((C i₀).map α
              (cast (congrArg (fun i ↦ (C i).obj d) (hAll d x)) ((evCoprod d).hom (f.app d x)).2)) =
              (Sigma.ι C i₀).app e
                (cast (congrArg (fun i ↦ (C i).obj e) (hAll e ((Λ[n + 2, k] : SSet.{u}).map α x)))
                  ((evCoprod e).hom (f.app e ((Λ[n + 2, k] : SSet.{u}).map α x))).2) := by
            have hN1 := NatTrans.naturality_apply (Sigma.ι C i₀) α
              (cast (congrArg (fun i ↦ (C i).obj d) (hAll d x)) ((evCoprod d).hom (f.app d x)).2)
            rw [hN1, hL, hR]
            exact (NatTrans.naturality_apply f α x).symm
          have hInj : Function.Injective ((Sigma.ι C i₀).app e) := fun a b hab ↦ by
            have := congrArg (evCoprod e).hom hab
            rw [hComp, hComp] at this
            exact eq_of_heq (Sigma.mk.inj this).2
          exact (hInj hStep).symm }
    have hfFactor : f₀ ≫ Sigma.ι C i₀ = f := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply (evCoprod d).toEquiv.injective
      change (evCoprod d).hom ((Sigma.ι C i₀).app d (f₀.app d x)) = (evCoprod d).hom (f.app d x)
      rw [hComp]
      exact Sigma.ext (hAll d x).symm (cast_heq _ _)
    let := hC i₀
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling hk0 hkn f₀
    refine ⟨g ≫ Sigma.ι C i₀, ?_⟩
    rw [← Category.assoc, ← hg, hfFactor]

/-- Universe lifting preserves `u`-small coproducts of simplicial sets. -/
def uliftSigmaIso {ι : Type u} (C : ι → SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (∐ C) ≅
      ∐ (fun j : ULift.{u + 1} ι ↦ (SSet.uliftFunctor.{u + 1, u}).obj (C j.down)) := by
  let J := ULift.{u + 1} ι
  let L := SSet.uliftFunctor.{u + 1, u}
  let fromS : (∐ (fun j : J ↦ L.obj (C j.down))) ⟶ L.obj (∐ C) :=
    Sigma.desc (fun j ↦ L.map (Sigma.ι C j.down))
  have hIso : IsIso fromS := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro d
    apply (CategoryTheory.isIso_iff_bijective _).2
    let ev1 : (∐ (fun j : J ↦ L.obj (C j.down))).obj d ≅ Σ j : J, (L.obj (C j.down)).obj d :=
      PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d)
        (fun j : J ↦ L.obj (C j.down)) ≪≫
        Types.coproductIso.{u + 1, u + 1} (fun j : J ↦ (L.obj (C j.down)).obj d)
    let ev2 : (∐ C).obj d ≅ Σ i : ι, (C i).obj d :=
      PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C ≪≫
        Types.coproductIso.{u, u} (fun i : ι ↦ (C i).obj d)
    let eR : (L.obj (∐ C)).obj d ≃ Σ i : ι, (C i).obj d :=
      Equiv.ulift.{u + 1, u}.trans ev2.toEquiv
    let eMid : (Σ j : J, (L.obj (C j.down)).obj d) ≃ Σ i : ι, (C i).obj d :=
      { toFun := fun p ↦ ⟨p.1.down, p.2.down⟩
        invFun := fun p ↦ ⟨ULift.up p.1, ULift.up p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hComp1 (j : J) (y : (L.obj (C j.down)).obj d) :
        ev1.hom ((Sigma.ι (fun k : J ↦ L.obj (C k.down)) j).app d y) = ⟨j, y⟩ := by
      have hI : ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d).map
          (Sigma.ι (fun k : J ↦ L.obj (C k.down)) j) ≫
          (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d)
            (fun k : J ↦ L.obj (C k.down))).hom =
          Sigma.ι (fun k : J ↦ (L.obj (C k.down)).obj d) j :=
        ((Iso.comp_inv_eq (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d)
          (fun k : J ↦ L.obj (C k.down)))).1
          (ι_comp_sigmaComparison ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d)
            (fun k : J ↦ L.obj (C k.down)) j)).symm
      change (Types.coproductIso.{u + 1, u + 1} (fun k : J ↦ (L.obj (C k.down)).obj d)).hom
        (((PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d)
          (fun k : J ↦ L.obj (C k.down))).hom)
          (((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d).map
            (Sigma.ι (fun k : J ↦ L.obj (C k.down)) j) y)) = ⟨j, y⟩
      rw [← ConcreteCategory.comp_apply, hI]
      exact ConcreteCategory.congr_hom
        (Types.coproductIso_ι_comp_hom.{u + 1, u + 1} (fun k : J ↦ (L.obj (C k.down)).obj d) j) y
    have hComp2 (i : ι) (y : (C i).obj d) :
        ev2.hom ((Sigma.ι C i).app d y) = ⟨i, y⟩ := by
      have hI : ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d).map (Sigma.ι C i) ≫
          (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C).hom =
          Sigma.ι (fun k : ι ↦ (C k).obj d) i :=
        ((Iso.comp_inv_eq (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C)).1
          (ι_comp_sigmaComparison ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C i)).symm
      change (Types.coproductIso.{u, u} (fun k : ι ↦ (C k).obj d)).hom
        (((PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) C).hom)
          (((evaluation SimplexCategoryᵒᵖ (Type u)).obj d).map (Sigma.ι C i) y)) = ⟨i, y⟩
      rw [← ConcreteCategory.comp_apply, hI]
      exact ConcreteCategory.congr_hom
        (Types.coproductIso_ι_comp_hom.{u, u} (fun k : ι ↦ (C k).obj d) i) y
    have hFun : (fun x ↦ eR (fromS.app d x)) = fun x ↦ eMid (ev1.hom x) := by
      funext x
      rcases hx : ev1.hom x with ⟨j, y⟩
      have hx' : x = (Sigma.ι (fun k : J ↦ L.obj (C k.down)) j).app d y := by
        apply ev1.toEquiv.injective
        change ev1.hom x = ev1.hom _
        rw [hx, hComp1]
      rw [hx']
      have hFrom : fromS.app d ((Sigma.ι (fun k : J ↦ L.obj (C k.down)) j).app d y) =
          (L.map (Sigma.ι C j.down)).app d y :=
        ConcreteCategory.congr_hom (congr_app (Sigma.ι_comp_desc
          (fun k : J ↦ L.map (Sigma.ι C k.down)) j) d) y
      rw [hFrom]
      change ev2.hom ((Sigma.ι C j.down).app d y.down) = ⟨j.down, y.down⟩
      exact hComp2 j.down y.down
    have hBij : Function.Bijective (fun x ↦ eR (fromS.app d x)) := by
      rw [hFun]
      exact eMid.bijective.comp ev1.toEquiv.bijective
    exact (eR.bijective.of_comp_iff' _).1 hBij
  exact (asIso fromS).symm

/-- Internal Hom turns coproducts in the source into products. -/
def ihomSigmaIsoPi {ι : Type v} (A : ι → SSet.{v}) (Z : SSet.{v}) :
    (ihom (∐ A)).obj Z ≅ ∏ᶜ (fun i : ι ↦ (ihom (A i)).obj Z) := by
  let toP : (ihom (∐ A)).obj Z ⟶ ∏ᶜ (fun i ↦ (ihom (A i)).obj Z) :=
    Pi.lift (fun i ↦ (MonoidalClosed.pre (Sigma.ι A i)).app Z)
  let P := ∏ᶜ (fun i ↦ (ihom (A i)).obj Z)
  let fromP : P ⟶ (ihom (∐ A)).obj Z :=
    curry ((preservesColimitIso (tensorRight P) (Discrete.functor A)).hom ≫
      colimit.desc (Discrete.functor A ⋙ tensorRight P)
        (Cocone.mk Z
          { app := fun i ↦ (A i.as ◁ Pi.π (fun j ↦ (ihom (A j)).obj Z) i.as) ≫ (ihom.ev (A i.as)).app Z
            naturality := fun i j f ↦ by
              have h : i = j := Discrete.ext (Discrete.eq_of_hom f); subst h; simp }))
  refine ⟨toP, fromP, ?_, ?_⟩
  · apply uncurry_injective
    apply (cancel_epi (preservesColimitIso (tensorRight ((ihom (∐ A)).obj Z))
      (Discrete.functor A)).inv).1
    apply colimit.hom_ext; rintro ⟨i⟩
    rw [uncurry_natural_left]
    dsimp only [fromP]
    rw [uncurry_curry]
    have hInv : colimit.ι (Discrete.functor A ⋙ tensorRight ((ihom (∐ A)).obj Z)) ⟨i⟩ ≫
        (preservesColimitIso (tensorRight ((ihom (∐ A)).obj Z)) (Discrete.functor A)).inv =
        Sigma.ι A i ▷ (ihom (∐ A)).obj Z := by
      rw [Iso.comp_inv_eq]
      exact (ι_preservesColimitIso_hom (tensorRight ((ihom (∐ A)).obj Z)) (Discrete.functor A) ⟨i⟩).symm
    have hHom : (Sigma.ι A i ▷ P) ≫ (preservesColimitIso (tensorRight P) (Discrete.functor A)).hom =
        colimit.ι (Discrete.functor A ⋙ tensorRight P) ⟨i⟩ :=
      ι_preservesColimitIso_hom (tensorRight P) (Discrete.functor A) ⟨i⟩
    rw [← Category.assoc, hInv, ← Category.assoc,
      ← whisker_exchange (Sigma.ι A i) toP, Category.assoc (A i ◁ toP),
      ← Category.assoc (Sigma.ι A i ▷ P), hHom, colimit.ι_desc]
    rw [← Category.assoc (A i ◁ toP), ← MonoidalCategory.whiskerLeft_comp, Pi.lift_comp_π]
    change (A i ◁ (MonoidalClosed.pre (Sigma.ι A i)).app Z) ≫ (ihom.ev (A i)).app Z =
      colimit.ι (Discrete.functor A ⋙ tensorRight ((ihom (∐ A)).obj Z)) ⟨i⟩ ≫
        (preservesColimitIso (tensorRight ((ihom (∐ A)).obj Z)) (Discrete.functor A)).inv ≫
        uncurry (𝟙 ((ihom (∐ A)).obj Z))
    rw [← Category.assoc, hInv, uncurry_id_eq_ev, ← uncurry_eq,
      ← Category.id_comp ((MonoidalClosed.pre (Sigma.ι A i)).app Z),
      MonoidalClosed.uncurry_pre_app, uncurry_id_eq_ev]
  · apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    apply uncurry_injective
    rw [MonoidalClosed.uncurry_pre_app]
    dsimp only [fromP]
    rw [uncurry_curry]
    have hHom : (Sigma.ι A i ▷ P) ≫ (preservesColimitIso (tensorRight P) (Discrete.functor A)).hom =
        colimit.ι (Discrete.functor A ⋙ tensorRight P) ⟨i⟩ :=
      ι_preservesColimitIso_hom (tensorRight P) (Discrete.functor A) ⟨i⟩
    rw [← Category.assoc, hHom, colimit.ι_desc, uncurry_eq]

/-- Presheaves on a `u`-small coproduct `∐ C` are canonically isomorphic to the product
of the presheaf ∞-categories on each summand `C i`. -/
def presheavesSigmaIsoPi {ι : Type u} (C : ι → SSet.{u}) :
    PresheafAmbient.presheaves.{u, u + 1} (∐ C) ≅
      ∏ᶜ (fun j : ULift.{u + 1} ι ↦ PresheafAmbient.presheaves.{u, u + 1} (C j.down)) := by
  let J := ULift.{u + 1} ι
  let L := SSet.uliftFunctor.{u + 1, u}
  let A := PresheafAmbient.ambientLift.{u, u + 1}
  let : PreservesColimits opFunctor.{u} :=
    opEquivalence.{u}.toAdjunction.leftAdjoint_preservesColimits
  let eOp : (∐ C).op ≅ ∐ (fun i ↦ (C i).op) :=
    PreservesCoproduct.iso opFunctor.{u} C
  let eL : L.obj (∐ C).op ≅ ∐ (fun j : J ↦ L.obj (C j.down).op) :=
    L.mapIso eOp ≪≫ uliftSigmaIso (fun i ↦ (C i).op)
  let eId : A ≅ 𝟭 SSet.{u + 1} :=
    NatIso.ofComponents
      (fun X ↦ NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (by intros; rfl))
      (by intros; rfl)
  let : PreservesColimits A := preservesColimits_of_natIso eId.symm
  let eA : A.obj (L.obj (∐ C).op) ≅ ∐ (fun j : J ↦ A.obj (L.obj (C j.down).op)) :=
    A.mapIso eL ≪≫ PreservesCoproduct.iso A (fun j : J ↦ L.obj (C j.down).op)
  let eMap : (ihom (A.obj (L.obj (∐ C).op))).obj (A.obj spaces.{u}) ≅
      (ihom (∐ (fun j : J ↦ A.obj (L.obj (C j.down).op)))).obj (A.obj spaces.{u}) :=
    { hom := (MonoidalClosed.pre eA.inv).app (A.obj spaces.{u})
      inv := (MonoidalClosed.pre eA.hom).app (A.obj spaces.{u})
      hom_inv_id := by
        apply uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, ← Category.id_comp ((MonoidalClosed.pre eA.inv).app _),
          MonoidalClosed.uncurry_pre_app, uncurry_id_eq_ev, ← Category.assoc,
          ← comp_whiskerRight, eA.hom_inv_id, id_whiskerRight, Category.id_comp]
      inv_hom_id := by
        apply uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, ← Category.id_comp ((MonoidalClosed.pre eA.hom).app _),
          MonoidalClosed.uncurry_pre_app, uncurry_id_eq_ev, ← Category.assoc,
          ← comp_whiskerRight, eA.inv_hom_id, id_whiskerRight, Category.id_comp] }
  exact PresheafAmbient.presheavesIso.{u, u + 1} (∐ C) ≪≫ eMap ≪≫
    ihomSigmaIsoPi (fun j : J ↦ A.obj (L.obj (C j.down).op)) (A.obj spaces.{u}) ≪≫
    Limits.Pi.mapIso (fun j : J ↦ (PresheafAmbient.presheavesIso.{u, u + 1} (C j.down)).symm)

/-! ### Products of right mapping spaces, full faithfulness, adjunctions, left exactness, continuity -/

/-- Right mapping spaces in a product of simplicial sets are products of the factor right
mapping spaces. -/
def rightMappingSpacePiIso {ι : Type v} (C : ι → SSet.{v}) (x y : (∏ᶜ C) _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpace x y ≅
      ∏ᶜ (fun i : ι ↦ LeanFormalizations.Quasicategories.rightMappingSpace
        ((Pi.π C i).app (op ⦋0⦌) x) ((Pi.π C i).app (op ⦋0⦌) y)) := by
  let toP : LeanFormalizations.Quasicategories.rightMappingSpace x y ⟶
      ∏ᶜ (fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpace
        ((Pi.π C i).app (op ⦋0⦌) x) ((Pi.π C i).app (op ⦋0⦌) y)) :=
    Pi.lift (fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpaceMap (Pi.π C i) x y)
  let P := ∏ᶜ (fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpace
    ((Pi.π C i).app (op ⦋0⦌) x) ((Pi.π C i).app (op ⦋0⦌) y))
  let fromP : P ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y :=
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv P x y).symm
      ⟨Pi.lift (fun i ↦ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv P
        ((Pi.π C i).app (op ⦋0⦌) x) ((Pi.π C i).app (op ⦋0⦌) y) (Pi.π _ i)).val),
      by
        constructor
        · apply Pi.hom_ext; intro i
          rw [Category.assoc, Pi.lift_comp_π,
            (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv P _ _ (Pi.π _ i)).property.1,
            SSet.const_comp]
        · apply Pi.hom_ext; intro i
          rw [Category.assoc, Pi.lift_comp_π,
            (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv P _ _ (Pi.π _ i)).property.2,
            SSet.const_comp]⟩
  refine ⟨toP, fromP, ?_, ?_⟩
  · apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x y).injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality]
    dsimp only [fromP]
    rw [Equiv.apply_symm_apply]
    apply Pi.hom_ext; intro i
    rw [Category.assoc]
    dsimp only
    rw [Pi.lift_comp_π,
      ← LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality,
      Pi.lift_comp_π,
      ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMap (Pi.π C i) x y),
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv]
  · apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv P _ _).injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv]
    dsimp only [fromP]
    rw [Equiv.apply_symm_apply, Pi.lift_comp_π]

@[reassoc (attr := simp)]
theorem rightMappingSpacePiIso_hom_π {ι : Type v} (C : ι → SSet.{v}) (x y : (∏ᶜ C) _⦋0⦌) (i : ι) :
    (rightMappingSpacePiIso C x y).hom ≫ Pi.π _ i =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap (Pi.π C i) x y :=
  Pi.lift_comp_π _ i

/-- A product of fully faithful functors between quasicategories is fully faithful. -/
theorem LTopProducts.isFullyFaithful_piMap {ι : Type v} {A B : ι → SSet.{v}}
    (hA : ∀ i, (A i).Quasicategory) (hB : ∀ i, (B i).Quasicategory)
    (f : ∀ i : ι, A i ⟶ B i) (hf : ∀ i : ι, SimplicialMap.IsFullyFaithful (f i)) :
    SimplicialMap.IsFullyFaithful (Limits.Pi.map f) := by
  let : (∏ᶜ A).Quasicategory := quasicategory_pi_of_factors hA
  let : (∏ᶜ B).Quasicategory := quasicategory_pi_of_factors hB
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  have hFactor : ∀ i : ι, HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (f i)
        ((Pi.π A i).app (op ⦋0⦌) x) ((Pi.π A i).app (op ⦋0⦌) y)) := fun i ↦ by
    let := hA i; let := hB i
    exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      (f i)).1 (hf i) _ _
  have hProd := hasSimplicialHomotopyInverse_piMap
    (fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpaceMap (f i)
      ((Pi.π A i).app (op ⦋0⦌) x) ((Pi.π A i).app (op ⦋0⦌) y)) hFactor
  have hPiApp (i : ι) (z : (∏ᶜ A) _⦋0⦌) :
      (Pi.π B i).app (op ⦋0⦌) ((Limits.Pi.map f).app (op ⦋0⦌) z) =
        (f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) z) :=
    ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π f i) (op ⦋0⦌)) z
  let eB : LeanFormalizations.Quasicategories.rightMappingSpace
        ((Limits.Pi.map f).app (op ⦋0⦌) x) ((Limits.Pi.map f).app (op ⦋0⦌) y) ≅
      ∏ᶜ (fun i : ι ↦ LeanFormalizations.Quasicategories.rightMappingSpace
        ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x))
        ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) y))) :=
    rightMappingSpacePiIso B _ _ ≪≫
      Limits.Pi.mapIso (fun i ↦ eqToIso (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
        (hPiApp i x) (hPiApp i y)))
  have hSq : LeanFormalizations.Quasicategories.rightMappingSpaceMap (Limits.Pi.map f) x y ≫ eB.hom =
      (rightMappingSpacePiIso A x y).hom ≫
        Limits.Pi.map (fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpaceMap (f i)
          ((Pi.π A i).app (op ⦋0⦌) x) ((Pi.π A i).app (op ⦋0⦌) y)) := by
    apply Pi.hom_ext; intro i
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, rightMappingSpacePiIso_hom_π_assoc]
    dsimp only [eB]
    have hMapPi : (Limits.Pi.mapIso (fun j : ι ↦ eqToIso
        (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace (hPiApp j x) (hPiApp j y)))).hom ≫
        Pi.π _ i = Pi.π _ i ≫ eqToHom
          (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace (hPiApp i x) (hPiApp i y)) := by
      simp [Limits.Pi.mapIso]
    rw [Iso.trans_hom, Category.assoc, hMapPi, rightMappingSpacePiIso_hom_π_assoc]
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    change (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (Limits.Pi.map f) x y ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMapTo (Pi.π B i) _ _
          (hPiApp i x) (hPiApp i y))).val = _
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMapTo_homEquiv,
      ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMap (Limits.Pi.map f) x y),
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMap (Pi.π A i) x y),
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      Category.assoc, Category.assoc, Limits.Pi.map_π]
  let : (∏ᶜ fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpace
      ((Pi.π A i).app (op ⦋0⦌) x) ((Pi.π A i).app (op ⦋0⦌) y)).KanComplex :=
    kanComplex_pi _ fun i ↦ by
      let := hA i; exact LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (∏ᶜ fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpace
      ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x))
      ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) y))).KanComplex :=
    kanComplex_pi _ fun i ↦ by
      let := hB i; exact LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      ((Limits.Pi.map f).app (op ⦋0⦌) x) ((Limits.Pi.map f).app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ (rightMappingSpacePiIso A x y).inv eB.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hSq.symm) hProd

private def overEdgeFst {X : SSet.{v}} (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    rightMappingSpaceOverEdge x e ⟶ leftJoinExtensions (SSet.yonedaEquiv.symm e.edge) :=
  pullback.fst (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e.edge)) (SSet.const x)

private theorem overEdgeFst_condition {X : SSet.{v}} (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    overEdgeFst x e ≫ leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e.edge) =
      SSet.stdSimplex.isTerminalObj₀.from (rightMappingSpaceOverEdge x e) ≫ SSet.const x :=
  pullback.condition.trans (congrArg (· ≫ SSet.const x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem leftJoinExtensionsPostcomp_homEquiv_eq {X Y T : SSet.{v}}
    (p : (Δ[1] : SSet.{v}) ⟶ X) (q : (Δ[1] : SSet.{v}) ⟶ Y) (f : X ⟶ Y) (hq : p ≫ f = q)
    (u : T ⟶ leftJoinExtensions p) :
    ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
      T (Under.mk q) |>.symm
        (u ≫ leftJoinExtensionsPostcomp p f ≫ eqToHom (congrArg leftJoinExtensions hq))).right =
      ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
        T (Under.mk p) |>.symm u).right ≫ f := by
  cases hq
  let adj := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})
  have hRefl : eqToHom (congrArg leftJoinExtensions (rfl : p ≫ f = p ≫ f)) =
      𝟙 (leftJoinExtensions (p ≫ f)) := rfl
  rw [hRefl, Category.comp_id]
  let f₁ := (adj.homEquiv T (Under.mk p)).symm u
  let f₂ : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[1] : SSet.{v})).obj T ⟶
      Under.mk (p ≫ f) :=
    Under.homMk (f₁.right ≫ f) (by rw [← Category.assoc, Under.w f₁]; rfl)
  suffices hAdj : adj.homEquiv T (Under.mk (p ≫ f)) f₂ = u ≫ leftJoinExtensionsPostcomp p f by
    have := congrArg (fun m ↦ (adj.homEquiv T (Under.mk (p ≫ f)) |>.symm m).right) hAdj
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply Under.UnderMorphism.ext
  rw [simplicialJoinUnderRight_homEquiv_app_right]
  have hu : (u.app d s).right =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm s ×ₘ 𝟙 Δ[1]) ≫
        f₁.right := by
    have := simplicialJoinUnderRight_homEquiv_app_right f₁ d s
    rw [Equiv.apply_symm_apply] at this
    exact this
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm s ×ₘ 𝟙 Δ[1]) ≫
      f₁.right ≫ f = (u.app d s).right ≫ f
  rw [hu, Category.assoc]

private theorem leftJoinExtensionsPostcomp_proj_eq {X Y : SSet.{v}}
    (p : (Δ[1] : SSet.{v}) ⟶ X) (q : (Δ[1] : SSet.{v}) ⟶ Y) (f : X ⟶ Y) (hq : p ≫ f = q) :
    leftJoinExtensionsPostcomp p f ≫ eqToHom (congrArg leftJoinExtensions hq) ≫
      leftJoinExtensionsProjection q = leftJoinExtensionsProjection p ≫ f := by
  cases hq
  have hRefl : eqToHom (congrArg leftJoinExtensions (rfl : p ≫ f = p ≫ f)) =
      𝟙 (leftJoinExtensions (p ≫ f)) := rfl
  rw [hRefl, Category.id_comp]
  exact leftJoinExtensionsPostcomp_projection p f

/-- Products of edge right-mapping-space fibrations commute with the source/target projections. -/
private def rightMappingSpaceOverEdgePiIso {ι : Type v} (C : ι → SSet.{v})
    (x : (∏ᶜ C) _⦋0⦌) {y z : (∏ᶜ C) _⦋0⦌} (e : SSet.Edge y z) :
    rightMappingSpaceOverEdge x e ≅
      ∏ᶜ (fun i : ι ↦ rightMappingSpaceOverEdge ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i))) := by
  have hpEq (i : ι) : SSet.yonedaEquiv.symm e.edge ≫ Pi.π C i =
      SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  let toP : rightMappingSpaceOverEdge x e ⟶
      ∏ᶜ (fun i ↦ rightMappingSpaceOverEdge ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i))) :=
    Pi.lift (fun i ↦ pullback.lift
      (overEdgeFst x e ≫
        leftJoinExtensionsPostcomp (SSet.yonedaEquiv.symm e.edge) (Pi.π C i) ≫
        eqToHom (congrArg leftJoinExtensions (hpEq i)))
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc, Category.assoc,
          leftJoinExtensionsPostcomp_proj_eq _ _ (Pi.π C i) (hpEq i),
          ← Category.assoc]
        change (pullback.fst (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e.edge)) (SSet.const x) ≫
          leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e.edge)) ≫ Pi.π C i = _
        rw [pullback.condition, Category.assoc, SSet.const_comp,
          SSet.comp_const, SSet.comp_const]))
  let P := ∏ᶜ (fun i ↦ rightMappingSpaceOverEdge ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i)))
  let liftMap : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[1] : SSet.{v})).obj P ⟶
      Under.mk (SSet.yonedaEquiv.symm e.edge) :=
    Under.homMk
      (Pi.lift (fun i ↦
        ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
          P (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge)) |>.symm
          (Pi.π (fun j ↦ rightMappingSpaceOverEdge ((Pi.π C j).app (op ⦋0⦌) x) (e.map (Pi.π C j))) i ≫
            overEdgeFst ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i)))).right))
      (by
        apply Pi.hom_ext; intro i
        change (LeanFormalizations.Quasicategories.simplicialJoinInr P Δ[1] ≫
          Pi.lift _) ≫ Pi.π C i = SSet.yonedaEquiv.symm e.edge ≫ Pi.π C i
        rw [Category.assoc, Pi.lift_comp_π, hpEq i]
        exact Under.w (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
          P (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge))).symm
          (Pi.π (fun j ↦ rightMappingSpaceOverEdge ((Pi.π C j).app (op ⦋0⦌) x) (e.map (Pi.π C j))) i ≫
            overEdgeFst ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i)))))
  let fromP : P ⟶ rightMappingSpaceOverEdge x e :=
    pullback.lift
      ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
        P (Under.mk (SSet.yonedaEquiv.symm e.edge)) liftMap)
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        refine (simplicialJoinUnderRight_homEquiv_projection liftMap).trans ?_
        apply Pi.hom_ext; intro i
        change (LeanFormalizations.Quasicategories.simplicialJoinInl P Δ[1] ≫ Pi.lift _) ≫ Pi.π C i = _
        rw [Category.assoc, Pi.lift_comp_π]
        have hProj := simplicialJoinUnderRight_homEquiv_projection
          (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
            P (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge))).symm
            (Pi.π (fun j ↦ rightMappingSpaceOverEdge ((Pi.π C j).app (op ⦋0⦌) x) (e.map (Pi.π C j))) i ≫
              overEdgeFst ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i))))
        rw [Equiv.apply_symm_apply] at hProj
        rw [← hProj]
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (Pi.π (fun j ↦ rightMappingSpaceOverEdge ((Pi.π C j).app (op ⦋0⦌) x)
          (e.map (Pi.π C j))) i ≫ ·)
          (overEdgeFst_condition ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i)))).trans ?_
        rw [Category.assoc, SSet.const_comp, SSet.comp_const, SSet.comp_const, SSet.comp_const])
  refine ⟨toP, fromP, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc]
      dsimp only [fromP]
      rw [pullback.lift_fst]
      apply ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
        _ (Under.mk (SSet.yonedaEquiv.symm e.edge))).symm.injective
      apply Under.UnderMorphism.ext
      apply Pi.hom_ext; intro i
      have hNat0 := congrArg Under.Hom.right
        ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv_naturality_left_symm
          toP ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
            P (Under.mk (SSet.yonedaEquiv.symm e.edge)) liftMap))
      rw [Equiv.symm_apply_apply] at hNat0
      rw [hNat0]
      change (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (toP ×ₘ 𝟙 Δ[1]) ≫
        Pi.lift _) ≫ Pi.π C i = _
      rw [Category.assoc, Pi.lift_comp_π]
      let u_i : P ⟶ (leftJoinExtensionsArrow (Δ[1] : SSet.{v}) ⋙ Arrow.leftFunc).obj
          (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge)) :=
        Pi.π (fun j ↦ rightMappingSpaceOverEdge ((Pi.π C j).app (op ⦋0⦌) x) (e.map (Pi.π C j))) i ≫
          overEdgeFst ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i))
      have hNat := congrArg Under.Hom.right
        ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv_naturality_left_symm
          toP u_i)
      change ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
          _ (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge)) |>.symm (toP ≫ u_i)).right =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (toP ×ₘ 𝟙 Δ[1]) ≫
          ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
            P (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge)) |>.symm u_i).right at hNat
      rw [← hNat]
      dsimp only [u_i]
      rw [← Category.assoc, Pi.lift_comp_π]
      change (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
          _ (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge))).symm
            (pullback.lift _ _ _ ≫ pullback.fst _ _)).right = _
      rw [pullback.lift_fst, Category.id_comp]
      exact leftJoinExtensionsPostcomp_homEquiv_eq _ _ (Pi.π C i) (hpEq i) (overEdgeFst x e)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change ((fromP ≫ pullback.fst _ _) ≫ leftJoinExtensionsPostcomp _ (Pi.π C i) ≫ eqToHom _) = _
      rw [pullback.lift_fst]
      apply ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
        P (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge))).symm.injective
      apply Under.UnderMorphism.ext
      rw [leftJoinExtensionsPostcomp_homEquiv_eq _ _ (Pi.π C i) (hpEq i),
        Equiv.symm_apply_apply]
      exact Pi.lift_comp_π _ i
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem restrictOverVertex_homEquiv {X T : SSet.{v}} {p : (Δ[1] : SSet.{v}) ⟶ X}
    (x₀ w : X _⦋0⦌) (k : Fin 2) (hk : stdSimplex.δ k ≫ p = SSet.const w)
    (g : T ⟶ pullback (leftJoinExtensionsProjection p) (SSet.const x₀)) :
    let adj1 := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x₀ w
      (g ≫ restrictOverVertex x₀ w k hk)).val =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ k) ≫
        (adj1.homEquiv T (Under.mk p) |>.symm (g ≫ pullback.fst _ _)).right := by
  intro adj1
  let adj0 := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{v})
  have hL : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x₀ w
      (g ≫ restrictOverVertex x₀ w k hk)).val =
      (adj0.homEquiv T (Under.mk (SSet.const w)) |>.symm
        (g ≫ pullback.fst _ _ ≫ leftJoinExtensionsRestrict (stdSimplex.δ k) p ≫
          eqToHom (congrArg leftJoinExtensions hk))).right := by
    change (adj0.homEquiv T (Under.mk (SSet.const w)) |>.symm
      (g ≫ restrictOverVertex x₀ w k hk ≫ pullback.fst _ _)).right = _
    dsimp only [restrictOverVertex, restrictOverVertexMap]
    rw [pullback.lift_fst]
  rw [hL]
  have hGen : ∀ (q : (Δ[0] : SSet.{v}) ⟶ X) (hq : stdSimplex.δ k ≫ p = q)
      (u : T ⟶ leftJoinExtensions p),
      (adj0.homEquiv T (Under.mk q) |>.symm
        (u ≫ leftJoinExtensionsRestrict (stdSimplex.δ k) p ≫
          eqToHom (congrArg leftJoinExtensions hq))).right =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ k) ≫
          (adj1.homEquiv T (Under.mk p) |>.symm u).right := by
    rintro q rfl u
    rw [eqToHom_refl, Category.comp_id]
    let f₁ := (adj1.homEquiv T (Under.mk p)).symm u
    let f₀ : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight Δ[0]).obj T ⟶
        Under.mk (stdSimplex.δ k ≫ p) :=
      Under.homMk
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ k) ≫ f₁.right)
        (by
          change LeanFormalizations.Quasicategories.simplicialJoinInr T Δ[0] ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ k) ≫
            f₁.right = stdSimplex.δ k ≫ p
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
            Category.assoc]
          exact congrArg (stdSimplex.δ k ≫ ·) (Under.w f₁))
    suffices hAdj : adj0.homEquiv T (Under.mk (stdSimplex.δ k ≫ p)) f₀ =
        u ≫ leftJoinExtensionsRestrict (stdSimplex.δ k) p by
      have := congrArg (fun m ↦ (adj0.homEquiv T (Under.mk (stdSimplex.δ k ≫ p)) |>.symm m).right) hAdj
      rw [Equiv.symm_apply_apply] at this
      exact this.symm
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply Under.UnderMorphism.ext
    rw [simplicialJoinUnderRight_homEquiv_app_right]
    have hu : (u.app d s).right =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm s ×ₘ 𝟙 Δ[1]) ≫
          f₁.right := by
      have := simplicialJoinUnderRight_homEquiv_app_right f₁ d s
      rw [Equiv.apply_symm_apply] at this
      exact this
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm s ×ₘ 𝟙 Δ[0]) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ k) ≫ f₁.right =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ k) ≫ (u.app d s).right
    rw [hu, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    congr 2
  exact hGen (SSet.const w) hk (g ≫ pullback.fst _ _)

private theorem rightMappingSpaceOverEdgePiIso_toSource {ι : Type v} (C : ι → SSet.{v})
    (x : (∏ᶜ C) _⦋0⦌) {y z : (∏ᶜ C) _⦋0⦌} (e : SSet.Edge y z) :
    rightMappingSpaceOverEdgeToSource x e ≫ (rightMappingSpacePiIso C x y).hom =
      (rightMappingSpaceOverEdgePiIso C x e).hom ≫
        Limits.Pi.map (fun i ↦ rightMappingSpaceOverEdgeToSource ((Pi.π C i).app (op ⦋0⦌) x)
          (e.map (Pi.π C i))) := by
  apply Pi.hom_ext; intro i
  rw [Category.assoc, Category.assoc, Limits.Pi.map_π, rightMappingSpacePiIso_hom_π]
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv]
  have h1 := restrictOverVertex_homEquiv (p := SSet.yonedaEquiv.symm e.edge) x y (1 : Fin 2) (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ SSet.yonedaEquiv.symm e.edge) = y
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact e.src_eq) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h1
  have h2 := restrictOverVertex_homEquiv (p := SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge)
    ((Pi.π C i).app (op ⦋0⦌) x) ((Pi.π C i).app (op ⦋0⦌) y) (1 : Fin 2)
    (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge) = _
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact (e.map (Pi.π C i)).src_eq)
    ((rightMappingSpaceOverEdgePiIso C x e).hom ≫ Pi.π _ i)
  have hpEq : SSet.yonedaEquiv.symm e.edge ≫ Pi.π C i =
      SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  have hFst : ((rightMappingSpaceOverEdgePiIso C x e).hom ≫ Pi.π _ i) ≫ overEdgeFst _ _ =
      overEdgeFst x e ≫ leftJoinExtensionsPostcomp (SSet.yonedaEquiv.symm e.edge) (Pi.π C i) ≫
        eqToHom (congrArg leftJoinExtensions hpEq) := by
    dsimp only [rightMappingSpaceOverEdgePiIso, overEdgeFst]
    rw [Category.assoc, Pi.lift_comp_π_assoc, pullback.lift_fst]
  dsimp only [rightMappingSpaceOverEdgeToSource]
  rw [← Category.assoc, h2]
  dsimp only [rightMappingSpaceOverEdge]
  rw [h1, Category.assoc]
  congr 1
  have hFst' : (((rightMappingSpaceOverEdgePiIso C x e).hom ≫ Pi.π _ i) ≫
      pullback.fst (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge))
        (SSet.const ((Pi.π C i).app (op ⦋0⦌) x))) =
      overEdgeFst x e ≫ leftJoinExtensionsPostcomp (SSet.yonedaEquiv.symm e.edge) (Pi.π C i) ≫
        eqToHom (congrArg leftJoinExtensions hpEq) := hFst
  exact (leftJoinExtensionsPostcomp_homEquiv_eq (SSet.yonedaEquiv.symm e.edge)
    (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge) (Pi.π C i) hpEq (overEdgeFst x e)).symm.trans
    (congrArg (fun m ↦ (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
      _ (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge))).symm m).right) hFst'.symm)

private theorem rightMappingSpaceOverEdgePiIso_toTarget {ι : Type v} (C : ι → SSet.{v})
    (x : (∏ᶜ C) _⦋0⦌) {y z : (∏ᶜ C) _⦋0⦌} (e : SSet.Edge y z) :
    rightMappingSpaceOverEdgeToTarget x e ≫ (rightMappingSpacePiIso C x z).hom =
      (rightMappingSpaceOverEdgePiIso C x e).hom ≫
        Limits.Pi.map (fun i ↦ rightMappingSpaceOverEdgeToTarget ((Pi.π C i).app (op ⦋0⦌) x)
          (e.map (Pi.π C i))) := by
  apply Pi.hom_ext; intro i
  rw [Category.assoc, Category.assoc, Limits.Pi.map_π, rightMappingSpacePiIso_hom_π]
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv]
  have h1 := restrictOverVertex_homEquiv (p := SSet.yonedaEquiv.symm e.edge) x z (0 : Fin 2) (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ SSet.yonedaEquiv.symm e.edge) = z
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact e.tgt_eq) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h1
  have h2 := restrictOverVertex_homEquiv (p := SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge)
    ((Pi.π C i).app (op ⦋0⦌) x) ((Pi.π C i).app (op ⦋0⦌) z) (0 : Fin 2)
    (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge) = _
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact (e.map (Pi.π C i)).tgt_eq)
    ((rightMappingSpaceOverEdgePiIso C x e).hom ≫ Pi.π _ i)
  have hpEq : SSet.yonedaEquiv.symm e.edge ≫ Pi.π C i =
      SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  have hFst : ((rightMappingSpaceOverEdgePiIso C x e).hom ≫ Pi.π _ i) ≫ overEdgeFst _ _ =
      overEdgeFst x e ≫ leftJoinExtensionsPostcomp (SSet.yonedaEquiv.symm e.edge) (Pi.π C i) ≫
        eqToHom (congrArg leftJoinExtensions hpEq) := by
    dsimp only [rightMappingSpaceOverEdgePiIso, overEdgeFst]
    rw [Category.assoc, Pi.lift_comp_π_assoc, pullback.lift_fst]
  dsimp only [rightMappingSpaceOverEdgeToTarget]
  rw [← Category.assoc, h2]
  dsimp only [rightMappingSpaceOverEdge]
  rw [h1, Category.assoc]
  congr 1
  have hFst' : (((rightMappingSpaceOverEdgePiIso C x e).hom ≫ Pi.π _ i) ≫
      pullback.fst (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge))
        (SSet.const ((Pi.π C i).app (op ⦋0⦌) x))) =
      overEdgeFst x e ≫ leftJoinExtensionsPostcomp (SSet.yonedaEquiv.symm e.edge) (Pi.π C i) ≫
        eqToHom (congrArg leftJoinExtensions hpEq) := hFst
  exact (leftJoinExtensionsPostcomp_homEquiv_eq (SSet.yonedaEquiv.symm e.edge)
    (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge) (Pi.π C i) hpEq (overEdgeFst x e)).symm.trans
    (congrArg (fun m ↦ (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{v})).homEquiv
      _ (Under.mk (SSet.yonedaEquiv.symm (e.map (Pi.π C i)).edge))).symm m).right) hFst'.symm)

private theorem toKanHomotopyCategory_rightMappingSpacePostcompose_pi {ι : Type v}
    (C : ι → SSet.{v}) (hC : ∀ i, (C i).Quasicategory)
    (x : (∏ᶜ C) _⦋0⦌) {y z : (∏ᶜ C) _⦋0⦌} (e : SSet.Edge y z) :
    let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors hC
    toKanHomotopyCategory.map (rightMappingSpacePostcompose x e) =
      toKanHomotopyCategory.map ((rightMappingSpacePiIso C x y).hom ≫
        Limits.Pi.map (fun i ↦ let := hC i; rightMappingSpacePostcompose
          ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i))) ≫
        (rightMappingSpacePiIso C x z).inv) := by
  intro hQ
  let H := toKanHomotopyCategory.{v}
  let sProd : LeanFormalizations.Quasicategories.rightMappingSpace x y ⟶ rightMappingSpaceOverEdge x e :=
    (rightMappingSpacePiIso C x y).hom ≫
      Limits.Pi.map (fun i ↦ let := hC i; rightMappingSpaceOverEdgeSection
        ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i))) ≫
      (rightMappingSpaceOverEdgePiIso C x e).inv
  have hsProd : sProd ≫ rightMappingSpaceOverEdgeToSource x e = 𝟙 _ := by
    apply (cancel_mono (rightMappingSpacePiIso C x y).hom).1
    rw [Category.assoc, rightMappingSpaceOverEdgePiIso_toSource, Category.id_comp]
    dsimp only [sProd]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    have hComp : Limits.Pi.map (fun i ↦ let := hC i; rightMappingSpaceOverEdgeSection
          ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i))) ≫
        Limits.Pi.map (fun i ↦ rightMappingSpaceOverEdgeToSource
          ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i))) = 𝟙 _ := by
      apply Pi.hom_ext; intro i
      rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π,
        Category.assoc, Category.id_comp]
      let := hC i
      rw [rightMappingSpaceOverEdgeSection_comp, Category.comp_id]
    rw [hComp, Category.comp_id]
  have hIsoSrc : IsIso (H.map (rightMappingSpaceOverEdgeToSource x e)) :=
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms (rlp_rightMappingSpaceOverEdgeToSource x e))
  have hSecEq : H.map (rightMappingSpaceOverEdgeSection x e) = H.map sProd := by
    apply (cancel_mono (H.map (rightMappingSpaceOverEdgeToSource x e))).1
    rw [← H.map_comp, ← H.map_comp, rightMappingSpaceOverEdgeSection_comp, hsProd]
  have hTgtEq : sProd ≫ rightMappingSpaceOverEdgeToTarget x e =
      (rightMappingSpacePiIso C x y).hom ≫
        Limits.Pi.map (fun i ↦ let := hC i; rightMappingSpacePostcompose
          ((Pi.π C i).app (op ⦋0⦌) x) (e.map (Pi.π C i))) ≫
        (rightMappingSpacePiIso C x z).inv := by
    apply (cancel_mono (rightMappingSpacePiIso C x z).hom).1
    rw [Category.assoc, rightMappingSpaceOverEdgePiIso_toTarget]
    dsimp only [sProd]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    congr 1
    apply Pi.hom_ext; intro i
    rw [Iso.inv_hom_id_assoc, Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π,
      Category.assoc, Limits.Pi.map_π]
    rfl
  rw [rightMappingSpacePostcompose, H.map_comp, hSecEq, ← H.map_comp, hTgtEq]

private def piUnitTransformation {ι : Type v} {A B : ι → SSet.{v}}
    (f : ∀ i : ι, A i ⟶ B i) (g : ∀ i : ι, B i ⟶ A i)
    (η : ∀ i : ι, AdjunctionUnitTransformation (f i) (g i)) :
    AdjunctionUnitTransformation (Limits.Pi.map f) (Limits.Pi.map g) where
  h := Pi.lift (fun i ↦ (Pi.π A i ▷ (Δ[1] : SSet.{v})) ≫ (η i).h)
  h₀ := by
    apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc, SSet.ι₀_comp, Category.assoc, (η i).h₀]
    change Pi.π A i ≫ 𝟙 (A i) = 𝟙 (∏ᶜ A) ≫ Pi.π A i
    rw [Category.comp_id, Category.id_comp]
  h₁ := by
    apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc, SSet.ι₁_comp, Category.assoc, (η i).h₁]
    change Pi.π A i ≫ f i ≫ g i = (Limits.Pi.map f ≫ Limits.Pi.map g) ≫ Pi.π A i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc (Limits.Pi.map f), Limits.Pi.map_π,
      Category.assoc]
  rel := ((Subcomplex.isInitialBot (X := ∏ᶜ A)).isInitialObj (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _

private def rightMappingSpaceMapIso {X Y : SSet.{v}} (e : X ≅ Y) (x y : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpace x y ≅
      LeanFormalizations.Quasicategories.rightMappingSpace
        (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y) where
  hom := LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x y
  inv := LeanFormalizations.Quasicategories.rightMappingSpaceMapTo e.inv
    (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y)
    (by
      change (e.hom ≫ e.inv).app (op ⦋0⦌) x = x
      rw [e.hom_inv_id]; rfl)
    (by
      change (e.hom ≫ e.inv).app (op ⦋0⦌) y = y
      rw [e.hom_inv_id]; rfl)
  hom_inv_id := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMapTo_homEquiv,
      ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x y),
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv, Category.assoc,
      e.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMapTo e.inv _ _ _ _),
      LeanFormalizations.Quasicategories.rightMappingSpaceMapTo_homEquiv, Category.assoc,
      e.inv_hom_id, Category.comp_id]

private theorem piUnitTransformation_component_pi {ι : Type v} {A B : ι → SSet.{v}}
    (f : ∀ i : ι, A i ⟶ B i) (g : ∀ i : ι, B i ⟶ A i)
    (η : ∀ i : ι, AdjunctionUnitTransformation (f i) (g i))
    (x : (∏ᶜ A) _⦋0⦌) (i : ι) :
    (((piUnitTransformation f g η).component x).map (Pi.π A i)).edge =
      ((η i).component ((Pi.π A i).app (op ⦋0⦌) x)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  have hY : SSet.yonedaEquiv.symm (((piUnitTransformation f g η).component x).map (Pi.π A i)).edge =
      SSet.yonedaEquiv.symm ((piUnitTransformation f g η).component x).edge ≫ Pi.π A i := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  rw [hY, AdjunctionUnitTransformation.component_yoneda,
    AdjunctionUnitTransformation.component_yoneda]
  dsimp only [piUnitTransformation]
  rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

private theorem piMapIso_hom_π_local {ι : Type v} {X Y : ι → SSet.{v}} (e : ∀ i, X i ≅ Y i) (i : ι) :
    (Limits.Pi.mapIso e).hom ≫ Pi.π Y i = Pi.π X i ≫ (e i).hom :=
  Limits.Pi.map_π (fun j ↦ (e j).hom) i

private theorem rightMappingSpaceMap_chain_eq {X Y₁ Y₂ Z₁ Z₂ W : SSet.{v}}
    (f₁ : X ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (h₁ : Z₁ ⟶ W)
    (f₂ : X ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) (h₂ : Z₂ ⟶ W)
    (a b : X _⦋0⦌) {a₁ b₁ : W _⦋0⦌} {a₂ b₂ : Z₂ _⦋0⦌}
    (ha₁ : h₁.app (op ⦋0⦌) (g₁.app (op ⦋0⦌) (f₁.app (op ⦋0⦌) a)) = a₁)
    (hb₁ : h₁.app (op ⦋0⦌) (g₁.app (op ⦋0⦌) (f₁.app (op ⦋0⦌) b)) = b₁)
    (ha₂ : g₂.app (op ⦋0⦌) (f₂.app (op ⦋0⦌) a) = a₂)
    (hb₂ : g₂.app (op ⦋0⦌) (f₂.app (op ⦋0⦌) b) = b₂)
    (hEq : f₁ ≫ g₁ ≫ h₁ = f₂ ≫ g₂ ≫ h₂)
    (haW : h₂.app (op ⦋0⦌) a₂ = a₁) (hbW : h₂.app (op ⦋0⦌) b₂ = b₁) :
    LeanFormalizations.Quasicategories.rightMappingSpaceMap f₁ a b ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap g₁ _ _ ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap h₁ _ _ ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace ha₁ hb₁) =
    LeanFormalizations.Quasicategories.rightMappingSpaceMap f₂ a b ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap g₂ _ _ ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace ha₂ hb₂) ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap h₂ a₂ b₂ ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace haW hbW) := by
  subst haW; subst hbW; subst ha₂; subst hb₂
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  have hL : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f₁ a b ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap g₁ _ _ ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap h₁ _ _ ≫
        eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace ha₁ hb₁))).val =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ a b (𝟙 _)).val ≫
        f₁ ≫ g₁ ≫ h₁ := by
    rw [← Category.assoc (LeanFormalizations.Quasicategories.rightMappingSpaceMap f₁ a b)]
    change (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _
      ((LeanFormalizations.Quasicategories.rightMappingSpaceMap f₁ a b ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap g₁ _ _) ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMapTo h₁ _ _ ha₁ hb₁)).val = _
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMapTo_homEquiv h₁ _ _ ha₁ hb₁,
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMap f₁ a b),
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv, Category.assoc, Category.assoc]
  have hR : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f₂ a b ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap g₂ _ _ ≫
        eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace rfl rfl) ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap h₂ _ _ ≫
        eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace rfl rfl))).val =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ a b (𝟙 _)).val ≫
        f₂ ≫ g₂ ≫ h₂ := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMap f₂ a b),
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv, Category.assoc, Category.assoc]
  rw [hL, hR, hEq]

private theorem rightMappingSpacePostcompose_eqToHom {X : SSet.{v}} [X.Quasicategory]
    {x₁ x₂ y₁ y₂ z₁ z₂ : X _⦋0⦌}
    (hxE : x₁ = x₂) (hyE : y₁ = y₂) (hzE : z₁ = z₂)
    (e₁ : Edge y₁ z₁) (e₂ : Edge y₂ z₂) (he : e₁.edge = e₂.edge) :
    rightMappingSpacePostcompose x₁ e₁ ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace hxE hzE) =
    eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace hxE hyE) ≫
      rightMappingSpacePostcompose x₂ e₂ := by
  subst hxE; subst hyE; subst hzE
  cases Edge.ext he; simp

private theorem piUnit_prodIso {ι : Type v} {A B : ι → SSet.{v}}
    (hA : ∀ i, (A i).Quasicategory) (hB : ∀ i, (B i).Quasicategory)
    (f : ∀ i : ι, A i ⟶ B i) (g : ∀ i : ι, B i ⟶ A i)
    (η : ∀ i : ι, AdjunctionUnitTransformation (f i) (g i))
    (hη : ∀ i : ι, let := hA i; (η i).IsUnit)
    (x : (∏ᶜ A) _⦋0⦌) (y : (∏ᶜ B) _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (Limits.Pi.map (fun i ↦ let := hA i;
      (η i).mappingSpaceComparison ((Pi.π A i).app (op ⦋0⦌) x) ((Pi.π B i).app (op ⦋0⦌) y)))) := by
  have hUnitHT (i : ι) : HasSimplicialHomotopyInverse
      (let := hA i; (η i).mappingSpaceComparison ((Pi.π A i).app (op ⦋0⦌) x) ((Pi.π B i).app (op ⦋0⦌) y)) := by
    let := hA i; let := hB i
    let : (A i).op.Quasicategory := quasicategory_op
    let : (B i).op.Quasicategory := quasicategory_op
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (opObjEquiv.symm ((Pi.π B i).app (op ⦋0⦌) y))
        (opObjEquiv.symm ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x)))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (opObjEquiv.symm ((g i).app (op ⦋0⦌) ((Pi.π B i).app (op ⦋0⦌) y)))
        (opObjEquiv.symm ((Pi.π A i).app (op ⦋0⦌) x))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (hη i _ _)
  have hProdHT := hasSimplicialHomotopyInverse_piMap
    (fun i ↦ let := hA i; (η i).mappingSpaceComparison ((Pi.π A i).app (op ⦋0⦌) x) ((Pi.π B i).app (op ⦋0⦌) y))
    hUnitHT
  let : (∏ᶜ fun i : ι ↦ LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm ((Pi.π B i).app (op ⦋0⦌) y))
      (opObjEquiv.symm ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x)))).KanComplex :=
    kanComplex_pi _ fun i ↦ by
      let := hB i; let : (B i).op.Quasicategory := quasicategory_op
      exact LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (∏ᶜ fun i : ι ↦ LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm ((g i).app (op ⦋0⦌) ((Pi.π B i).app (op ⦋0⦌) y)))
      (opObjEquiv.symm ((Pi.π A i).app (op ⦋0⦌) x))).KanComplex :=
    kanComplex_pi _ fun i ↦ by
      let := hA i; let : (A i).op.Quasicategory := quasicategory_op
      exact LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hProdHT

private def opPiRightMappingIso {ι : Type v} (C : ι → SSet.{v})
    (a b : (∏ᶜ C).op _⦋0⦌) (a' b' : ∀ i : ι, (C i).op _⦋0⦌)
    (ha : ∀ i, (Pi.π (fun j ↦ (C j).op) i).app (op ⦋0⦌) ((opPiIso C).hom.app (op ⦋0⦌) a) = a' i)
    (hb : ∀ i, (Pi.π (fun j ↦ (C j).op) i).app (op ⦋0⦌) ((opPiIso C).hom.app (op ⦋0⦌) b) = b' i) :
    LeanFormalizations.Quasicategories.rightMappingSpace a b ≅
      ∏ᶜ (fun i : ι ↦ LeanFormalizations.Quasicategories.rightMappingSpace (a' i) (b' i)) :=
  rightMappingSpaceMapIso (opPiIso C) a b ≪≫
    rightMappingSpacePiIso (fun i ↦ (C i).op) _ _ ≪≫
    Limits.Pi.mapIso (fun i ↦ eqToIso (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace (ha i) (hb i)))

private theorem piUnit_hSq1 {ι : Type v} {A B : ι → SSet.{v}}
    (g : ∀ i : ι, B i ⟶ A i)
    (a b : (∏ᶜ B).op _⦋0⦌)
    (aB bB : ∀ i : ι, (B i).op _⦋0⦌)
    (aA bA : ∀ i : ι, (A i).op _⦋0⦌)
    (haB : ∀ i, (Pi.π (fun j ↦ (B j).op) i).app (op ⦋0⦌) ((opPiIso B).hom.app (op ⦋0⦌) a) = aB i)
    (hbB : ∀ i, (Pi.π (fun j ↦ (B j).op) i).app (op ⦋0⦌) ((opPiIso B).hom.app (op ⦋0⦌) b) = bB i)
    (haA : ∀ i, (Pi.π (fun j ↦ (A j).op) i).app (op ⦋0⦌)
      ((opPiIso A).hom.app (op ⦋0⦌) ((opFunctor.map (Limits.Pi.map g)).app (op ⦋0⦌) a)) = aA i)
    (hbA : ∀ i, (Pi.π (fun j ↦ (A j).op) i).app (op ⦋0⦌)
      ((opPiIso A).hom.app (op ⦋0⦌) ((opFunctor.map (Limits.Pi.map g)).app (op ⦋0⦌) b)) = bA i)
    (haEq : ∀ i, (opFunctor.map (g i)).app (op ⦋0⦌) (aB i) = aA i)
    (hbEq : ∀ i, (opFunctor.map (g i)).app (op ⦋0⦌) (bB i) = bA i) :
    LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (Limits.Pi.map g)) a b ≫
      (opPiRightMappingIso A _ _ aA bA haA hbA).hom =
    (opPiRightMappingIso B a b aB bB haB hbB).hom ≫
      Limits.Pi.map (fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (g i)) (aB i) (bB i) ≫
        eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace (haEq i) (hbEq i))) := by
  apply Pi.hom_ext; intro i
  rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
  have hMapPi1 := piMapIso_hom_π_local (fun j : ι ↦ eqToIso
      (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace (haB j) (hbB j))) i
  have hMapPi2 := piMapIso_hom_π_local (fun j : ι ↦ eqToIso
      (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace (haA j) (hbA j))) i
  dsimp only [opPiRightMappingIso]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    hMapPi2, reassoc_of% hMapPi1,
    rightMappingSpacePiIso_hom_π_assoc, rightMappingSpacePiIso_hom_π_assoc]
  have hPath : opFunctor.map (Limits.Pi.map g) ≫ (opPiIso A).hom ≫ Pi.π (fun j ↦ (A j).op) i =
      (opPiIso B).hom ≫ Pi.π (fun j ↦ (B j).op) i ≫ opFunctor.map (g i) := by
    rw [opPiIso_hom_π, opPiIso_hom_π_assoc, ← opFunctor.map_comp, ← opFunctor.map_comp, Limits.Pi.map_π]
  have hRes := rightMappingSpaceMap_chain_eq
    (opFunctor.map (Limits.Pi.map g)) (opPiIso A).hom (Pi.π (fun j ↦ (A j).op) i)
    (opPiIso B).hom (Pi.π (fun j ↦ (B j).op) i) (opFunctor.map (g i))
    a b (haA i) (hbA i) (haB i) (hbB i) hPath (haEq i) (hbEq i)
  dsimp only [rightMappingSpaceMapIso]
  exact hRes

private theorem piUnit_isUnit_pointwise {ι : Type v} {A B : ι → SSet.{v}}
    (hA : ∀ i, (A i).Quasicategory) (hB : ∀ i, (B i).Quasicategory)
    (f : ∀ i : ι, A i ⟶ B i) (g : ∀ i : ι, B i ⟶ A i)
    (η : ∀ i : ι, AdjunctionUnitTransformation (f i) (g i))
    (hη : ∀ i : ι, let := hA i; (η i).IsUnit)
    (x : (∏ᶜ A) _⦋0⦌) (y : (∏ᶜ B) _⦋0⦌) :
    let : (∏ᶜ A).Quasicategory := quasicategory_pi_of_factors hA
    IsIso (toKanHomotopyCategory.map ((piUnitTransformation f g η).mappingSpaceComparison x y)) := by
  intro hQA
  let : (∏ᶜ B).Quasicategory := quasicategory_pi_of_factors hB
  let : (∏ᶜ A).op.Quasicategory := quasicategory_op
  let : (∏ᶜ B).op.Quasicategory := quasicategory_op
  let H := toKanHomotopyCategory.{v}
  let ηProd := piUnitTransformation f g η
  have hProdIso := piUnit_prodIso hA hB f g η hη x y
  let eB := opPiIso B
  let eA := opPiIso A
  let xA (i : ι) : (A i).op _⦋0⦌ := opObjEquiv.symm ((Pi.π A i).app (op ⦋0⦌) x)
  let yB (i : ι) : (B i).op _⦋0⦌ := opObjEquiv.symm ((Pi.π B i).app (op ⦋0⦌) y)
  have hfx (i : ι) : (Pi.π (fun j ↦ (B j).op) i).app (op ⦋0⦌)
      (eB.hom.app (op ⦋0⦌) (opObjEquiv.symm ((Limits.Pi.map f).app (op ⦋0⦌) x))) =
      opObjEquiv.symm ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x)) :=
    (ConcreteCategory.congr_hom (congr_app (opPiIso_hom_π B i) (op ⦋0⦌)) _).trans
      (congrArg opObjEquiv.symm (ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π f i) (op ⦋0⦌)) x))
  have hgy (i : ι) : (Pi.π (fun j ↦ (A j).op) i).app (op ⦋0⦌)
      (eA.hom.app (op ⦋0⦌) (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) y))) =
      opObjEquiv.symm ((g i).app (op ⦋0⦌) ((Pi.π B i).app (op ⦋0⦌) y)) :=
    (ConcreteCategory.congr_hom (congr_app (opPiIso_hom_π A i) (op ⦋0⦌)) _).trans
      (congrArg opObjEquiv.symm (ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π g i) (op ⦋0⦌)) y))
  have hy' (i : ι) : (Pi.π (fun j ↦ (B j).op) i).app (op ⦋0⦌)
      (eB.hom.app (op ⦋0⦌) (opObjEquiv.symm y)) = yB i :=
    ConcreteCategory.congr_hom (congr_app (opPiIso_hom_π B i) (op ⦋0⦌)) (opObjEquiv.symm y)
  have hx' (i : ι) : (Pi.π (fun j ↦ (A j).op) i).app (op ⦋0⦌)
      (eA.hom.app (op ⦋0⦌) (opObjEquiv.symm x)) = xA i :=
    ConcreteCategory.congr_hom (congr_app (opPiIso_hom_π A i) (op ⦋0⦌)) (opObjEquiv.symm x)
  have hgfx (i : ι) : (Pi.π (fun j ↦ (A j).op) i).app (op ⦋0⦌)
      (eA.hom.app (op ⦋0⦌) (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌)
        ((Limits.Pi.map f).app (op ⦋0⦌) x)))) =
      opObjEquiv.symm ((g i).app (op ⦋0⦌) ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x))) :=
    (ConcreteCategory.congr_hom (congr_app (opPiIso_hom_π A i) (op ⦋0⦌)) _).trans
      (congrArg opObjEquiv.symm
        ((ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π g i) (op ⦋0⦌)) _).trans
          (congrArg ((g i).app (op ⦋0⦌)) (ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π f i) (op ⦋0⦌)) x))))
  let iso1 := opPiRightMappingIso B (opObjEquiv.symm y) (opObjEquiv.symm ((Limits.Pi.map f).app (op ⦋0⦌) x))
    yB (fun i ↦ opObjEquiv.symm ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x))) hy' hfx
  let iso2 := opPiRightMappingIso A (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) y))
    (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) ((Limits.Pi.map f).app (op ⦋0⦌) x)))
    (fun i ↦ opObjEquiv.symm ((g i).app (op ⦋0⦌) ((Pi.π B i).app (op ⦋0⦌) y)))
    (fun i ↦ opObjEquiv.symm ((g i).app (op ⦋0⦌) ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x))))
    hgy hgfx
  let iso3 := opPiRightMappingIso A (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) y)) (opObjEquiv.symm x)
    (fun i ↦ opObjEquiv.symm ((g i).app (op ⦋0⦌) ((Pi.π B i).app (op ⦋0⦌) y))) xA hgy hx'
  have hSq1 : LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (Limits.Pi.map g))
        (opObjEquiv.symm y) (opObjEquiv.symm ((Limits.Pi.map f).app (op ⦋0⦌) x)) ≫ iso2.hom =
      iso1.hom ≫ Limits.Pi.map (fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map (g i)) (yB i)
        (opObjEquiv.symm ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x)))) := by
    have h := piUnit_hSq1 g (opObjEquiv.symm y) (opObjEquiv.symm ((Limits.Pi.map f).app (op ⦋0⦌) x))
      yB (fun i ↦ opObjEquiv.symm ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x)))
      (fun i ↦ opObjEquiv.symm ((g i).app (op ⦋0⦌) ((Pi.π B i).app (op ⦋0⦌) y)))
      (fun i ↦ opObjEquiv.symm ((g i).app (op ⦋0⦌) ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x))))
      hy' hfx hgy hgfx (fun _ ↦ rfl) (fun _ ↦ rfl)
    simp only [eqToHom_refl, Category.comp_id] at h
    exact h
  have hSq2 : H.map (rightMappingSpacePostcompose
        (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) y)) (opEdge (ηProd.component x)) ≫ iso3.hom) =
      H.map (iso2.hom ≫ Limits.Pi.map (fun i ↦ let := hA i; let : (A i).op.Quasicategory := quasicategory_op;
        rightMappingSpacePostcompose
          (opObjEquiv.symm ((g i).app (op ⦋0⦌) ((Pi.π B i).app (op ⦋0⦌) y)))
          (opEdge ((η i).component ((Pi.π A i).app (op ⦋0⦌) x))))) := by
    let : (∏ᶜ fun i ↦ (A i).op).Quasicategory :=
      quasicategory_pi_of_factors (fun i ↦ by let := hA i; exact quasicategory_op)
    let eOp := (opEdge (ηProd.component x)).map eA.hom
    have hNatIso : H.map (rightMappingSpacePostcompose
          (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) y)) (opEdge (ηProd.component x)) ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap eA.hom _ _) =
        H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap eA.hom _ _ ≫
          rightMappingSpacePostcompose
            (eA.hom.app (op ⦋0⦌) (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) y))) eOp) := by
      rw [H.map_comp, H.map_comp]
      exact (rightMappingSpacePostcompose_naturality_in_homotopyCategory eA.hom _ _).symm
    have hCompPi (i : ι) : (eOp.map (Pi.π (fun j ↦ (A j).op) i)).edge =
        (opEdge ((η i).component ((Pi.π A i).app (op ⦋0⦌) x))).edge := by
      have h1 : SSet.yonedaEquiv.symm (eOp.map (Pi.π (fun j ↦ (A j).op) i)).edge =
          SSet.yonedaEquiv.symm (opEdge (ηProd.component x)).edge ≫ opFunctor.map (Pi.π A i) := by
        rw [← opPiIso_hom_π A i]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      have h2 : SSet.yonedaEquiv.symm ((opEdge (ηProd.component x)).map (opFunctor.map (Pi.π A i))).edge =
          SSet.yonedaEquiv.symm (opEdge (ηProd.component x)).edge ≫ opFunctor.map (Pi.π A i) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      have h3 : (eOp.map (Pi.π (fun j ↦ (A j).op) i)).edge =
          ((opEdge (ηProd.component x)).map (opFunctor.map (Pi.π A i))).edge :=
        SSet.yonedaEquiv.symm.injective (h1.trans h2.symm)
      rw [h3]
      change (opEdge ((ηProd.component x).map (Pi.π A i))).edge = _
      exact congrArg opObjEquiv.symm (piUnitTransformation_component_pi f g η x i)
    have hPiPost := toKanHomotopyCategory_rightMappingSpacePostcompose_pi (fun i ↦ (A i).op)
      (fun i ↦ by let := hA i; exact quasicategory_op)
      (eA.hom.app (op ⦋0⦌) (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) y))) eOp
    let eMid3 := (rightMappingSpacePiIso (fun i ↦ (A i).op)
      (eA.hom.app (op ⦋0⦌) (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) y)))
      (eA.hom.app (op ⦋0⦌) (opObjEquiv.symm x))).hom ≫
      (Limits.Pi.mapIso (fun i ↦ eqToIso (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
        (hgy i) (hx' i)))).hom
    have hIso3 : iso3.hom = LeanFormalizations.Quasicategories.rightMappingSpaceMap eA.hom _ _ ≫ eMid3 := rfl
    rw [hIso3, ← Category.assoc, H.map_comp, hNatIso, ← H.map_comp, Category.assoc]
    rw [H.map_comp, H.map_comp, hPiPost, ← H.map_comp, ← H.map_comp]
    congr 1
    simp only [eMid3, iso2, opPiRightMappingIso, Iso.trans_hom, Category.assoc]
    congr 1
    rw [← Category.assoc (rightMappingSpacePiIso _ _ _).inv, Iso.inv_hom_id, Category.id_comp]
    apply Pi.hom_ext; intro i
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Limits.Pi.map_π]
    have hMapPi3 := piMapIso_hom_π_local (fun j : ι ↦ eqToIso
        (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace (hgy j) (hx' j))) i
    have hMapPi2 := piMapIso_hom_π_local (fun j : ι ↦ eqToIso
        (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace (hgy j) (hgfx j))) i
    rw [hMapPi3, Limits.Pi.map_π_assoc, reassoc_of% hMapPi2]
    congr 1
    congr 1
    let := hA i; let : (A i).op.Quasicategory := quasicategory_op
    exact rightMappingSpacePostcompose_eqToHom (hgy i) (hgfx i) (hx' i) _ _ (hCompPi i)
  have hPiComp : Limits.Pi.map (fun i ↦ LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map (g i)) (yB i)
        (opObjEquiv.symm ((f i).app (op ⦋0⦌) ((Pi.π A i).app (op ⦋0⦌) x)))) ≫
      Limits.Pi.map (fun i ↦ let := hA i; let : (A i).op.Quasicategory := quasicategory_op;
        rightMappingSpacePostcompose
          (opObjEquiv.symm ((g i).app (op ⦋0⦌) ((Pi.π B i).app (op ⦋0⦌) y)))
          (opEdge ((η i).component ((Pi.π A i).app (op ⦋0⦌) x)))) =
      Limits.Pi.map (fun i ↦ let := hA i;
        (η i).mappingSpaceComparison ((Pi.π A i).app (op ⦋0⦌) x) ((Pi.π B i).app (op ⦋0⦌) y)) := by
    apply Pi.hom_ext; intro i
    rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π,
      Category.assoc]
    rfl
  have hTotal : H.map (ηProd.mappingSpaceComparison x y) ≫ H.map iso3.hom =
      H.map iso1.hom ≫ H.map (Limits.Pi.map (fun i ↦ let := hA i;
        (η i).mappingSpaceComparison ((Pi.π A i).app (op ⦋0⦌) x) ((Pi.π B i).app (op ⦋0⦌) y))) := by
    change H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (Limits.Pi.map g))
      (opObjEquiv.symm y) (opObjEquiv.symm ((Limits.Pi.map f).app (op ⦋0⦌) x)) ≫
      rightMappingSpacePostcompose (opObjEquiv.symm ((Limits.Pi.map g).app (op ⦋0⦌) y))
        (opEdge (ηProd.component x))) ≫ H.map iso3.hom = _
    rw [H.map_comp, Category.assoc, ← H.map_comp _ iso3.hom, hSq2, H.map_comp,
      ← Category.assoc, ← H.map_comp _ iso2.hom, hSq1, H.map_comp, Category.assoc,
      ← H.map_comp, hPiComp]
  have hIso1 : IsIso (H.map iso1.hom) := H.map_isIso iso1.hom
  have hIso3 : IsIso (H.map iso3.hom) := H.map_isIso iso3.hom
  have hCompIso : IsIso (H.map (ηProd.mappingSpaceComparison x y) ≫ H.map iso3.hom) := by
    rw [hTotal]; exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right (H.map (ηProd.mappingSpaceComparison x y)) (H.map iso3.hom)

/-- A product of quasicategory adjunctions is a quasicategory adjunction. -/
theorem LTopProducts.isQuasicategoryLeftAdjoint_piMap {ι : Type v} {A B : ι → SSet.{v}}
    (hA : ∀ i, (A i).Quasicategory) (hB : ∀ i, (B i).Quasicategory)
    (f : ∀ i : ι, A i ⟶ B i) (g : ∀ i : ι, B i ⟶ A i)
    (hAdj : ∀ i : ι, IsQuasicategoryLeftAdjoint (f i) (g i)) :
    IsQuasicategoryLeftAdjoint (Limits.Pi.map f) (Limits.Pi.map g) := by
  let : (∏ᶜ A).Quasicategory := quasicategory_pi_of_factors hA
  let : (∏ᶜ B).Quasicategory := quasicategory_pi_of_factors hB
  have hUnits : ∀ i : ι, ∃ η : AdjunctionUnitTransformation (f i) (g i),
      let := hA i; η.IsUnit := fun i ↦ by
    let := hA i; let := hB i
    exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation (f i) (g i)).1 (hAdj i)
  choose η hη using hUnits
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨piUnitTransformation f g η, piUnit_isUnit_pointwise hA hB f g η hη⟩

/-! ### Products of ∞-topoi (HTT Proposition 6.3.2.1 — object stability) -/

private theorem admitsFiniteColimits_presheaves_op (C : SSet.{u}) :
    AdmitsFiniteColimits (PresheafAmbient.presheaves.{u, u + 1} C).op := by
  apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
  intro K _ p
  have : FunctorToTypes.Small.{u} K := fun d ↦ by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (K.obj d)
    exact small_of_injective (f := fun x ↦ ULift.up.{u} (e x)) fun _ _ h ↦ e.injective (ULift.up.inj h)
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (by intros; rfl)
  obtain ⟨q, hq, hLim⟩ := (exists_limitAndColimitDiagrams_presheaves (p ≫ e.hom)).1
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q ≫ e.inv, ?_⟩, ?_⟩
  · change simplicialLeftConeDiagram.app K ≫ q ≫ e.inv = p
    rw [← Category.assoc, hq, Category.assoc, e.hom_inv_id, Category.comp_id]
  · rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
    have hEq : oppositeLimitConeDiagram (q ≫ e.inv) = oppositeLimitConeDiagram q ≫ opFunctor.map e.inv := by
      dsimp only [oppositeLimitConeDiagram]; rw [Category.assoc, ← opFunctor.map_comp]
    rw [hEq]
    exact (isColimitDiagram_postcomp_iso_iff (oppositeLimitConeDiagram q)
      (opFunctor.mapIso e.symm)).1 ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hLim)

private theorem quasicategory_presheaves (C : SSet.{u}) :
    (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ presheaves C :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (by intros; rfl)
  exact quasicategory_of_iso e.symm

private theorem isKappaContinuousOfSize_pi_conj {ι : Type u}
    {A B : ι → SSet.{u + 1}} {A₀ : SSet.{u + 1}}
    [A₀.Quasicategory] (hA : ∀ i, (A i).Quasicategory)
    (φ : A₀ ≅ ∏ᶜ (fun j : ULift.{u + 1} ι ↦ A j.down))
    (L : ∀ i : ι, A i ⟶ B i) (R : ∀ i : ι, B i ⟶ A i)
    (κ : ι → Cardinal.{u})
    (hCont : ∀ i : ι, IsKappaContinuousOfSize (L i ≫ R i) (κ i)) :
    ∃ κsup : Cardinal.{u},
      IsKappaContinuousOfSize
        ((φ.hom ≫ Limits.Pi.map (fun j : ULift.{u + 1} ι ↦ L j.down)) ≫
          (Limits.Pi.map (fun j : ULift.{u + 1} ι ↦ R j.down) ≫ φ.inv)) κsup := by
  let J := ULift.{u + 1} ι
  let Q := ∏ᶜ (fun j : J ↦ A j.down)
  let : Q.Quasicategory := quasicategory_pi_of_factors (fun j ↦ hA j.down)
  let κsup : Cardinal.{u} := Order.succ (max Cardinal.aleph0.{u} (⨆ i : ι, κ i))
  have hReg : κsup.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hLe (i : ι) : κ i ≤ κsup :=
    (le_trans (le_ciSup Cardinal.bddAbove_of_small i) (le_max_right _ _)).trans (Order.le_succ _)
  have hFiltLe (i : ι) {K : SSet.{u + 1}} (hK : IsKappaFiltered K κsup) :
      IsKappaFiltered K (κ i) :=
    (isKappaFiltered_iff_shared K (κ i)).2
      (((isKappaFiltered_iff_shared K κsup).1 hK).of_le (hCont i).isRegular (hLe i))
  refine ⟨κsup, inferInstance, inferInstance, hReg, ?_, ?_⟩
  · intro K _ hK d
    have hEach (j : J) : ∃ c : simplicialRightCone K ⟶ A j.down,
        simplicialRightConeDiagram.app K ≫ c = d ≫ φ.hom ≫ Pi.π (fun k : J ↦ A k.down) j ∧
          IsColimitDiagram c :=
      (hCont j.down).exists_colimit (hFiltLe j.down hK)
        (d ≫ φ.hom ≫ Pi.π (fun k : J ↦ A k.down) j)
    choose c hc hCol using hEach
    let cQ : simplicialRightCone K ⟶ Q := Pi.lift c
    have hcQ : simplicialRightConeDiagram.app K ≫ cQ = d ≫ φ.hom := by
      apply Pi.hom_ext; intro j
      rw [Category.assoc, Pi.lift_comp_π, hc j, Category.assoc]
    have hColQ : IsColimitDiagram cQ :=
      (isColimitDiagram_pi_iff cQ).2 fun j ↦ by rw [Pi.lift_comp_π]; exact hCol j
    refine ⟨cQ ≫ φ.inv, ?_, ?_⟩
    · rw [← Category.assoc, hcQ, Category.assoc, φ.hom_inv_id, Category.comp_id]
    · exact (isColimitDiagram_postcomp_iso_iff cQ φ.symm).1 hColQ
  · intro K _ hK c hc
    have hColQ : IsColimitDiagram (c ≫ φ.hom) :=
      (isColimitDiagram_postcomp_iso_iff c φ).1 hc
    let Lprod := Limits.Pi.map (fun j : J ↦ L j.down)
    let Rprod := Limits.Pi.map (fun j : J ↦ R j.down)
    have hColEndo : IsColimitDiagram ((c ≫ φ.hom) ≫ Lprod ≫ Rprod) := by
      apply (isColimitDiagram_pi_iff _).2
      intro j
      have hEndoPi : (Lprod ≫ Rprod) ≫ Pi.π (fun k : J ↦ A k.down) j =
          Pi.π (fun k : J ↦ A k.down) j ≫ L j.down ≫ R j.down := by
        dsimp only [Lprod, Rprod]
        rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π, Category.assoc]
      have hConeEq : ((c ≫ φ.hom) ≫ Lprod ≫ Rprod) ≫ Pi.π (fun k : J ↦ A k.down) j =
          ((c ≫ φ.hom) ≫ Pi.π (fun k : J ↦ A k.down) j) ≫ L j.down ≫ R j.down := by
        rw [Category.assoc, hEndoPi, ← Category.assoc]
      rw [hConeEq]
      exact (hCont j.down).preserves_colimit (hFiltLe j.down hK) _
        ((isColimitDiagram_pi_iff (c ≫ φ.hom)).1 hColQ j)
    have hEq : c ≫ (φ.hom ≫ Lprod) ≫ Rprod ≫ φ.inv = ((c ≫ φ.hom) ≫ Lprod ≫ Rprod) ≫ φ.inv := by
      simp only [Category.assoc]
    rw [hEq]
    exact (isColimitDiagram_postcomp_iso_iff _ φ.symm).1 hColEndo

/-- **HTT Proposition 6.3.2.1 (object stability).** A `u`-small product of ∞-topoi in
`SSet.{u + 1}` is again an ∞-topos. -/
theorem LTopProducts.isInfinityTopos_pi {ι : Type u} (X : ι → SSet.{u + 1})
    (hX : ∀ i : ι, IsInfinityTopos.{u, u + 1} (X i)) :
    IsInfinityTopos.{u, u + 1} (∏ᶜ (fun j : ULift.{u + 1} ι ↦ X j.down)) := by
  let J := ULift.{u + 1} ι
  choose C hC L R hAdj hFF hLex κ hCont using hX
  have hQPres (i : ι) : (PresheafAmbient.presheaves.{u, u + 1} (C i)).Quasicategory :=
    quasicategory_presheaves (C i)
  have hQX (i : ι) : (X i).Quasicategory := (hLex i).2.1
  let P : SSet.{u + 1} := ∏ᶜ (fun j : J ↦ X j.down)
  let Q : SSet.{u + 1} := ∏ᶜ (fun j : J ↦ PresheafAmbient.presheaves.{u, u + 1} (C j.down))
  let : P.Quasicategory := quasicategory_pi_of_factors (fun j ↦ hQX j.down)
  let : Q.Quasicategory := quasicategory_pi_of_factors (fun j ↦ hQPres j.down)
  let : (∐ C).Quasicategory := quasicategory_sigma C hC
  let : (PresheafAmbient.presheaves.{u, u + 1} (∐ C)).Quasicategory :=
    quasicategory_presheaves (∐ C)
  let φ : PresheafAmbient.presheaves.{u, u + 1} (∐ C) ≅ Q := presheavesSigmaIsoPi C
  let Lprod : Q ⟶ P := Limits.Pi.map (fun j : J ↦ L j.down)
  let Rprod : P ⟶ Q := Limits.Pi.map (fun j : J ↦ R j.down)
  let Ltot : PresheafAmbient.presheaves.{u, u + 1} (∐ C) ⟶ P := φ.hom ≫ Lprod
  let Rtot : P ⟶ PresheafAmbient.presheaves.{u, u + 1} (∐ C) := Rprod ≫ φ.inv
  refine ⟨∐ C, inferInstance, Ltot, Rtot, ?_, ?_, ?_, ?_⟩
  · have hAdjProd : IsQuasicategoryLeftAdjoint Lprod Rprod :=
      LTopProducts.isQuasicategoryLeftAdjoint_piMap
        (A := fun j : J ↦ PresheafAmbient.presheaves.{u, u + 1} (C j.down))
        (B := fun j : J ↦ X j.down)
        (fun j ↦ hQPres j.down) (fun j ↦ hQX j.down)
        (fun j ↦ L j.down) (fun j ↦ R j.down) (fun j ↦ hAdj j.down)
    have hAdjPhi : IsQuasicategoryLeftAdjoint φ.hom φ.inv :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [φ.hom_inv_id]; exact AreHomotopic.refl _)
        (by rw [φ.inv_hom_id]; exact AreHomotopic.refl _)
    exact isQuasicategoryLeftAdjoint_comp φ.hom Lprod φ.inv Rprod hAdjPhi hAdjProd
  · have hFFProd : SimplicialMap.IsFullyFaithful Rprod :=
      LTopProducts.isFullyFaithful_piMap
        (A := fun j : J ↦ X j.down)
        (B := fun j : J ↦ PresheafAmbient.presheaves.{u, u + 1} (C j.down))
        (fun j ↦ hQX j.down) (fun j ↦ hQPres j.down)
        (fun j ↦ R j.down) (fun j ↦ hFF j.down)
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
    intro x y
    have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      Rprod).1 hFFProd x y
    let e := rightMappingSpaceMapIso φ.symm (Rprod.app (op ⦋0⦌) x) (Rprod.app (op ⦋0⦌) y)
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (Rprod.app (op ⦋0⦌) x) (Rprod.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (Rtot.app (op ⦋0⦌) x) (Rtot.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) e.hom
      (by rw [Category.id_comp, LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]; rfl) h1
  · have hFinQ : AdmitsFiniteColimits Q.op := by
      apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
      intro K _ p
      exact exists_isInfinityLimit_pi p fun j ↦
        admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          (admitsFiniteColimits_presheaves_op (C j.down)) K (p ≫ Pi.π _ j)
    have hLexProd : IsLeftExact Lprod := by
      apply (isLeftExact_iff_preservesFiniteLimitDiagrams hFinQ Lprod).2
      intro K _ q hq
      apply (LTopProducts.isLimitDiagram_pi_iff (q ≫ Lprod)).2
      intro j
      rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc]
      exact (hLex j.down).preservesFiniteLimits K (q ≫ Pi.π _ j) ((LTopProducts.isLimitDiagram_pi_iff q).1 hq j)
    have hLexPhi : IsLeftExact φ.hom := by
      apply (isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_presheaves_op (∐ C)) φ.hom).2
      intro K _ q hq
      apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
      have hEq : oppositeLimitConeDiagram (q ≫ φ.hom) = oppositeLimitConeDiagram q ≫ opFunctor.map φ.hom := by
        dsimp only [oppositeLimitConeDiagram]; rw [Category.assoc, ← opFunctor.map_comp]
      rw [hEq]
      exact (isColimitDiagram_postcomp_iso_iff (oppositeLimitConeDiagram q) (opFunctor.mapIso φ)).1
        ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
    exact hLexPhi.comp hLexProd
  · exact isKappaContinuousOfSize_pi_conj hQPres φ L R κ hCont

/-! ### `LTop` morphism detection for products and HTT Proposition 6.3.2.1 -/

/-- Each projection out of a `u`-small product of quasicategories is an `LTop`-morphism. -/
theorem isLTopMorphism_pi_proj {ι : Type (u + 1)} (X : ι → SSet.{u + 1}) (i : ι) :
    IsLTopMorphism.{u} (Limits.Pi.π X i) :=
  ⟨fun {_} _ c hc ↦ (isColimitDiagram_pi_iff c).1 hc i,
   fun _ _ q hq ↦ (LTopProducts.isLimitDiagram_pi_iff q).1 hq i⟩

/-- A functor into a `u`-small product of quasicategories is an `LTop`-morphism if and only if
each of its coordinates is an `LTop`-morphism. -/
theorem isLTopMorphism_into_pi_iff {ι : Type (u + 1)} {Z : SSet.{u + 1}} (X : ι → SSet.{u + 1})
    (f : Z ⟶ ∏ᶜ X) :
    IsLTopMorphism.{u} f ↔ ∀ i : ι, IsLTopMorphism.{u} (f ≫ Limits.Pi.π X i) := by
  constructor
  · intro hf i
    exact hf.comp (isLTopMorphism_pi_proj X i)
  · intro h
    refine ⟨fun {_} _ c hc ↦ ?_, fun K _ q hq ↦ ?_⟩
    · apply (isColimitDiagram_pi_iff (c ≫ f)).2
      intro i
      rw [Category.assoc]
      exact (h i).1 c hc
    · apply (LTopProducts.isLimitDiagram_pi_iff (q ≫ f)).2
      intro i
      rw [Category.assoc]
      exact (h i).2 K q hq

private def productConeArrow {I : Type (u + 1)} (C : I → SmallQuasicategory.{u + 1})
    {x y : ProductConePoset (ULift.{u + 2} I)} (h : x ≤ y) :
    ((optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).obj x).1 ⟶
      ((optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).obj y).1 :=
  match x, y, h with
  | none, none, _ => 𝟙 _
  | none, some j, _ => Limits.Pi.π (fun k : I ↦ (C k).1) j.down
  | some _, some _, hle => eqToHom (congrArg (fun a : I ↦ (C a).1) (congrArg ULift.down (productConePoset_some_eq hle)))
  | some _, none, hle => (productConePoset_not_some_le_none hle).elim

private theorem isLTopMorphism_productConeArrow {I : Type (u + 1)} (C : I → SmallQuasicategory.{u + 1})
    {x y : ProductConePoset (ULift.{u + 2} I)} (h : x ≤ y) :
    IsLTopMorphism.{u} (productConeArrow C h) := by
  cases x with
  | none =>
    cases y with
    | none => exact isLTopMorphism_id _
    | some j => exact isLTopMorphism_pi_proj (fun k : I ↦ (C k).1) j.down
  | some j =>
    cases y with
    | none => exact (productConePoset_not_some_le_none h).elim
    | some k =>
      have hjk := productConePoset_some_eq h
      subst hjk
      exact isLTopMorphism_id _

private theorem largeCatInfinityProductFunctor_map_eq {I : Type (u + 1)}
    (C : I → SmallQuasicategory.{u + 1}) {x y : ProductConePoset (ULift.{u + 2} I)}
    (h : x ≤ y) :
    (optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).map (homOfLE h) =
      (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv _ _ (productConeArrow C h)) := by
  cases x with
  | none =>
    cases y with
    | none =>
      let X0 : ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
        (optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).obj none
      change 𝟙 X0 = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv X0 X0 (𝟙 X0.1))
      apply (eHomEquiv SSet.{u + 2}).injective
      rw [Equiv.apply_symm_apply, catInfinity.homPointEquiv_id]
      exact eHomEquiv_id SSet.{u + 2} X0
    | some j => rfl
  | some j =>
    cases y with
    | none => exact (productConePoset_not_some_le_none h).elim
    | some k =>
      have hjk := productConePoset_some_eq h
      subst hjk
      let X0 : ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
        (optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).obj (some j)
      change 𝟙 X0 = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv X0 X0 (𝟙 X0.1))
      apply (eHomEquiv SSet.{u + 2}).injective
      rw [Equiv.apply_symm_apply, catInfinity.homPointEquiv_id]
      exact eHomEquiv_id SSet.{u + 2} X0

/-- Every edge of `simplicialLeftCone (nerve (Discrete J))` mapped by
`largeCatInfinityProductCone C` lies in `LTop.{u}` when all factors `C i` are ∞-topoi. -/
private theorem largeCatInfinityProductCone_factors_LTop {ι : Type u}
    (C : ULift.{u + 1} ι → SmallQuasicategory.{u + 1})
    (hC : ∀ i, IsInfinityTopos.{u, u + 1} (C i).1) :
    ∃ qL : simplicialLeftCone (nerve (Discrete (ULift.{u + 2} (ULift.{u + 1} ι)))) ⟶ LTop.{u},
      qL ≫ LTop.{u}.ι = largeCatInfinityProductCone C := by
  let I := ULift.{u + 1} ι
  let J := ULift.{u + 2} I
  let q := largeCatInfinityProductCone C
  let F := optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C
  let P : SmallQuasicategory.{u + 1} :=
    ⟨∏ᶜ (fun i : I ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩
  have hPTopos : IsInfinityTopos.{u, u + 1} P.1 :=
    LTopProducts.isInfinityTopos_pi (fun i : ι ↦ (C (ULift.up i)).1) (fun i ↦ hC (ULift.up i))
  have hToposObj (x : ProductConePoset J) : IsInfinityTopos.{u, u + 1} (F.obj x).1 := by
    cases x with
    | none => exact hPTopos
    | some j => exact hC j.down
  have hVert : ∀ v : (simplicialLeftCone (nerve (Discrete J))) _⦋0⦌,
      q.app (op ⦋0⦌) v ∈ LTop.{u}.obj (op ⦋0⦌) := by
    intro v
    rw [mem_LTop_vertex_iff]
    have hEval : catInfinity.vertexEquiv (q.app (op ⦋0⦌) v) =
        F.obj (((nerveLeftCone (productConeInPoset J)).app (op ⦋0⦌) v).obj 0) :=
      (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [hEval]
    exact hToposObj _
  have hEdge : ∀ e : (simplicialLeftCone (nerve (Discrete J))) _⦋1⦌,
      q.app (op ⦋1⦌) e ∈ LTop.{u}.obj (op ⦋1⦌) := by
    intro e
    let arr : ComposableArrows (ProductConePoset J) 1 :=
      (nerveLeftCone (productConeInPoset J)).app (op ⦋1⦌) e
    have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 0) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (1 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve
            (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋0⦌)
            ((nerve (ProductConePoset J)).δ (1 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 1) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (0 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve
            (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋0⦌)
            ((nerve (ProductConePoset J)).δ (0 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [mem_LTop_edge_iff]
    refine ⟨by rw [hSrc]; exact hToposObj _, by rw [hTgt]; exact hToposObj _, ?_⟩
    have hle : arr.obj 0 ≤ arr.obj 1 := leOfHom (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    let fArr := productConeArrow C hle
    have hEqF : (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)))
        ⟨SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e),
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hSrc,
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hTgt⟩ = fArr := by
      apply (catInfinity.homVertexEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm.injective
      rw [catInfinity.edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
      apply (SSet.unitHomEquiv _).symm.injective
      rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
      have hRHS : (SSet.unitHomEquiv _).symm
          ((catInfinity.homVertexEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm fArr) =
          catInfinity.homPointEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)) fArr := by
        simp [catInfinity.homVertexEquiv]
      rw [hRHS]
      have hY : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e)) =
          ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr) := Equiv.apply_symm_apply _ _
      have hMap := ordinaryChainSimplex_map ((nerveMap F).app (op ⦋1⦌) arr)
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide : (0 : Fin 2) ≤ 1)
      have hFMap : (((nerveMap F).app (op ⦋1⦌) arr).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
          (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv _ _ fArr) := by
        change F.map (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) = _
        have hSub : arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = homOfLE hle :=
          Subsingleton.elim _ _
        rw [hSub]
        exact largeCatInfinityProductFunctor_map_eq C hle
      have hGen : ∀ (G : EnrichedFunctor SSet.{u + 2} (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
          catInfinitySimplicial.{u + 1}) (hG : G = ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr))
          (h0 : G.obj ⟨⟨0⟩⟩ = F.obj (arr.obj 0)) (h1 : G.obj ⟨⟨1⟩⟩ = F.obj (arr.obj 1)),
          RightMappingComparison.homMap (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) G h0 h1 =
            SemiCartesianMonoidalCategory.toUnit _ ≫ catInfinity.homPointEquiv _ _ fArr := by
        rintro G rfl h0 h1
        change (ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ 𝟙 _ = _
        rw [Category.comp_id, hMap, hFMap, Equiv.apply_symm_apply]
      have hHomMap := hGen _ hY (by rw [hY]; rfl) (by rw [hY]; rfl)
      rw [hHomMap, ← Category.assoc,
        show coherentIntervalPathIso.hom ≫ SemiCartesianMonoidalCategory.toUnit _ = 𝟙 (𝟙_ SSet.{u + 2}) from
          SemiCartesianMonoidalCategory.toUnit_unique _ _, Category.id_comp]
    have hEdgeF : catInfinityEdgeFunctor (q.app (op ⦋1⦌) e) =
        eqToHom (congrArg Subtype.val hSrc) ≫ fArr ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
      have h := catInfinity_edgeEquiv_symm_eqToHom (C₀' := F.obj (arr.obj 0))
        (C₁' := F.obj (arr.obj 1)) rfl rfl (q.app (op ⦋1⦌) e) hSrc hTgt
      let ce : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from F.obj (arr.obj 0))
          (F.obj (arr.obj 1)) :=
        ⟨SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e),
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hSrc,
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hTgt⟩
      have h' := congrArg (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)))
        (Subtype.ext h.symm : ce = (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm _)
      rw [Equiv.apply_symm_apply] at h'
      have h'' := h'.symm.trans hEqF
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) h''
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [hEdgeF]
    exact isLTopMorphism_of_eqToHom_both (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm)
      (isLTopMorphism_productConeArrow C hle)
  refine ⟨Subcomplex.lift q (by
    rintro d _ ⟨x, rfl⟩
    cases d with
    | op d =>
      apply isVertexEdgeDetermined_LTop.{u} (q.app (op d) x)
      · intro v
        have := NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ d v).op x
        rw [← this]; exact hVert _
      · intro α
        have := NatTrans.naturality_apply q α.op x
        rw [← this]; exact hEdge _), Subcomplex.lift_ι _ _⟩

/-- **HTT Proposition 6.3.2.1 (existence of products in `LTop`).** The ∞-category `LTop.{u}`
admits all `u`-small products, and every such product has a limit cone preserved by the
inclusion `LTop.{u}.ι : LTop.{u} ⟶ largeCatInfinity.{u}`. -/
theorem exists_preserved_smallProduct_LTop (A : Type (u + 2)) [Small.{u} A]
    (X : A → (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ LTop.{u},
      simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ LTop.{u}.ι) := by
  let e : A ≃ ULift.{u + 2} (ULift.{u + 1} (Shrink.{u} A)) :=
    (equivShrink.{u} A).trans (Equiv.ulift.symm.trans Equiv.ulift.symm)
  let I := ULift.{u + 1} (Shrink.{u} A)
  let J := ULift.{u + 2} I
  let eCat : Discrete A ≌ Discrete J := Discrete.equivalence e
  let eNerve : nerve (Discrete A) ≅ nerve (Discrete J) :=
    { hom := nerveMap eCat.functor
      inv := nerveMap eCat.inverse
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete A)
        funext i; exact Discrete.ext (e.symm_apply_apply (c.obj i).as)
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete J)
        funext i; exact Discrete.ext (e.apply_symm_apply (c.obj i).as) }
  let C : I → SmallQuasicategory.{u + 1} := fun i ↦
    catInfinity.vertexEquiv (LTop.{u}.ι.app (op ⦋0⦌) (X (e.symm (ULift.up i))))
  have hC : ∀ i, IsInfinityTopos.{u, u + 1} (C i).1 := fun i ↦
    (mem_LTop_vertex_iff _).1 (X (e.symm (ULift.up i))).property
  obtain ⟨qJ, hqJ⟩ := largeCatInfinityProductCone_factors_LTop C hC
  let qA : simplicialLeftCone (nerve (Discrete A)) ⟶ LTop.{u} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ qJ
  have hqAIota : qA ≫ LTop.{u}.ι =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫
        largeCatInfinityProductCone C := by
    dsimp only [qA]; rw [Category.assoc, hqJ]
  have hBase : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ qA = discreteDiagram X := by
    apply (cancel_mono LTop.{u}.ι).1
    rw [Category.assoc, hqAIota]
    change (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete A)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom)) ≫
      largeCatInfinityProductCone C = _
    rw [simplicialJoinInr_naturality, Category.assoc]
    change eNerve.hom ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫
      largeCatInfinityProductCone C = _
    rw [largeCatInfinityProductCone_diagram]
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext; intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, ← Category.assoc (discreteNerveVertex A a),
      discreteNerveVertex_comp_discreteDiagram]
    have hV : discreteNerveVertex A a ≫ eNerve.hom = discreteNerveVertex J (e a) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp]; exact ComposableArrows.ext₀ rfl
    rw [hV, discreteNerveVertex_comp_discreteDiagram]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    dsimp only [C]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hLimJ : IsLimitDiagram qJ := by
    let P : SmallQuasicategory.{u + 1} :=
      ⟨∏ᶜ (fun i : I ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩
    have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
        (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ LTop.{u}.ι)) = P := by
      rw [hqJ, largeCatInfinityProductCone_point, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply isLimitDiagram_LTop_of_detection qJ (by rw [hqJ]; exact isLimitDiagram_largeCatInfinityProductCone C)
    intro Z hZ f hf
    apply isLTopMorphism_of_eqToHom_right (congrArg Subtype.val hPt)
    apply (isLTopMorphism_into_pi_iff (fun i : I ↦ (C i).1) _).2
    intro i
    let k : (nerve (Discrete J)) _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up i))
    have hfk := hf k
    have hEdgeEq : leftConeEdge (qJ ≫ LTop.{u}.ι) k =
        ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).val := by
      rw [hqJ]
      exact largeCatInfinityProductCone_edge C k
    have hSrcEq : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k)) =
        SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ LTop.{u}.ι) := by
      rw [hEdgeEq, hqJ, largeCatInfinityProductCone_point]
      have h1 := ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).property.1
      apply catInfinity.vertexEquiv.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).val)) = P
      rw [← SSet.yonedaEquiv_naturality] at h1
      exact h1
    have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k))) = C i := by
      rw [hEdgeEq]
      have h0 := ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).property.2
      rw [← SSet.yonedaEquiv_naturality] at h0
      exact h0
    have hFComp : f ≫ eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (C j).1) i =
        (f ≫ eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq.symm)) ≫
          catInfinityEdgeFunctor (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k))) ≫
          eqToHom (congrArg Subtype.val hTgtEq) := by
      have hFun : catInfinityEdgeFunctor (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k)) =
          eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
          eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (C j).1) i ≫
          eqToHom (congrArg Subtype.val hTgtEq.symm) := by
        have hSymm := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := C i) rfl rfl
          (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k))
          ((congrArg catInfinity.vertexEquiv hSrcEq).trans hPt) hTgtEq
        rw [Equiv.symm_apply_apply] at hSymm
        have hInj := (catInfinity.edgeEquiv P (C i)).symm.injective (Subtype.ext (hSymm.trans hEdgeEq))
        have hRes := congrArg (fun m ↦ eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
          eqToHom (congrArg Subtype.val hPt) ≫ m ≫ eqToHom (congrArg Subtype.val hTgtEq.symm)) hInj
        simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id] using hRes
      rw [hFun]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
    rw [Category.assoc, hFComp]
    exact isLTopMorphism_of_eqToHom_right (congrArg Subtype.val hTgtEq.symm)
      (by simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hfk)
  have hTransport {S : SSet.{u + 2}} (r : simplicialLeftCone (nerve (Discrete J)) ⟶ S)
      (hr : IsLimitDiagram r) :
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ r) := by
    let rA := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ r
    let bA : nerve (Discrete A) ⟶ S := simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ rA
    let bJ : nerve (Discrete J) ⟶ S := simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ r
    have hb : bA = eNerve.hom ≫ bJ := by
      dsimp only [bA, bJ, rA]; rw [← Category.assoc]
      change (simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eNerve.hom)) ≫ r = _
      rw [simplicialJoinInr_naturality, Category.assoc]; rfl
    let hHom : simplicialOvercategory bA ⟶ simplicialOvercategory bJ :=
      (simplicialOvercategoryHomEquiv bJ _).symm
        ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ eNerve.inv) ≫
          (simplicialOvercategoryHomEquiv bA _ (𝟙 _)).val, by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
            (simplicialOvercategoryHomEquiv bA _ (𝟙 _)).property, hb,
            ← Category.assoc, eNerve.inv_hom_id, Category.id_comp]⟩
    let hInv : simplicialOvercategory bJ ⟶ simplicialOvercategory bA :=
      (simplicialOvercategoryHomEquiv bA _).symm
        ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ eNerve.hom) ≫
          (simplicialOvercategoryHomEquiv bJ _ (𝟙 _)).val, by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
            (simplicialOvercategoryHomEquiv bJ _ (𝟙 _)).property, hb]⟩
    let hIso : simplicialOvercategory bA ≅ simplicialOvercategory bJ :=
      { hom := hHom, inv := hInv
        hom_inv_id := by
          apply (simplicialOvercategoryHomEquiv bA _).injective; apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality]; dsimp only [hInv]
          rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hSwap : (hHom ×ₘ 𝟙 (nerve (Discrete A))) ≫ (𝟙 _ ×ₘ eNerve.hom) =
              (𝟙 _ ×ₘ eNerve.hom) ≫ (hHom ×ₘ 𝟙 (nerve (Discrete J))) := by ext <;> simp
          rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hHom]
          rw [Category.comp_id, Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hCancel : (𝟙 (simplicialOvercategory bA) ×ₘ eNerve.hom) ≫
              (𝟙 _ ×ₘ eNerve.inv) = 𝟙 _ := by ext <;> simp
          rw [hCancel, simplicialJoinBifunctor.map_id, Category.id_comp]
        inv_hom_id := by
          apply (simplicialOvercategoryHomEquiv bJ _).injective; apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality]; dsimp only [hHom]
          rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hSwap : (hInv ×ₘ 𝟙 (nerve (Discrete J))) ≫ (𝟙 _ ×ₘ eNerve.inv) =
              (𝟙 _ ×ₘ eNerve.inv) ≫ (hInv ×ₘ 𝟙 (nerve (Discrete A))) := by ext <;> simp
          rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hInv]
          rw [Category.comp_id, Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hCancel : (𝟙 (simplicialOvercategory bJ) ×ₘ eNerve.inv) ≫
              (𝟙 _ ×ₘ eNerve.hom) = 𝟙 _ := by ext <;> simp
          rw [hCancel, simplicialJoinBifunctor.map_id, Category.id_comp] }
    let xJ : (simplicialOvercategory bJ) _⦋0⦌ := (simplicialOvercategoryVertexEquiv bJ).symm ⟨r, rfl⟩
    let xA : (simplicialOvercategory bA) _⦋0⦌ := (simplicialOvercategoryVertexEquiv bA).symm ⟨rA, rfl⟩
    have hMap : hIso.inv.app (op ⦋0⦌) xJ = xA := by
      apply (simplicialOvercategoryVertexEquiv bA).injective; apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val]
      have hY : SSet.yonedaEquiv.symm (hIso.inv.app (op ⦋0⦌) xJ) = SSet.yonedaEquiv.symm xJ ≫ hIso.inv := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hY, simplicialOvercategoryHomEquiv_naturality]; dsimp only [hIso, hInv]
      rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
      have hSwap : (SSet.yonedaEquiv.symm xJ ×ₘ 𝟙 (nerve (Discrete A))) ≫ (𝟙 _ ×ₘ eNerve.hom) =
          (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ (SSet.yonedaEquiv.symm xJ ×ₘ 𝟙 (nerve (Discrete J))) := by
        ext <;> simp
      rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
        Category.comp_id]
      have hxJ : (simplicialOvercategoryHomEquiv bJ Δ[0] (SSet.yonedaEquiv.symm xJ)).val = r := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hxA : (simplicialOvercategoryHomEquiv bA Δ[0] (SSet.yonedaEquiv.symm xA)).val = rA := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hxJ, hxA]
    have hLimJ' : IsFinal (simplicialOvercategory bJ) xJ :=
      (isInfinityLimit_iff_isLimitDiagram bJ xJ).2 (by rw [Equiv.apply_symm_apply]; exact hr)
    have hLimA : IsFinal (simplicialOvercategory bA) xA := by
      rw [← hMap]; exact IsFinal.map_iso hLimJ' hIso.symm
    have hRes := (isInfinityLimit_iff_isLimitDiagram bA xA).1 hLimA
    rwa [Equiv.apply_symm_apply] at hRes
  refine ⟨qA, hBase, hTransport qJ hLimJ, ?_⟩
  rw [hqAIota]
  exact hTransport (largeCatInfinityProductCone C) (isLimitDiagram_largeCatInfinityProductCone C)

/-- **HTT Proposition 6.3.2.1 (part 1).** The ∞-category `LTop.{u}` admits all `u`-small products. -/
theorem admitsSmallProducts_LTop :
    AdmitsSmallProducts.{u, u + 2} (LTop.{u} : SSet.{u + 2}) := by
  intro A _ X
  obtain ⟨q, hBase, hLim, _⟩ := exists_preserved_smallProduct_LTop A X
  exact ⟨q, hBase, hLim⟩

/-- **HTT Proposition 6.3.2.1 (part 2).** The inclusion `LTop.{u}.ι : LTop.{u} ⟶ largeCatInfinity.{u}`
preserves all `u`-small products. -/
theorem preservesSmallProducts_LTop_ι :
    PreservesSmallProducts.{u, u + 2} LTop.{u}.ι := by
  intro A _ q hq
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop.{u}
  let X : A → (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := fun a ↦
    SSet.yonedaEquiv (discreteNerveVertex A a ≫ simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q)
  have hBaseEq : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X := by
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext; intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, discreteNerveVertex_comp_discreteDiagram]
    dsimp only [X]
    rw [Category.assoc, Equiv.symm_apply_apply]
  obtain ⟨q₁, hBase₁, hLim₁, hLim₁Iota⟩ := exists_preserved_smallProduct_LTop A X
  exact isLimitDiagram_postcomp_of_exists_preserved_limit LTop.{u}.ι
    (hBase₁.trans hBaseEq.symm) hLim₁ hq hLim₁Iota

end

end HigherToposTheory
