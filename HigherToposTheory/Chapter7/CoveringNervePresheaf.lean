module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter1.OrderedSimplex
public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange

/-!
# Covering Nerve Simplicial Presheaves and Projective Cofibrancy (HTT §7.1.3)

Formalization of **HTT §7.1.3** (`7.1.3.2`–`7.1.3.11`; April 9, 2017,
[PDF pp. 713–715](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=713),
printed pp. 695–697):

- **Definition `7.1.3.2` & Remarks `7.1.3.3`–`7.1.3.4`**:
  - `coveringNervePresheaf s : Bᵒᵖ ⥤ SSet.{u}`: for a preorder `B`, a linearly ordered set `U`,
    and a map `s : U → B`, sends `V : B` to the ordered simplex `orderedSimplex { u : U // V ≤ s u }`,
    equipped with the canonical monomorphism `coveringNerveSubConstant s` into the constant
    presheaf `Δ^U`.
  - `representableSimplicialPresheaf U₀` (`χ_{U₀}`) and `sieveSimplicialPresheaf 𝒮 h𝒮` (`χ_𝒮`):
    the discrete characteristic simplicial presheaves taking value `Δ[0]` on `V ≤ U₀` (resp.
    `V ∈ 𝒮`) and `∅` otherwise.
- **Example `7.1.3.5`**: `coveringNervePresheaf_isInitial_of_isEmpty` (`U = ∅ ⇒ N_U` is initial).
- **Example `7.1.3.6`**: `coveringNervePresheaf_punit_iso` (`U = {U₀} ⇒ N_U ≅ χ_{U₀}`).
- **Proposition `7.1.3.7`**: For `[SemilatticeInf B]` and an order-preserving injection
  `p : U ↪o U'` with `s' ∘ p = s`, `coveringNervePresheaf_map p hcomm : N_U ⟶ N_{U'}` is a
  projective cofibration (`projectiveCofibration_coveringNervePresheaf_map` for the Kan–Quillen
  model structure `simplicialKanQuillenModel`, and `projectiveCofibration_coveringNervePresheaf_map_of_boundaryCofib`
  for any model structure on `SSet.{u}` in which boundary inclusions `∂Δ[n] ⟶ Δ[n]` are
  cofibrations).
- **Corollary `7.1.3.8`**: `projectiveCofibrant_coveringNervePresheaf` (`⊥ ⟶ N_U` is a projective
  cofibration, i.e., `N_U` is projectively cofibrant).
- **Corollary `7.1.3.9`**: For any sieve `𝒮 : Set B` (`IsLowerSet 𝒮`) equipped with a linear
  ordering, `diagramWeakEquivalence_coveringNerveToSieve` proves that the canonical map
  `coveringNerveToSieve 𝒮 h𝒮 : N_𝒮 ⟶ χ_𝒮` is a pointwise weak equivalence in
  `diagramWeakEquivalences Bᵒᵖ SSet.{u}`.
- **Notation `7.1.3.10` & Remark `7.1.3.11`**: `coveringNerveEval F s : SSet.{u}` defines
  `F(U) = Map_A(N_U, F)`, and `coveringNerveEval_punit_iso` proves `F({U₀}) ≅ F(U₀)`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory
open MorphismProperty Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories

universe v u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Kan–Quillen model structure on `SSet.{u}` -/

open scoped SSet.modelCategoryQuillen in
/-- The Kan–Quillen model category structure on `SSet.{u}`, with monomorphisms as cofibrations,
Kan fibrations as fibrations, and geometric weak homotopy equivalences
(`simplicialGeometricWeakEquivalences`) as weak equivalences. Defined as an explicit `def` rather
than a global instance so it does not collide with other model structures on `SSet`. -/
@[instance_reducible]
def simplicialKanQuillenModel : ModelCategory SSet.{u} := by
  letI : CategoryWithWeakEquivalences SSet.{u} := ⟨simplicialGeometricWeakEquivalences⟩
  have : (weakEquivalences SSet.{u}).HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hC : cofibrations SSet.{u} = monomorphisms _ := modelCategoryQuillen.cofibrations_eq
  have hF : fibrations SSet.{u} = modelCategoryQuillen.J.rlp := modelCategoryQuillen.fibrations_eq
  have hTC : trivialCofibrations SSet.{u} = anodyneExtensions := by
    rw [trivialCofibrations, hC]
    ext X Y f
    exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences f).symm
  have hTF : trivialFibrations SSet.{u} = trivialKanFibrations := by
    change trivialFibrations SSet.{u} = modelCategoryQuillen.I.rlp
    rw [← rlp_monomorphisms]
    ext X Y f
    rw [mem_trivialFibrations_iff, weakEquivalence_iff]
    refine ⟨fun ⟨hf, hw⟩ ↦ by
      let := hf
      exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).2 hw,
      fun hp ↦ ?_⟩
    let : Fibration f := (modelCategoryQuillen.fibration_iff f).2
      (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ hp)
    exact ⟨inferInstance,
      (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).1 hp⟩
  letI : IsWeakFactorizationSystem (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) := by
    rw [hTC, hF, anodyneExtensions_eq_llp_rlp]
    exact ⟨rlp_llp_rlp _, rfl, inferInstance⟩
  letI : IsWeakFactorizationSystem (cofibrations SSet.{u}) (trivialFibrations SSet.{u}) := by
    rw [hC, hTF]
    exact ⟨rlp_monomorphisms, trivialKanFibrations_llp_eq_monomorphisms, inferInstance⟩
  exact ModelCategory.mk' _

theorem simplicialKanQuillenModel_cofibrations :
    @cofibrations SSet.{u} _ simplicialKanQuillenModel.categoryWithCofibrations =
      monomorphisms SSet.{u} :=
  SSet.modelCategoryQuillen.cofibrations_eq

theorem simplicialKanQuillenModel_fibrations :
    @fibrations SSet.{u} _ simplicialKanQuillenModel.categoryWithFibrations =
      SSet.modelCategoryQuillen.J.rlp :=
  SSet.modelCategoryQuillen.fibrations_eq

theorem simplicialKanQuillenModel_weakEquivalences :
    @weakEquivalences SSet.{u} _ simplicialKanQuillenModel.categoryWithWeakEquivalences =
      simplicialGeometricWeakEquivalences.{u} := by
  rfl

theorem simplicialKanQuillenModel_boundary_cofibration (n : ℕ) :
    letI := simplicialKanQuillenModel.{u}
    Cofibration (SSet.boundary.{u} n).ι := by
  let := simplicialKanQuillenModel.{u}
  rw [cofibration_iff, simplicialKanQuillenModel_cofibrations]
  exact monomorphisms.infer_property _

/-! ### Section 2: Characteristic presheaves and covering nerve presheaf `N_U` (HTT 7.1.3.2–7.1.3.6) -/

/-- **HTT §7.1.3 (characteristic presheaf `χ_𝒮` of a sieve).** For a preorder `B` and a lower set
`𝒮 : Set B`, `sieveSimplicialPresheaf 𝒮 h𝒮 : Bᵒᵖ ⥤ SSet.{u}` takes value `Δ[0]` (discrete
singleton) at `V ∈ 𝒮` and `∅` at `V ∉ 𝒮`. -/
@[expose]
def sieveSimplicialPresheaf {B : Type u} [Preorder B] (𝒮 : Set B) (h𝒮 : IsLowerSet 𝒮) :
    Bᵒᵖ ⥤ SSet.{u} where
  obj V :=
    { obj _ := ULift.{u} (PLift (V.unop ∈ 𝒮))
      map _ := 𝟙 _ }
  map {V₂ V₁} f :=
    { app _ := TypeCat.ofHom fun x ↦ ULift.up (PLift.up (h𝒮 (leOfHom f.unop) x.down.down))
      naturality _ _ _ := by ext x; rfl }
  map_id _ := by
    ext n x
    rfl
  map_comp _ _ := by
    ext n x
    rfl

/-- **HTT §7.1.3 (representable characteristic presheaf `χ_{U₀}`).** For `U₀ : B`,
`representableSimplicialPresheaf U₀ : Bᵒᵖ ⥤ SSet.{u}` takes value `Δ[0]` at `V ≤ U₀` and `∅`
otherwise. -/
@[expose]
def representableSimplicialPresheaf {B : Type u} [Preorder B] (U₀ : B) : Bᵒᵖ ⥤ SSet.{u} :=
  sieveSimplicialPresheaf (Set.Iic U₀) (fun _ _ hle hU ↦ hle.trans hU)

/-- **HTT Definition 7.1.3.2.** Given a preorder `B`, a linearly ordered set `U`, and a map
`s : U → B`, the covering nerve simplicial presheaf `N_U : Bᵒᵖ ⥤ SSet.{u}` sends `V : B` to the
ordered simplex `orderedSimplex { u : U // V ≤ s u }`. -/
@[expose]
def coveringNervePresheaf {B : Type u} [Preorder B] {U : Type u} [LinearOrder U]
    (s : U → B) : Bᵒᵖ ⥤ SSet.{u} where
  obj V := orderedSimplex { u : U // V.unop ≤ s u }
  map {V₂ V₁} f :=
    let g : { u : U // V₂.unop ≤ s u } →o { u : U // V₁.unop ≤ s u } :=
      ⟨fun x ↦ ⟨x.1, (leOfHom f.unop).trans x.2⟩, fun _ _ h ↦ h⟩
    nerveMap g.monotone.functor
  map_id _ := by
    ext n x i
    rfl
  map_comp _ _ := by
    ext n x i
    rfl

/-- Helper: evaluate a simplex of `coveringNervePresheaf s` at `V : Bᵒᵖ` as a monotone map into
`{ u : U // V.unop ≤ s u }`. -/
theorem coveringNervePresheaf_map_apply {B : Type u} [Preorder B] {U : Type u} [LinearOrder U]
    (s : U → B) {V₂ V₁ : Bᵒᵖ} (f : V₂ ⟶ V₁) (n : SimplexCategory)
    (x : ((coveringNervePresheaf s).obj V₂).obj (op n)) (i : Fin (n.len + 1)) :
    (orderedSimplexEquiv n (((coveringNervePresheaf s).map f).app (op n) x) i).1 =
      (orderedSimplexEquiv n x i).1 :=
  rfl

/-- **HTT Definition 7.1.3.2 (inclusion into the constant presheaf `Δ^U`).** `N_U` embeds as a
subpresheaf of the constant simplicial presheaf `(Functor.const Bᵒᵖ).obj (orderedSimplex U)`. -/
@[expose]
def coveringNerveSubConstant {B : Type u} [Preorder B] {U : Type u} [LinearOrder U]
    (s : U → B) :
    coveringNervePresheaf s ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex U) where
  app V :=
    let g : { u : U // V.unop ≤ s u } →o U := ⟨Subtype.val, fun _ _ h ↦ h⟩
    nerveMap g.monotone.functor
  naturality _ _ _ := by
    ext n x
    rfl

theorem coveringNerveSubConstant_app_apply {B : Type u} [Preorder B] {U : Type u} [LinearOrder U]
    (s : U → B) (V : Bᵒᵖ) (n : SimplexCategory)
    (x : ((coveringNervePresheaf s).obj V).obj (op n)) (i : Fin (n.len + 1)) :
    orderedSimplexEquiv n (((coveringNerveSubConstant s).app V).app (op n) x) i =
      (orderedSimplexEquiv n x i).1 :=
  rfl

instance mono_coveringNerveSubConstant {B : Type u} [Preorder B] {U : Type u} [LinearOrder U]
    (s : U → B) : Mono (coveringNerveSubConstant s) := by
  have hApp (V : Bᵒᵖ) : Mono ((coveringNerveSubConstant s).app V) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y hxy
    apply (orderedSimplexEquiv n.unop).injective
    ext i
    exact congrArg (fun z ↦ orderedSimplexEquiv n.unop z i) hxy
  exact NatTrans.mono_of_mono_app (coveringNerveSubConstant s)

/-- Functoriality of `coveringNervePresheaf` along an order-preserving map `p : U →o U'` with
`s' ∘ p = s` (HTT Remark `7.1.3.3` & Proposition `7.1.3.7`). -/
@[expose]
def coveringNervePresheaf_map {B : Type u} [Preorder B] {U U' : Type u}
    [LinearOrder U] [LinearOrder U'] {s : U → B} {s' : U' → B}
    (p : U →o U') (hcomm : ∀ u, s' (p u) = s u) :
    coveringNervePresheaf s ⟶ coveringNervePresheaf s' where
  app V :=
    let g : { u : U // V.unop ≤ s u } →o { u : U' // V.unop ≤ s' u } :=
      ⟨fun x ↦ ⟨p x.1, by rw [hcomm]; exact x.2⟩, fun _ _ h ↦ p.monotone h⟩
    nerveMap g.monotone.functor
  naturality _ _ _ := by
    ext n x
    rfl

theorem coveringNervePresheaf_map_app_apply {B : Type u} [Preorder B] {U U' : Type u}
    [LinearOrder U] [LinearOrder U'] {s : U → B} {s' : U' → B}
    (p : U →o U') (hcomm : ∀ u, s' (p u) = s u) (V : Bᵒᵖ) (n : SimplexCategory)
    (x : ((coveringNervePresheaf s).obj V).obj (op n)) (i : Fin (n.len + 1)) :
    (orderedSimplexEquiv n (((coveringNervePresheaf_map p hcomm).app V).app (op n) x) i).1 =
      p (orderedSimplexEquiv n x i).1 :=
  rfl

/-- **HTT Example 7.1.3.5.** When `U` is empty, `coveringNervePresheaf s` is an initial simplicial
presheaf (`N_∅ ≅ ⊥`). -/
@[expose]
def coveringNervePresheaf_isInitial_of_isEmpty {B : Type u} [Preorder B] {U : Type u}
    [LinearOrder U] [hU : IsEmpty U] (s : U → B) :
    IsInitial (coveringNervePresheaf s) :=
  IsInitial.ofUniqueHom
    (fun F ↦
      { app V :=
          { app n := TypeCat.ofHom fun x ↦ (hU.false (orderedSimplexEquiv n.unop x 0).1).elim
            naturality _ _ _ := by
              ext x
              exact (hU.false (orderedSimplexEquiv _ x 0).1).elim }
        naturality _ _ _ := by
          ext n x
          exact (hU.false (orderedSimplexEquiv n.unop x 0).1).elim })
    (fun _ _ ↦ by
      ext V n x
      exact (hU.false (orderedSimplexEquiv n.unop x 0).1).elim)

/-- **HTT Example 7.1.3.6.** When `U = PUnit` with `s () = U₀`, `coveringNervePresheaf s` is
isomorphic to the representable characteristic presheaf `χ_{U₀}` (`representableSimplicialPresheaf U₀`). -/
@[expose]
def coveringNervePresheaf_punit_iso {B : Type u} [Preorder B] (U₀ : B) :
    coveringNervePresheaf (fun _ : PUnit.{u + 1} ↦ U₀) ≅ representableSimplicialPresheaf U₀ where
  hom :=
    { app V :=
        { app n := TypeCat.ofHom fun x ↦ ULift.up (PLift.up (orderedSimplexEquiv n.unop x 0).2)
          naturality _ _ _ := by ext x; rfl }
      naturality _ _ _ := by ext n x; rfl }
  inv :=
    { app V :=
        { app n := TypeCat.ofHom fun h ↦
            (orderedSimplexEquiv n.unop).symm ⟨fun _ ↦ ⟨PUnit.unit, h.down.down⟩, fun _ _ _ ↦ le_rfl⟩
          naturality _ _ _ := by
            ext x
            rfl }
      naturality _ _ _ := by
        ext n x
        rfl }
  hom_inv_id := by
    ext V n x
    rfl
  inv_hom_id := by
    ext V n x
    rfl

/-! ### Section 3: Projective cofibrancy (HTT Proposition 7.1.3.7 & Corollary 7.1.3.8) -/

/-- Helper: given a monotone map `α : Fin (m + 1) →o U'` whose image has cardinality `n + 1`,
factors `α` uniquely as `(im.orderEmbOfFin hCard) ∘ β` for a surjective monotone map
`β : Fin (m + 1) →o Fin (n + 1)`. -/
private def factorThroughOrderEmb {U' : Type u} [LinearOrder U'] {m n : ℕ}
    (α : Fin (m + 1) →o U')
    (hCard : (Finset.univ.image α).card = n + 1) :
    Fin (m + 1) →o Fin (n + 1) :=
  let e : Fin (n + 1) ↪o U' := (Finset.univ.image α).orderEmbOfFin hCard
  have hMem (i : Fin (m + 1)) : ∃ j : Fin (n + 1), e j = α i := by
    have hIn : α i ∈ (Finset.univ.image α : Set U') :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem α (Finset.mem_univ i))
    rw [← Finset.range_orderEmbOfFin (Finset.univ.image α) hCard] at hIn
    exact Set.mem_range.mp hIn
  ⟨fun i ↦ (hMem i).choose, fun i₁ i₂ hle ↦ by
    rw [← e.le_iff_le]
    rw [(hMem i₁).choose_spec, (hMem i₂).choose_spec]
    exact α.monotone hle⟩

private theorem factorThroughOrderEmb_comp {U' : Type u} [LinearOrder U'] {m n : ℕ}
    (α : Fin (m + 1) →o U') (hCard : (Finset.univ.image α).card = n + 1) (i : Fin (m + 1)) :
    ((Finset.univ.image α).orderEmbOfFin hCard) (factorThroughOrderEmb α hCard i) = α i := by
  dsimp only [factorThroughOrderEmb, OrderHom.coe_mk]
  exact (show ∃ j : Fin (n + 1),
    ((Finset.univ.image α).orderEmbOfFin hCard) j = α i from by
      have hIn : α i ∈ (Finset.univ.image α : Set U') :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem α (Finset.mem_univ i))
      rw [← Finset.range_orderEmbOfFin (Finset.univ.image α) hCard] at hIn
      exact Set.mem_range.mp hIn).choose_spec

/-- **HTT Proposition 7.1.3.7 (model-independent form).** For any semilattice `B` (`SemilatticeInf B`),
any `ModelCategory SSet.{u}` in which boundary inclusions `∂Δ[n] ⟶ Δ[n]` are cofibrations, and any
order-preserving injection `p : U ↪o U'` with `s' ∘ p = s`, the induced map
`coveringNervePresheaf_map p.toOrderHom hcomm : N_U ⟶ N_{U'}` lies in
`projectiveCofibrations Bᵒᵖ SSet.{u}`. -/
theorem projectiveCofibration_coveringNervePresheaf_map_of_boundaryCofib
    {B : Type u} [SemilatticeInf B] [ModelCategory SSet.{u}]
    (hBdryCof : ∀ n : ℕ, Cofibration (SSet.boundary.{u} n).ι)
    {U U' : Type u} [LinearOrder U] [LinearOrder U']
    {s : U → B} {s' : U' → B}
    (p : U ↪o U') (hcomm : ∀ u, s' (p u) = s u) :
    projectiveCofibrations Bᵒᵖ SSet.{u} (coveringNervePresheaf_map p.toOrderHom hcomm) := by
  classical
  -- Unpack the left lifting property against any projective trivial fibration `q : E ⟶ Y`:
  intro E Y q ⟨hqFib, hqWE⟩
  have hqLift (V : B) (n : ℕ) : HasLiftingProperty (SSet.boundary.{u} n).ι (q.app (op V)) := by
    have hFib : Fibration (q.app (op V)) := (projectiveFibrations_iff q).1 hqFib (op V)
    have hWE : WeakEquivalence (q.app (op V)) := (diagramWeakEquivalences_iff q).1 hqWE (op V)
    have hCof : Cofibration (SSet.boundary.{u} n).ι := hBdryCof n
    exact inferInstance
  constructor
  intro top bot sq
  -- Define the filtration predicate `InStage k V n x`:
  -- `k = 0`: every vertex of `x` lies in `Set.range p`;
  -- `k > 0`: every vertex of `x` lies in `Set.range p`, OR `|image(x)| ≤ k`.
  let verts {V : Bᵒᵖ} {m : SimplexCategory}
      (x : ((coveringNervePresheaf s').obj V).obj (op m)) : Finset U' :=
    Finset.univ.image fun i : Fin (m.len + 1) ↦ (orderedSimplexEquiv m x i).1
  let InStage (k : ℕ) {V : Bᵒᵖ} {m : SimplexCategory}
      (x : ((coveringNervePresheaf s').obj V).obj (op m)) : Prop :=
    (∀ u ∈ verts x, u ∈ Set.range p) ∨ (verts x).card ≤ k
  have hInStage_map {k : ℕ} {V₂ V₁ : Bᵒᵖ} (f : V₂ ⟶ V₁) {m : SimplexCategory}
      (x : ((coveringNervePresheaf s').obj V₂).obj (op m)) (hx : InStage k x) :
      InStage k (((coveringNervePresheaf s').map f).app (op m) x) := by
    have hEq : verts (((coveringNervePresheaf s').map f).app (op m) x) = verts x := rfl
    simpa only [InStage, hEq] using hx
  have hInStage_simp {k : ℕ} {V : Bᵒᵖ} {m₁ m₂ : SimplexCategory} (f : m₁ ⟶ m₂)
      (x : ((coveringNervePresheaf s').obj V).obj (op m₂)) (hx : InStage k x) :
      InStage k (((coveringNervePresheaf s').obj V).map f.op x) := by
    have hSub : verts (((coveringNervePresheaf s').obj V).map f.op x) ⊆ verts x := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨f.toOrderHom i, Finset.mem_univ _, rfl⟩
    rcases hx with hRange | hCard
    · exact Or.inl fun u hu ↦ hRange u (hSub hu)
    · exact Or.inr ((Finset.card_le_card hSub).trans hCard)
  have hInStage_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {V : Bᵒᵖ} {m : SimplexCategory}
      (x : ((coveringNervePresheaf s').obj V).obj (op m)) (hx : InStage k₁ x) :
      InStage k₂ x :=
    hx.imp_right fun h ↦ h.trans hk
  have hInStage_dim {V : Bᵒᵖ} {m : SimplexCategory}
      (x : ((coveringNervePresheaf s').obj V).obj (op m)) :
      InStage (m.len + 1) x :=
    Or.inr ((Finset.card_image_le).trans (by simp))
  -- A partial lift at stage `k` assigns `val V m x ∈ (E.obj V).obj (op m)` for `InStage k x`,
  -- compatible with simplicial maps, presheaf restriction, `top` on stage 0, and `q` with `bot`.
  let PartialLift (k : ℕ) : Type u :=
    { val : ∀ (V : Bᵒᵖ) (m : SimplexCategory)
          (x : ((coveringNervePresheaf s').obj V).obj (op m)),
          InStage k x → (E.obj V).obj (op m) //
      (∀ (V : Bᵒᵖ) (m₁ m₂ : SimplexCategory) (f : m₁ ⟶ m₂)
          (x : ((coveringNervePresheaf s').obj V).obj (op m₂)) (hx : InStage k x),
          (E.obj V).map f.op (val V m₂ x hx) =
            val V m₁ (((coveringNervePresheaf s').obj V).map f.op x) (hInStage_simp f x hx)) ∧
      (∀ (V₂ V₁ : Bᵒᵖ) (f : V₂ ⟶ V₁) (m : SimplexCategory)
          (x : ((coveringNervePresheaf s').obj V₂).obj (op m)) (hx : InStage k x),
          ((E.map f).app (op m)) (val V₂ m x hx) =
            val V₁ m (((coveringNervePresheaf s').map f).app (op m) x) (hInStage_map f x hx)) ∧
      (∀ (V : Bᵒᵖ) (m : SimplexCategory) (x : ((coveringNervePresheaf s).obj V).obj (op m)),
          val V m (((coveringNervePresheaf_map p.toOrderHom hcomm).app V).app (op m) x)
            (Or.inl fun u hu ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
              exact ⟨(orderedSimplexEquiv m x i).1, rfl⟩) =
            ((top.app V).app (op m)) x) ∧
      (∀ (V : Bᵒᵖ) (m : SimplexCategory)
          (x : ((coveringNervePresheaf s').obj V).obj (op m)) (hx : InStage k x),
          ((q.app V).app (op m)) (val V m x hx) = ((bot.app V).app (op m)) x) }
  -- Stage 0 partial lift from `top`:
  have hStage0 : PartialLift 0 := by
    have hPre {V : Bᵒᵖ} {m : SimplexCategory}
        (x : ((coveringNervePresheaf s').obj V).obj (op m)) (hx : InStage 0 x) :
        ∃ y : ((coveringNervePresheaf s).obj V).obj (op m),
          ((coveringNervePresheaf_map p.toOrderHom hcomm).app V).app (op m) y = x := by
      have hAll : ∀ i : Fin (m.len + 1), ∃ u : U, p u = (orderedSimplexEquiv m x i).1 := by
        intro i
        rcases hx with hRange | hCard0
        · exact hRange _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        · have hPos : 0 < (verts x).card :=
            Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
          omega
      choose u hu using hAll
      let α : Fin (m.len + 1) →o { a : U // V.unop ≤ s a } :=
        ⟨fun i ↦ ⟨u i, by rw [← hcomm, hu i]; exact (orderedSimplexEquiv m x i).2⟩,
         fun i₁ i₂ hle ↦ by
          change u i₁ ≤ u i₂
          rw [← p.le_iff_le, hu i₁, hu i₂]
          exact (orderedSimplexEquiv m x).monotone hle⟩
      refine ⟨(orderedSimplexEquiv m).symm α, ?_⟩
      apply (orderedSimplexEquiv m).injective
      ext i
      change p (u i) = (orderedSimplexEquiv m x i).1
      exact hu i
    have hInj {V : Bᵒᵖ} {m : SimplexCategory} :
        Function.Injective (((coveringNervePresheaf_map p.toOrderHom hcomm).app V).app (op m)) := by
      intro y₁ y₂ hEq
      apply (orderedSimplexEquiv m).injective
      ext i
      exact p.injective (congrArg (fun z ↦ (orderedSimplexEquiv m z i).1) hEq)
    refine ⟨fun V m x hx ↦ ((top.app V).app (op m)) (hPre x hx).choose, ?_, ?_, ?_, ?_⟩
    · intro V m₁ m₂ f x hx
      have hMapEq : ((coveringNervePresheaf s).obj V).map f.op (hPre x hx).choose =
          (hPre (((coveringNervePresheaf s').obj V).map f.op x) (hInStage_simp f x hx)).choose := by
        apply hInj
        rw [(hPre _ (hInStage_simp f x hx)).choose_spec]
        have hNat := ConcreteCategory.congr_hom
          (((coveringNervePresheaf_map p.toOrderHom hcomm).app V).naturality f.op)
          (hPre x hx).choose
        simpa only [types_comp_apply, (hPre x hx).choose_spec] using hNat
      have hTopNat := ConcreteCategory.congr_hom ((top.app V).naturality f.op)
        (hPre x hx).choose
      simpa only [types_comp_apply, hMapEq] using hTopNat.symm
    · intro V₂ V₁ f m x hx
      have hMapEq : (((coveringNervePresheaf s).map f).app (op m)) (hPre x hx).choose =
          (hPre (((coveringNervePresheaf s').map f).app (op m) x) (hInStage_map f x hx)).choose := by
        apply hInj
        rw [(hPre _ (hInStage_map f x hx)).choose_spec]
        have hNat := ConcreteCategory.congr_hom
          (NatTrans.congr_app ((coveringNervePresheaf_map p.toOrderHom hcomm).naturality f) (op m))
          (hPre x hx).choose
        simpa only [NatTrans.comp_app, types_comp_apply, (hPre x hx).choose_spec] using hNat
      have hTopNat := ConcreteCategory.congr_hom
        (NatTrans.congr_app (top.naturality f) (op m)) (hPre x hx).choose
      simpa only [NatTrans.comp_app, types_comp_apply, hMapEq] using hTopNat.symm
    · intro V m x
      have hx0 : InStage 0 (((coveringNervePresheaf_map p.toOrderHom hcomm).app V).app (op m) x) :=
        Or.inl fun u hu ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact ⟨(orderedSimplexEquiv m x i).1, rfl⟩
      have hEq : (hPre (((coveringNervePresheaf_map p.toOrderHom hcomm).app V).app (op m) x) hx0).choose = x :=
        hInj (hPre _ hx0).choose_spec
      dsimp only
      rw [hEq]
    · intro V m x hx
      have hSq := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.w V) (op m))
        (hPre x hx).choose
      simpa only [NatTrans.comp_app, types_comp_apply, (hPre x hx).choose_spec] using hSq
  -- Inductive extension step: `PartialLift n → PartialLift (n + 1)` agreeing on stage `n`.
  have hStep (n : ℕ) (L : PartialLift n) :
      ∃ L' : PartialLift (n + 1),
        ∀ (V : Bᵒᵖ) (m : SimplexCategory)
          (x : ((coveringNervePresheaf s').obj V).obj (op m)) (hx : InStage n x),
          L'.1 V m x (hInStage_mono (Nat.le_succ n) x hx) = L.1 V m x hx := by
    -- For every `(n + 1)`-element finset `T : Finset U'` with `T.card = n + 1`, let
    -- `U_T = T.inf' _ s' ∈ B` and pick a diagonal lift `g_T : Δ[n] ⟶ E.obj (op U_T)`
    -- extending `L` on `∂Δ[n]` and projecting to `bot` on `Δ[n]`:
    let Nondeg : Type u := { T : Finset U' // T.card = n + 1 }
    let UT (T : Nondeg) : B := T.1.inf' (Finset.card_pos.mp (by omega)) s'
    have hUT_le (T : Nondeg) (u : U') (hu : u ∈ T.1) : UT T ≤ s' u :=
      Finset.inf'_le s' hu
    have hLe_UT (T : Nondeg) {V : B} (h : ∀ u ∈ T.1, V ≤ s' u) : V ≤ UT T :=
      (Finset.le_inf'_iff _ _).2 h
    -- Canonical `m`-simplex of `N_{U'}(UT T)` associated to `α : Δ[n] _⦋m⦌`:
    let canonSimp (T : Nondeg) (m : SimplexCategory) (α : (Δ[n] : SSet.{u}).obj (op m)) :
        ((coveringNervePresheaf s').obj (op (UT T))).obj (op m) :=
      (orderedSimplexEquiv m).symm
        ⟨fun i ↦ ⟨(T.1.orderEmbOfFin T.2) (stdSimplex.asOrderHom α i),
          hUT_le T _ (Finset.orderEmbOfFin_mem T.1 T.2 _)⟩,
         fun i₁ i₂ hle ↦ (T.1.orderEmbOfFin T.2).monotone ((stdSimplex.asOrderHom α).monotone hle)⟩
    have hCanonMap (T : Nondeg) {m₁ m₂ : SimplexCategory} (f : m₁ ⟶ m₂)
        (α : (Δ[n] : SSet.{u}).obj (op m₂)) :
        ((coveringNervePresheaf s').obj (op (UT T))).map f.op (canonSimp T m₂ α) =
          canonSimp T m₁ ((Δ[n] : SSet.{u}).map f.op α) := by
      apply (orderedSimplexEquiv m₁).injective
      ext i
      rfl
    have hBdryInStage (T : Nondeg) (m : SimplexCategory)
        (α : ((SSet.boundary.{u} n : SSet.{u})).obj (op m)) :
        InStage n (canonSimp T m α.1) := by
      right
      have hNotSurj : ¬ Function.Surjective (stdSimplex.asOrderHom α.1) := α.2
      rw [Function.Surjective] at hNotSurj
      push Not at hNotSurj
      obtain ⟨j₀, hj₀⟩ := hNotSurj
      have hSub : verts (canonSimp T m α.1) ⊆ T.1.erase ((T.1.orderEmbOfFin T.2) j₀) := by
        intro u hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem T.1 T.2 _⟩
        intro hEq
        exact hj₀ i ((T.1.orderEmbOfFin T.2).injective hEq)
      have hCardErase : (T.1.erase ((T.1.orderEmbOfFin T.2) j₀)).card = n := by
        rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem T.1 T.2 j₀), T.2]
        omega
      exact (Finset.card_le_card hSub).trans hCardErase.le
    have hLiftT (T : Nondeg) :
        ∃ g : (Δ[n] : SSet.{u}) ⟶ E.obj (op (UT T)),
          (∀ (m : SimplexCategory) (α : ((SSet.boundary.{u} n : SSet.{u})).obj (op m)),
            g.app (op m) α.1 = L.1 (op (UT T)) m (canonSimp T m α.1) (hBdryInStage T m α)) ∧
          (∀ (m : SimplexCategory) (α : (Δ[n] : SSet.{u}).obj (op m)),
            (q.app (op (UT T))).app (op m) (g.app (op m) α) =
              (bot.app (op (UT T))).app (op m) (canonSimp T m α)) := by
      let topT : (SSet.boundary.{u} n : SSet.{u}) ⟶ E.obj (op (UT T)) :=
        { app m := TypeCat.ofHom fun α ↦ L.1 (op (UT T)) m.unop (canonSimp T m.unop α.1)
            (hBdryInStage T m.unop α)
          naturality m₂ m₁ f := by
            ext α
            change L.1 (op (UT T)) m₁.unop (canonSimp T m₁.unop (((Δ[n] : SSet.{u}).map f.unop.op) α.1)) _ =
              (E.obj (op (UT T))).map f.unop.op (L.1 (op (UT T)) m₂.unop (canonSimp T m₂.unop α.1) _)
            rw [L.2.1 (op (UT T)) m₁.unop m₂.unop f.unop (canonSimp T m₂.unop α.1)]
            have hCongr : ∀ {x₁ x₂ : ((coveringNervePresheaf s').obj (op (UT T))).obj (op m₁.unop)}
                (h1 : InStage n x₁) (h2 : InStage n x₂), x₁ = x₂ →
                L.1 (op (UT T)) m₁.unop x₁ h1 = L.1 (op (UT T)) m₁.unop x₂ h2 := by
              rintro x _ h1 h2 rfl
              rfl
            exact hCongr _ _ (hCanonMap T f.unop α.1).symm }
      let botT : (Δ[n] : SSet.{u}) ⟶ Y.obj (op (UT T)) :=
        { app m := TypeCat.ofHom fun α ↦ (bot.app (op (UT T))).app m (canonSimp T m.unop α)
          naturality m₂ m₁ f := by
            ext α
            have hNat := ConcreteCategory.congr_hom
              ((bot.app (op (UT T))).naturality f) (canonSimp T m₂.unop α)
            simp only [types_comp_apply] at hNat
            change (bot.app (op (UT T))).app m₁ (canonSimp T m₁.unop (((Δ[n] : SSet.{u}).map f.unop.op) α)) =
              (Y.obj (op (UT T))).map f ((bot.app (op (UT T))).app m₂ (canonSimp T m₂.unop α))
            rw [← hCanonMap T f.unop α]
            exact hNat }
      have hSqT : CommSq topT (SSet.boundary.{u} n).ι (q.app (op (UT T))) botT := ⟨by
        ext m α
        exact L.2.2.2.2 (op (UT T)) m.unop (canonSimp T m.unop α.1) (hBdryInStage T m.unop α)⟩
      obtain ⟨l⟩ := ((hqLift (UT T) n).sq_hasLift hSqT).exists_lift
      refine ⟨l.l, fun m α ↦ ?_, fun m α ↦ ?_⟩
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op m)) α
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_right (op m)) α
    choose g hgTop hgBot using hLiftT
    -- Define `val' V m x hx` by case split on `InStage n x`:
    let val' (V : Bᵒᵖ) (m : SimplexCategory)
        (x : ((coveringNervePresheaf s').obj V).obj (op m)) (hx : InStage (n + 1) x) :
        (E.obj V).obj (op m) :=
      if hOld : InStage n x then
        L.1 V m x hOld
      else
        have hCard : (verts x).card = n + 1 := by
          rcases hx with hR | hLe
          · exact (hOld (Or.inl hR)).elim
          · have hNotLe : ¬ (verts x).card ≤ n := fun h ↦ hOld (Or.inr h)
            omega
        let T : Nondeg := ⟨verts x, hCard⟩
        have hVLe : V.unop ≤ UT T := hLe_UT T fun u hu ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact (orderedSimplexEquiv m x i).2
        let αOrder : Fin (m.len + 1) →o U' :=
          ⟨fun i ↦ (orderedSimplexEquiv m x i).1,
           fun i₁ i₂ hle ↦ (orderedSimplexEquiv m x).monotone hle⟩
        let β : (Δ[n] : SSet.{u}).obj (op m) :=
          stdSimplex.objMk (factorThroughOrderEmb αOrder hCard)
        ((E.map (homOfLE hVLe).op).app (op m)) ((g T).app (op m) β)
    -- Helper: in the `¬ InStage n x` branch, restricting `canonSimp T m β` along `V ≤ UT T` recovers `x`:
    have hCanonRecover {V : Bᵒᵖ} {m : SimplexCategory}
        (x : ((coveringNervePresheaf s').obj V).obj (op m))
        (hCard : (verts x).card = n + 1) :
        let T : Nondeg := ⟨verts x, hCard⟩
        let hVLe : V.unop ≤ UT T := hLe_UT T fun u hu ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact (orderedSimplexEquiv m x i).2
        let αOrder : Fin (m.len + 1) →o U' :=
          ⟨fun i ↦ (orderedSimplexEquiv m x i).1,
           fun i₁ i₂ hle ↦ (orderedSimplexEquiv m x).monotone hle⟩
        let β : (Δ[n] : SSet.{u}).obj (op m) :=
          stdSimplex.objMk (factorThroughOrderEmb αOrder hCard)
        ((coveringNervePresheaf s').map (homOfLE hVLe).op).app (op m) (canonSimp T m β) = x := by
      intro T hVLe αOrder β
      apply (orderedSimplexEquiv m).injective
      ext i
      change ((T.1.orderEmbOfFin T.2) (factorThroughOrderEmb αOrder hCard i)) =
        (orderedSimplexEquiv m x i).1
      exact factorThroughOrderEmb_comp αOrder hCard i
    refine ⟨⟨val', ?_, ?_, ?_, ?_⟩, fun V m x hx ↦ by simp only [val', hx, ↓reduceDIte]⟩
    · -- Simplicial compatibility:
      intro V m₁ m₂ f x hx
      by_cases hOld : InStage n x
      · have hOld' : InStage n (((coveringNervePresheaf s').obj V).map f.op x) :=
          hInStage_simp f x hOld
        simp only [val', hOld, hOld', ↓reduceDIte]
        exact L.2.1 V m₁ m₂ f x hOld
      · have hCard : (verts x).card = n + 1 := by
          rcases hx with hR | hLe
          · exact (hOld (Or.inl hR)).elim
          · have hNotLe : ¬ (verts x).card ≤ n := fun h ↦ hOld (Or.inr h)
            omega
        let T : Nondeg := ⟨verts x, hCard⟩
        have hVLe : V.unop ≤ UT T := hLe_UT T fun u hu ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact (orderedSimplexEquiv m₂ x i).2
        let αOrder : Fin (m₂.len + 1) →o U' :=
          ⟨fun i ↦ (orderedSimplexEquiv m₂ x i).1,
           fun i₁ i₂ hle ↦ (orderedSimplexEquiv m₂ x).monotone hle⟩
        let β : (Δ[n] : SSet.{u}).obj (op m₂) :=
          stdSimplex.objMk (factorThroughOrderEmb αOrder hCard)
        have hLhs : (E.obj V).map f.op (val' V m₂ x hx) =
            ((E.map (homOfLE hVLe).op).app (op m₁))
              ((g T).app (op m₁) ((Δ[n] : SSet.{u}).map f.op β)) := by
          simp only [val', hOld, ↓reduceDIte]
          have hENat := ConcreteCategory.congr_hom
            ((E.map (homOfLE hVLe).op).naturality f.op) ((g T).app (op m₂) β)
          have hGNat := ConcreteCategory.congr_hom ((g T).naturality f.op) β
          simp only [types_comp_apply] at hENat hGNat
          change (E.obj V).map f.op (((E.map (homOfLE hVLe).op).app (op m₂)) ((g T).app (op m₂) β)) = _
          rw [← hENat, ← hGNat]
        rw [hLhs]
        let x' := ((coveringNervePresheaf s').obj V).map f.op x
        by_cases hOld' : InStage n x'
        · -- `x'` dropped to stage `n`, so `Δ[n].map f.op β` lies in `∂Δ[n]`:
          have hNotSurj : ¬ Function.Surjective (stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map f.op β)) := by
            intro hSurj
            have hVertsEq : verts x' = verts x := by
              apply Finset.Subset.antisymm
              · intro u hu
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
                exact Finset.mem_image.mpr ⟨f.toOrderHom i, Finset.mem_univ _, rfl⟩
              · intro u hu
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
                let j := factorThroughOrderEmb αOrder hCard i
                obtain ⟨i', hi'⟩ := hSurj j
                refine Finset.mem_image.mpr ⟨i', Finset.mem_univ _, ?_⟩
                change (orderedSimplexEquiv m₂ x (f.toOrderHom i')).1 = (orderedSimplexEquiv m₂ x i).1
                have h1 := factorThroughOrderEmb_comp αOrder hCard (f.toOrderHom i')
                have h2 := factorThroughOrderEmb_comp αOrder hCard i
                have hjEq : factorThroughOrderEmb αOrder hCard (f.toOrderHom i') = j := hi'
                rw [hjEq] at h1
                exact h1.symm.trans h2
            exact hOld (by simpa only [InStage, hVertsEq] using hOld')
          let βBdry : ((SSet.boundary.{u} n : SSet.{u})).obj (op m₁) :=
            ⟨(Δ[n] : SSet.{u}).map f.op β, hNotSurj⟩
          rw [hgTop T m₁ βBdry]
          rw [L.2.2.1 (op (UT T)) V (homOfLE hVLe).op m₁ (canonSimp T m₁ βBdry.1)]
          change _ = val' V m₁ x' (hInStage_simp f x hx)
          simp only [val', hOld', ↓reduceDIte]
          have hCongr : ∀ {x₁ x₂ : ((coveringNervePresheaf s').obj V).obj (op m₁)}
              (h1 : InStage n x₁) (h2 : InStage n x₂), x₁ = x₂ →
              L.1 V m₁ x₁ h1 = L.1 V m₁ x₂ h2 := by
            rintro a _ h1 h2 rfl
            rfl
          apply hCongr
          have hRec := hCanonRecover x hCard
          have hMapRec := congrArg (((coveringNervePresheaf s').obj V).map f.op) hRec
          have hNat := ConcreteCategory.congr_hom
            (((coveringNervePresheaf s').map (homOfLE hVLe).op).naturality f.op) (canonSimp T m₂ β)
          simp only [types_comp_apply] at hNat
          change ((coveringNervePresheaf s').map (homOfLE hVLe).op).app (op m₁)
            (canonSimp T m₁ ((Δ[n] : SSet.{u}).map f.op β)) = x'
          rw [← hCanonMap T f β]
          exact hNat.trans hMapRec
        · -- `x'` stayed outside stage `n`, so `verts x' = verts x` and same `T` and `β' = Δ[n].map f.op β`:
          have hCard' : (verts x').card = n + 1 := by
            rcases hInStage_simp f x hx with hR | hLe
            · exact (hOld' (Or.inl hR)).elim
            · change (verts x').card ≤ n + 1 at hLe
              have hNotLe : ¬ (verts x').card ≤ n := fun h ↦ hOld' (Or.inr h)
              omega
          have hSubVerts : verts x' ⊆ verts x := by
            intro u hu
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
            exact Finset.mem_image.mpr ⟨f.toOrderHom i, Finset.mem_univ _, rfl⟩
          have hVertsEq : verts x' = verts x :=
            Finset.eq_of_subset_of_card_le hSubVerts (by omega)
          have hTEq : (⟨verts x', hCard'⟩ : Nondeg) = T := Subtype.ext hVertsEq
          let αOrder' : Fin (m₁.len + 1) →o U' :=
            ⟨fun i ↦ (orderedSimplexEquiv m₁ x' i).1,
             fun i₁ i₂ hle ↦ (orderedSimplexEquiv m₁ x').monotone hle⟩
          have hβEq : stdSimplex.objMk (factorThroughOrderEmb αOrder' hCard') =
              (Δ[n] : SSet.{u}).map f.op β := by
            apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext
            apply OrderHom.ext
            funext i
            apply (T.1.orderEmbOfFin T.2).injective
            have hEmbEq : (T.1.orderEmbOfFin T.2) = ((verts x').orderEmbOfFin hCard') := by
              congr 1
              exact hVertsEq.symm
            calc
              (T.1.orderEmbOfFin T.2) ((factorThroughOrderEmb αOrder' hCard') i)
                  = ((verts x').orderEmbOfFin hCard') ((factorThroughOrderEmb αOrder' hCard') i) := by
                      rw [hEmbEq]
              _ = αOrder' i := factorThroughOrderEmb_comp αOrder' hCard' i
              _ = αOrder (f.toOrderHom i) := rfl
              _ = (T.1.orderEmbOfFin T.2) (factorThroughOrderEmb αOrder hCard (f.toOrderHom i)) :=
                    (factorThroughOrderEmb_comp αOrder hCard (f.toOrderHom i)).symm
          change _ = val' V m₁ x' (hInStage_simp f x hx)
          simp only [val', hOld', ↓reduceDIte]
          rw [← hβEq]
          have hCongrT : ∀ (T₁ T₂ : Nondeg) (h1 : V.unop ≤ UT T₁) (h2 : V.unop ≤ UT T₂)
              (b : (Δ[n] : SSet.{u}).obj (op m₁)), T₁ = T₂ →
              ((E.map (homOfLE h1).op).app (op m₁)) ((g T₁).app (op m₁) b) =
                ((E.map (homOfLE h2).op).app (op m₁)) ((g T₂).app (op m₁) b) := by
            rintro T₁ _ h1 h2 b rfl
            rfl
          exact hCongrT T ⟨verts x', hCard'⟩ hVLe _ _ hTEq.symm
    · -- Presheaf naturality in `f : V₂ ⟶ V₁`:
      intro V₂ V₁ f m x hx
      have hVertsEq : verts (((coveringNervePresheaf s').map f).app (op m) x) = verts x := rfl
      by_cases hOld : InStage n x
      · have hOld' : InStage n (((coveringNervePresheaf s').map f).app (op m) x) :=
          hInStage_map f x hOld
        simp only [val', hOld, hOld', ↓reduceDIte]
        exact L.2.2.1 V₂ V₁ f m x hOld
      · have hOld' : ¬ InStage n (((coveringNervePresheaf s').map f).app (op m) x) := by
          simpa only [InStage, hVertsEq] using hOld
        simp only [val', hOld, hOld', ↓reduceDIte]
        have hCard : (verts x).card = n + 1 := by
          rcases hx with hR | hLe
          · exact (hOld (Or.inl hR)).elim
          · have hNotLe : ¬ (verts x).card ≤ n := fun h ↦ hOld (Or.inr h)
            omega
        let T : Nondeg := ⟨verts x, hCard⟩
        have hV₂Le : V₂.unop ≤ UT T := hLe_UT T fun u hu ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact (orderedSimplexEquiv m x i).2
        have hV₁Le : V₁.unop ≤ UT T := (leOfHom f.unop).trans hV₂Le
        have hComp : (homOfLE hV₂Le).op ≫ f = (homOfLE hV₁Le).op := Subsingleton.elim _ _
        have hEMap : (E.map (homOfLE hV₂Le).op).app (op m) ≫ (E.map f).app (op m) =
            (E.map (homOfLE hV₁Le).op).app (op m) := by
          rw [← NatTrans.comp_app, ← E.map_comp, hComp]
        exact ConcreteCategory.congr_hom hEMap _
    · -- Agreement with `top` on `N_U`:
      intro V m x
      have hIn0 : InStage n (((coveringNervePresheaf_map p.toOrderHom hcomm).app V).app (op m) x) :=
        Or.inl fun u hu ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact ⟨(orderedSimplexEquiv m x i).1, rfl⟩
      simp only [val', hIn0, ↓reduceDIte]
      exact L.2.2.2.1 V m x
    · -- Compatibility with `q` and `bot`:
      intro V m x hx
      by_cases hOld : InStage n x
      · simp only [val', hOld, ↓reduceDIte]
        exact L.2.2.2.2 V m x hOld
      · simp only [val', hOld, ↓reduceDIte]
        have hCard : (verts x).card = n + 1 := by
          rcases hx with hR | hLe
          · exact (hOld (Or.inl hR)).elim
          · have hNotLe : ¬ (verts x).card ≤ n := fun h ↦ hOld (Or.inr h)
            omega
        let T : Nondeg := ⟨verts x, hCard⟩
        have hVLe : V.unop ≤ UT T := hLe_UT T fun u hu ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact (orderedSimplexEquiv m x i).2
        let αOrder : Fin (m.len + 1) →o U' :=
          ⟨fun i ↦ (orderedSimplexEquiv m x i).1,
           fun i₁ i₂ hle ↦ (orderedSimplexEquiv m x).monotone hle⟩
        let β : (Δ[n] : SSet.{u}).obj (op m) :=
          stdSimplex.objMk (factorThroughOrderEmb αOrder hCard)
        have hqNat := ConcreteCategory.congr_hom
          (NatTrans.congr_app (q.naturality (homOfLE hVLe).op) (op m)) ((g T).app (op m) β)
        have hBotNat := ConcreteCategory.congr_hom
          (NatTrans.congr_app (bot.naturality (homOfLE hVLe).op) (op m)) (canonSimp T m β)
        simp only [NatTrans.comp_app, types_comp_apply] at hqNat hBotNat
        change ((q.app V).app (op m)) (((E.map (homOfLE hVLe).op).app (op m)) ((g T).app (op m) β)) =
          ((bot.app V).app (op m)) x
        rw [← hCanonRecover x hCard]
        calc
          ((q.app V).app (op m)) (((E.map (homOfLE hVLe).op).app (op m)) ((g T).app (op m) β))
              = ((Y.map (homOfLE hVLe).op).app (op m))
                  (((q.app (op (UT T))).app (op m)) ((g T).app (op m) β)) := hqNat
          _ = ((Y.map (homOfLE hVLe).op).app (op m))
                (((bot.app (op (UT T))).app (op m)) (canonSimp T m β)) := by rw [hgBot T m β]
          _ = ((bot.app V).app (op m))
                (((coveringNervePresheaf s').map (homOfLE hVLe).op).app (op m) (canonSimp T m β)) :=
                hBotNat.symm
  -- Build the compatible sequence `seq : ∀ k : ℕ, PartialLift k`:
  let seq : ∀ k : ℕ, PartialLift k := fun k ↦
    Nat.recOn k hStage0 fun n L ↦ (hStep n L).choose
  have hSeqAgree : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (V : Bᵒᵖ) (m : SimplexCategory)
      (x : ((coveringNervePresheaf s').obj V).obj (op m)) (hx : InStage k₁ x),
      (seq k₂).1 V m x (hInStage_mono hk x hx) = (seq k₁).1 V m x hx := by
    intro k₁ k₂ hk
    induction hk with
    | refl => intro _ _ _ _; rfl
    | @step k hle ih =>
      intro V m x hx
      exact ((hStep k (seq k)).choose_spec V m x (hInStage_mono hle x hx)).trans (ih V m x hx)
  -- Assemble the global diagonal lift `lift : N_{U'} ⟶ E`:
  let lift : coveringNervePresheaf s' ⟶ E :=
    { app V :=
        { app m := TypeCat.ofHom fun x ↦ (seq (m.unop.len + 1)).1 V m.unop x (hInStage_dim x)
          naturality m₂ m₁ f := by
            ext x
            let k := max (m₁.unop.len + 1) (m₂.unop.len + 1)
            have h1 : m₁.unop.len + 1 ≤ k := le_max_left _ _
            have h2 : m₂.unop.len + 1 ≤ k := le_max_right _ _
            change (seq (m₁.unop.len + 1)).1 V m₁.unop (((coveringNervePresheaf s').obj V).map f.unop.op x)
                (hInStage_dim _) =
              (E.obj V).map f.unop.op ((seq (m₂.unop.len + 1)).1 V m₂.unop x (hInStage_dim x))
            rw [← hSeqAgree h2 V m₂.unop x (hInStage_dim x),
              (seq k).2.1 V m₁.unop m₂.unop f.unop x (hInStage_mono h2 x (hInStage_dim x)),
              hSeqAgree h1 V m₁.unop (((coveringNervePresheaf s').obj V).map f.unop.op x) (hInStage_dim _)] }
      naturality V₂ V₁ f := by
        ext m x
        exact ((seq (m.unop.len + 1)).2.2.1 V₂ V₁ f m.unop x (hInStage_dim x)).symm }
  exact ⟨⟨{
    l := lift
    fac_left := by
      ext V m x
      exact (seq (m.unop.len + 1)).2.2.2.1 V m.unop x
    fac_right := by
      ext V m x
      exact (seq (m.unop.len + 1)).2.2.2.2 V m.unop x (hInStage_dim x) }⟩⟩

/-- **HTT Proposition 7.1.3.7 (Kan–Quillen projective cofibration).** For a semilattice `B`
(`SemilatticeInf B`) and an order-preserving injection `p : U ↪o U'` with `s' ∘ p = s`, the
induced morphism `coveringNervePresheaf_map p.toOrderHom hcomm : N_U ⟶ N_{U'}` is a projective
cofibration in `Bᵒᵖ ⥤ SSet.{u}` with respect to `simplicialKanQuillenModel`. -/
theorem projectiveCofibration_coveringNervePresheaf_map
    {B : Type u} [SemilatticeInf B] {U U' : Type u} [LinearOrder U] [LinearOrder U']
    {s : U → B} {s' : U' → B}
    (p : U ↪o U') (hcomm : ∀ u, s' (p u) = s u) :
    letI := simplicialKanQuillenModel.{u}
    projectiveCofibrations Bᵒᵖ SSet.{u} (coveringNervePresheaf_map p.toOrderHom hcomm) := by
  let := simplicialKanQuillenModel.{u}
  exact projectiveCofibration_coveringNervePresheaf_map_of_boundaryCofib
    simplicialKanQuillenModel_boundary_cofibration p hcomm

/-- **HTT Corollary 7.1.3.8.** For any semilattice `B` (`SemilatticeInf B`), linearly ordered set
`U`, and map `s : U → B`, the simplicial presheaf `coveringNervePresheaf s` is projectively
cofibrant (i.e., the unique map from any initial object `⊥ ⟶ N_U` is a projective cofibration). -/
theorem projectiveCofibrant_coveringNervePresheaf
    {B : Type u} [SemilatticeInf B] {U : Type u} [LinearOrder U]
    (s : U → B) {I : Bᵒᵖ ⥤ SSet.{u}} (hI : IsInitial I) :
    letI := simplicialKanQuillenModel.{u}
    projectiveCofibrations Bᵒᵖ SSet.{u} (hI.to (coveringNervePresheaf s)) := by
  let := simplicialKanQuillenModel.{u}
  let sEmpty : PEmpty.{u + 1} → B := fun a ↦ a.elim
  let pEmpty : PEmpty.{u + 1} ↪o U :=
    ⟨⟨PEmpty.elim, fun a _ _ ↦ a.elim⟩, fun {a} _ ↦ a.elim⟩
  have hEmptyInit : IsInitial (coveringNervePresheaf sEmpty) :=
    coveringNervePresheaf_isInitial_of_isEmpty sEmpty
  let e : I ≅ coveringNervePresheaf sEmpty :=
    hI.uniqueUpToIso hEmptyInit
  have hFac : hI.to (coveringNervePresheaf s) =
      e.hom ≫ coveringNervePresheaf_map (s := sEmpty) (s' := s) pEmpty.toOrderHom (fun a ↦ a.elim) :=
    hI.hom_ext _ _
  rw [hFac]
  have hCof : projectiveCofibrations Bᵒᵖ SSet.{u}
      (coveringNervePresheaf_map (s := sEmpty) (s' := s) pEmpty.toOrderHom (fun a ↦ a.elim)) :=
    projectiveCofibration_coveringNervePresheaf_map (s := sEmpty) (s' := s) pEmpty (fun a ↦ a.elim)
  intro E Y q hq
  have : HasLiftingProperty
      (coveringNervePresheaf_map (s := sEmpty) (s' := s) pEmpty.toOrderHom (fun a ↦ a.elim)) q :=
    hCof q hq
  have : IsIso e.hom := e.isIso_hom
  infer_instance

/-! ### Section 4: Weak equivalence `N_𝒮 ⟶ χ_𝒮` for sieves (HTT Corollary 7.1.3.9) -/

/-- Canonical comparison morphism `N_𝒮 ⟶ χ_𝒮` for a sieve `𝒮 : Set B` (`IsLowerSet 𝒮`) equipped
with a linear ordering `[LinearOrder 𝒮]`. -/
@[expose]
def coveringNerveToSieve {B : Type u} [Preorder B] (𝒮 : Set B) (h𝒮 : IsLowerSet 𝒮)
    [LinearOrder 𝒮] :
    coveringNervePresheaf (Subtype.val : 𝒮 → B) ⟶ sieveSimplicialPresheaf 𝒮 h𝒮 where
  app V :=
    { app n := TypeCat.ofHom fun x ↦
        ULift.up (PLift.up (h𝒮 (orderedSimplexEquiv n.unop x 0).2 (orderedSimplexEquiv n.unop x 0).1.2))
      naturality _ _ _ := by ext x; rfl }
  naturality _ _ _ := by ext n x; rfl

/-- Uniqueness of the comparison morphism `N_𝒮 ⟶ χ_𝒮` (HTT Corollary 7.1.3.9): since `χ_𝒮` takes
subsingleton values at every object and simplex dimension, `coveringNerveToSieve 𝒮 h𝒮` is the
unique morphism `N_𝒮 ⟶ χ_𝒮`. -/
theorem coveringNerveToSieve_unique {B : Type u} [Preorder B] (𝒮 : Set B) (h𝒮 : IsLowerSet 𝒮)
    [LinearOrder 𝒮]
    (f : coveringNervePresheaf (Subtype.val : 𝒮 → B) ⟶ sieveSimplicialPresheaf 𝒮 h𝒮) :
    f = coveringNerveToSieve 𝒮 h𝒮 := by
  ext V n x
  rfl

/-- Helper: every nonempty linearly ordered set `I : Type u` has a weakly contractible nerve
`orderedSimplex I` (via the 2-step zigzag `1 ← (· ⊓ v₀) → const v₀`). -/
theorem isWeaklyContractible_orderedSimplex {I : Type u} [LinearOrder I] [hI : Nonempty I] :
    IsWeaklyContractible (orderedSimplex I) := by
  let v₀ : I := hI.some
  let minFun : I ⥤ I := (OrderHom.monotone ⟨fun a ↦ min a v₀, fun _ _ h ↦ min_le_min_right v₀ h⟩).functor
  let α₁ : minFun ⟶ 𝟭 I :=
    { app a := homOfLE (min_le_left a v₀)
      naturality _ _ _ := Subsingleton.elim _ _ }
  let α₂ : minFun ⟶ (Functor.const I).obj v₀ :=
    { app a := homOfLE (min_le_right a v₀)
      naturality _ _ _ := Subsingleton.elim _ _ }
  have hZig : Zigzag (𝟭 I) ((Functor.const I).obj v₀) :=
    Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (Zag.of_inv α₁))
      (Relation.ReflTransGen.single (Zag.of_hom α₂))
  exact isWeaklyContractible_nerve_of_zigzag_const v₀ hZig

/-- **HTT Corollary 7.1.3.9.** For any sieve `𝒮 : Set B` (`IsLowerSet 𝒮`) equipped with a linear
ordering, the canonical morphism `coveringNerveToSieve 𝒮 h𝒮 : N_𝒮 ⟶ χ_𝒮` is a weak equivalence
of simplicial presheaves (`diagramWeakEquivalences Bᵒᵖ SSet.{u}` for `simplicialKanQuillenModel`). -/
theorem diagramWeakEquivalence_coveringNerveToSieve {B : Type u} [Preorder B]
    (𝒮 : Set B) (h𝒮 : IsLowerSet 𝒮) [LinearOrder 𝒮] :
    letI := simplicialKanQuillenModel.{u}
    diagramWeakEquivalences Bᵒᵖ SSet.{u} (coveringNerveToSieve 𝒮 h𝒮) := by
  let := simplicialKanQuillenModel.{u}
  rw [diagramWeakEquivalences_iff]
  intro V
  rw [weakEquivalence_iff, simplicialKanQuillenModel_weakEquivalences]
  by_cases hV : V.unop ∈ 𝒮
  · -- `V ∈ 𝒮`: `N_𝒮(V)` is the nerve of a nonempty linear order (containing `V`), while `χ_𝒮(V) ≅ Δ[0]`.
    have : Nonempty { u : 𝒮 // V.unop ≤ u.1 } := ⟨⟨⟨V.unop, hV⟩, le_rfl⟩⟩
    have hContr : IsWeaklyContractible ((coveringNervePresheaf (Subtype.val : 𝒮 → B)).obj V) :=
      isWeaklyContractible_orderedSimplex
    let eTerm : (sieveSimplicialPresheaf 𝒮 h𝒮).obj V ≅ (Δ[0] : SSet.{u}) :=
      { hom :=
          { app n := TypeCat.ofHom fun _ ↦ stdSimplex.objMk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
            naturality _ _ _ := by ext _; rfl }
        inv :=
          { app n := TypeCat.ofHom fun _ ↦ ULift.up (PLift.up hV)
            naturality _ _ _ := by ext _; rfl }
        hom_inv_id := by ext n x; rfl
        inv_hom_id := by ext }
    have hComp : (coveringNerveToSieve 𝒮 h𝒮).app V ≫ eTerm.hom =
        SSet.stdSimplex.isTerminalObj₀.from _ :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have hWComp : simplicialGeometricWeakEquivalences
        ((coveringNerveToSieve 𝒮 h𝒮).app V ≫ eTerm.hom) := by
      rw [hComp]
      exact hContr
    have : IsIso eTerm.hom := eTerm.isIso_hom
    exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eTerm.hom).1 hWComp
  · -- `V ∉ 𝒮`: both `N_𝒮(V)` and `χ_𝒮(V)` are empty, so `(coveringNerveToSieve 𝒮 h𝒮).app V` is an iso.
    have hIso : IsIso ((coveringNerveToSieve 𝒮 h𝒮).app V) := by
      refine ⟨
        { app n := TypeCat.ofHom fun x ↦ (hV x.down.down).elim
          naturality _ _ _ := by ext x; exact (hV x.down.down).elim },
        by
          ext n x
          exact (hV (h𝒮 (orderedSimplexEquiv n.unop x 0).2 (orderedSimplexEquiv n.unop x 0).1.2)).elim,
        by
          ext n x
          exact (hV x.down.down).elim⟩
    exact simplicialGeometricWeakEquivalences.of_isIso _

/-! ### Section 5: Simplicial evaluation `F(U) = Map_A(N_U, F)` (HTT Notation 7.1.3.10 & Remark 7.1.3.11) -/

/-- Objectwise tensor product `(P ⊗ K)(V) = P(V) ⊗ K` of a diagram `P : C ⥤ SSet.{u}` with a
simplicial set `K : SSet.{u}`. For the simplicial presheaves of HTT §7.1.3 take `C = Bᵒᵖ`. -/
@[expose]
def presheafTensor {C : Type u} [Category.{v} C] (P : C ⥤ SSet.{u}) (K : SSet.{u}) :
    C ⥤ SSet.{u} where
  obj V := P.obj V ⊗ K
  map f := P.map f ▷ K
  map_id V := by simp
  map_comp f g := by simp [Functor.map_comp, MonoidalCategory.comp_whiskerRight]

/-- Action on the simplicial-set factor of `presheafTensor`. -/
@[expose]
def presheafTensorMapRight {C : Type u} [Category.{v} C] (P : C ⥤ SSet.{u}) {K L : SSet.{u}}
    (g : K ⟶ L) :
    presheafTensor P K ⟶ presheafTensor P L where
  app V := P.obj V ◁ g
  naturality _ _ _ := (whisker_exchange _ _).symm

/-- **HTT Notation 7.1.3.10.** For a simplicial presheaf `F : Bᵒᵖ ⥤ SSet.{u}` and a linearly ordered
set `U` equipped with `s : U → B`, `coveringNerveEval F s : SSet.{u}` is the simplicial mapping
complex `F(U) = Map_A(N_U, F)` whose `n`-simplices are morphisms `N_U ⊗ Δ[n] ⟶ F`. -/
@[expose]
def coveringNerveEval {B : Type u} [Preorder B] {U : Type u} [LinearOrder U]
    (F : Bᵒᵖ ⥤ SSet.{u}) (s : U → B) : SSet.{u} where
  obj n := presheafTensor (coveringNervePresheaf s) (stdSimplex.obj n.unop) ⟶ F
  map {m n} f := TypeCat.ofHom fun α ↦
    presheafTensorMapRight (coveringNervePresheaf s) (stdSimplex.map f.unop) ≫ α
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro α
    apply NatTrans.ext
    funext V
    simp [presheafTensorMapRight]
    exact Category.id_comp _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro α
    apply NatTrans.ext
    funext V
    simp [presheafTensorMapRight, MonoidalCategory.whiskerLeft_comp]
    exact Category.assoc _ _ _

/-- Contravariant functoriality of `coveringNerveEval`: an order-preserving map `p : U →o U'` with
`s' ∘ p = s` induces a restriction map `F(U') ⟶ F(U)` of simplicial sets (HTT Notation `7.1.3.10`). -/
@[expose]
def coveringNerveEval_map {B : Type u} [Preorder B] {U U' : Type u}
    [LinearOrder U] [LinearOrder U'] (F : Bᵒᵖ ⥤ SSet.{u})
    {s : U → B} {s' : U' → B} (p : U →o U') (hcomm : ∀ u, s' (p u) = s u) :
    coveringNerveEval F s' ⟶ coveringNerveEval F s where
  app n := TypeCat.ofHom fun α ↦
    { app V := ((coveringNervePresheaf_map p hcomm).app V ▷ stdSimplex.obj n.unop) ≫ α.app V
      naturality V₂ V₁ g := by
        dsimp only [presheafTensor]
        rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
          (coveringNervePresheaf_map p hcomm).naturality g,
          MonoidalCategory.comp_whiskerRight, Category.assoc]
        exact congrArg (((coveringNervePresheaf_map p hcomm).app V₂ ▷ stdSimplex.obj n.unop) ≫ ·)
          (α.naturality g) |>.trans (Category.assoc _ _ _).symm }
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro α
    apply NatTrans.ext
    funext V
    change ((coveringNervePresheaf_map p hcomm).app V ▷ stdSimplex.obj n.unop) ≫
        (((coveringNervePresheaf s').obj V ◁ stdSimplex.map f.unop) ≫ α.app V) =
      ((coveringNervePresheaf s).obj V ◁ stdSimplex.map f.unop) ≫
        (((coveringNervePresheaf_map p hcomm).app V ▷ stdSimplex.obj m.unop) ≫ α.app V)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ α.app V) (whisker_exchange _ _).symm).trans (Category.assoc _ _ _))

/-- **HTT Remark 7.1.3.11.** When `U = {U₀}` (singleton `PUnit` mapped to `U₀ : B`),
`F(U) = Map_A(N_{U₀}, F)` is canonically isomorphic to `F(U₀)`. -/
@[expose]
def coveringNerveEval_punit_iso {B : Type u} [Preorder B] (F : Bᵒᵖ ⥤ SSet.{u}) (U₀ : B) :
    coveringNerveEval F (fun _ : PUnit.{u + 1} ↦ U₀) ≅ F.obj (op U₀) := by
  let s : PUnit.{u + 1} → B := fun _ ↦ U₀
  -- For each `n : SimplexCategory`, the canonical vertex `u₀` of `N_s(U₀)` is the constant simplex
  -- at `⟨PUnit.unit, le_rfl⟩`:
  let ptSimp (n : SimplexCategory) : ((coveringNervePresheaf s).obj (op U₀)).obj (op n) :=
    (orderedSimplexEquiv n).symm ⟨fun _ ↦ ⟨PUnit.unit, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩
  let idSimp (n : SimplexCategory) : (Δ[n.len] : SSet.{u}).obj (op n) :=
    stdSimplex.objMk OrderHom.id
  refine
    { hom :=
        { app n := TypeCat.ofHom fun α ↦
            (α.app (op U₀)).app n (ptSimp n.unop, idSimp n.unop)
          naturality m n f := by
            ext α
            have hSimpPair : (ptSimp n.unop, (stdSimplex.map f.unop).app n (idSimp n.unop)) =
                ((presheafTensor (coveringNervePresheaf s) (Δ[m.unop.len] : SSet.{u})).obj (op U₀)).map f
                  (ptSimp m.unop, idSimp m.unop) := by
              apply Prod.ext
              · apply (orderedSimplexEquiv n.unop).injective
                ext i
              · apply stdSimplex.objEquiv.injective
                apply SimplexCategory.Hom.ext
                apply OrderHom.ext
                funext i
                rfl
            let pair₀ :
                ((presheafTensor (coveringNervePresheaf s) (stdSimplex.obj m.unop)).obj (op U₀)).obj m :=
              (ptSimp m.unop, idSimp m.unop)
            have hNat := ConcreteCategory.congr_hom ((α.app (op U₀)).naturality f) pair₀
            simp only [types_comp_apply] at hNat
            change (α.app (op U₀)).app n (ptSimp n.unop, (stdSimplex.map f.unop).app n (idSimp n.unop)) =
              (F.obj (op U₀)).map f ((α.app (op U₀)).app m (ptSimp m.unop, idSimp m.unop))
            rw [hSimpPair]
            exact hNat }
      inv :=
        { app n := TypeCat.ofHom fun y ↦
            { app V :=
                { app k := TypeCat.ofHom fun pair ↦
                    have hV : V.unop ≤ U₀ := (orderedSimplexEquiv k.unop pair.1 0).2
                    ((F.map (homOfLE hV).op).app k)
                      ((SSet.yonedaEquiv.symm y).app k pair.2)
                  naturality k₂ k₁ g := by
                    ext pair
                    have hV : V.unop ≤ U₀ := (orderedSimplexEquiv k₂.unop pair.1 0).2
                    have hNatF := ConcreteCategory.congr_hom
                      ((F.map (homOfLE hV).op).naturality g)
                      ((SSet.yonedaEquiv.symm y).app k₂ pair.2)
                    have hNatY := ConcreteCategory.congr_hom
                      ((SSet.yonedaEquiv.symm y).naturality g) pair.2
                    simp only [types_comp_apply] at hNatF hNatY
                    exact (congrArg ((F.map (homOfLE hV).op).app k₁) hNatY).trans hNatF }
              naturality V₂ V₁ g := by
                ext k pair
                have hV₂ : V₂.unop ≤ U₀ := (orderedSimplexEquiv k.unop pair.1 0).2
                have hV₁ : V₁.unop ≤ U₀ := (leOfHom g.unop).trans hV₂
                have hComp : (homOfLE hV₂).op ≫ g = (homOfLE hV₁).op := Subsingleton.elim _ _
                have hEq : (F.map (homOfLE hV₂).op).app k ≫ (F.map g).app k =
                    (F.map (homOfLE hV₁).op).app k := by
                  rw [← NatTrans.comp_app, ← F.map_comp, hComp]
                exact (ConcreteCategory.congr_hom hEq ((SSet.yonedaEquiv.symm y).app k pair.2)).symm }
          naturality m n f := by
            apply ConcreteCategory.hom_ext
            intro y
            apply NatTrans.ext
            funext V
            ext k pair
            have hV : V.unop ≤ U₀ := (orderedSimplexEquiv k.unop pair.1 0).2
            change ((F.map (homOfLE hV).op).app k)
              ((SSet.yonedaEquiv.symm ((F.obj (op U₀)).map f y)).app k pair.2) =
              ((F.map (homOfLE hV).op).app k)
                ((SSet.yonedaEquiv.symm y).app k ((stdSimplex.map f.unop).app k pair.2))
            congr 1
            have hY : SSet.yonedaEquiv.symm ((F.obj (op U₀)).map f y) =
                stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm y := by
              apply SSet.yonedaEquiv.injective
              rw [Equiv.apply_symm_apply]
              have hMapId : (stdSimplex.map f.unop).app n (idSimp n.unop) =
                  (stdSimplex.obj m.unop).map f (idSimp m.unop) := by
                apply stdSimplex.objEquiv.injective
                apply SimplexCategory.Hom.ext
                apply OrderHom.ext
                funext i
                rfl
              have hNat := ConcreteCategory.congr_hom
                ((SSet.yonedaEquiv.symm y).naturality f) (idSimp m.unop)
              simp only [types_comp_apply] at hNat
              change (F.obj (op U₀)).map f y =
                (SSet.yonedaEquiv.symm y).app n ((stdSimplex.map f.unop).app n (idSimp n.unop))
              rw [hMapId, hNat]
              congr 1
              exact (Equiv.apply_symm_apply SSet.yonedaEquiv y).symm
            rw [hY]
            rfl }
      hom_inv_id := by
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro α
        apply NatTrans.ext
        funext V
        ext k pair
        have hV : V.unop ≤ U₀ := (orderedSimplexEquiv k.unop pair.1 0).2
        let pairV : ((presheafTensor (coveringNervePresheaf s) (stdSimplex.obj n.unop)).obj (op U₀)).obj k :=
          (ptSimp k.unop, pair.2)
        have hNatV := ConcreteCategory.congr_hom
          (NatTrans.congr_app (α.naturality (homOfLE hV).op) k) pairV
        simp only [NatTrans.comp_app, types_comp_apply] at hNatV
        have hEqSimp : ((coveringNervePresheaf s).map (homOfLE hV).op).app k (ptSimp k.unop) =
            pair.1 := by
          apply (orderedSimplexEquiv k.unop).injective
          ext i
        have hAppU₀ : (SSet.yonedaEquiv.symm ((α.app (op U₀)).app n (ptSimp n.unop, idSimp n.unop))).app k pair.2 =
            (α.app (op U₀)).app k (ptSimp k.unop, pair.2) := by
          let f : k.unop ⟶ n.unop := stdSimplex.objEquiv pair.2
          have hPair2 : pair.2 = (stdSimplex.obj n.unop).map f.op (idSimp n.unop) := by
            apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext
            apply OrderHom.ext
            funext i
            rfl
          have hPt : ptSimp k.unop = ((coveringNervePresheaf s).obj (op U₀)).map f.op (ptSimp n.unop) := by
            apply (orderedSimplexEquiv k.unop).injective
            ext i
          let pairK : ((presheafTensor (coveringNervePresheaf s) (stdSimplex.obj n.unop)).obj (op U₀)).obj n :=
            (ptSimp n.unop, idSimp n.unop)
          have hNatK := ConcreteCategory.congr_hom
            ((α.app (op U₀)).naturality f.op) pairK
          simp only [types_comp_apply] at hNatK
          have hYon : (SSet.yonedaEquiv.symm ((α.app (op U₀)).app n (ptSimp n.unop, idSimp n.unop))).app k pair.2 =
              (F.obj (op U₀)).map f.op ((α.app (op U₀)).app n (ptSimp n.unop, idSimp n.unop)) := by
            rw [hPair2]
            have hNatS := ConcreteCategory.congr_hom
              ((SSet.yonedaEquiv.symm ((α.app (op U₀)).app n (ptSimp n.unop, idSimp n.unop))).naturality f.op)
              (idSimp n.unop)
            simp only [types_comp_apply] at hNatS
            exact hNatS.trans (by
              congr 1
              exact Equiv.apply_symm_apply SSet.yonedaEquiv _)
          rw [hYon, ← hNatK]
          congr 1
          apply Prod.ext
          · exact hPt.symm
          · exact hPair2.symm
        change ((F.map (homOfLE hV).op).app k)
          ((SSet.yonedaEquiv.symm ((α.app (op U₀)).app n (ptSimp n.unop, idSimp n.unop))).app k pair.2) =
          (α.app V).app k pair
        rw [hAppU₀]
        refine hNatV.symm.trans ?_
        change (α.app V).app k (((coveringNervePresheaf s).map (homOfLE hV).op).app k (ptSimp k.unop), pair.2) =
          (α.app V).app k pair
        rw [hEqSimp]
        rfl
      inv_hom_id := by
        ext n y
        have hId : (homOfLE (le_refl U₀)).op = 𝟙 (op U₀) := Subsingleton.elim _ _
        change ((F.map (homOfLE (le_refl U₀)).op).app n)
          ((SSet.yonedaEquiv.symm y).app n (idSimp n.unop)) = y
        rw [hId, F.map_id]
        exact Equiv.apply_symm_apply SSet.yonedaEquiv y }

end

end HigherToposTheory
