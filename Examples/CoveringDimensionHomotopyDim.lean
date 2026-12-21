module

import HigherToposTheory.Chapter7.CoveringDimensionHomotopyDim

import HigherToposTheory.Chapter1.GeometricKanLifting

/-!
# Examples and Negative Controls for HTT Theorem 7.2.3.6

Demonstrates `HigherToposTheory.Chapter7.CoveringDimensionHomotopyDim` with:
1. **Positive witness (discrete space `PUnit`, both `ParacompactOpenBasis` and `Opens`)**:
   the constant terminal simplicial sheaf `Δ[0]` on `PUnit` (`HasCoveringDimLE PUnit 0`) satisfies
   projective fibrancy, `IsSimplicialPresheafSheaf`, and `IsLocallyConnective _ _ 0`, yielding a
   global section via both `homotopyDim_le_of_hasCoveringDimLE_paracompactOpenBasis` and
   `homotopyDim_le_of_hasCoveringDimLE_opens`.
2. **Positive witness (2-point discrete space `Bool`, non-constant sheaf)**:
   the discrete simplicial sheaf `U ↦ const(U → Bool)` of functions into `Bool` on `Opens Bool`
   (`HasCoveringDimLE Bool 0`) has nontrivial sections (`1` over `∅`, `2` over each singleton, `4`
   over `⊤`), is a projectively fibrant locally `0`-connective sheaf, and admits a global section
   via `homotopyDim_le_of_hasCoveringDimLE_opens`.
3. **Positive witness (empty space `PEmpty`)**:
   `homotopyDim_empty` yields a global section (and trivial-fibration contractibility) of any
   projectively fibrant simplicial sheaf on `PEmpty` without any connectivity hypothesis.
4. **Negative control 1 (sheaf condition is essential)**:
   on `Bool` (`HasCoveringDimLE Bool 0`), the projectively fibrant presheaf taking value `Δ[0]` on
   proper opens and `∅` on `⊤` IS locally `0`-connective (every open is covered by singletons), yet
   has NO global section — proving `¬ IsSimplicialPresheafSheaf (openCoverCoverage id) _` directly
   via `homotopyDim_le_of_hasCoveringDimLE_opens`.
5. **Negative control 2 (local `n`-connectivity is essential)**:
   on `PUnit` (`HasCoveringDimLE PUnit 0`), the presheaf taking value `Δ[0]` on `⊥` and `∅` on `⊤`
   IS a genuine projectively fibrant sheaf (`IsSimplicialPresheafSheaf`), yet has NO global section
   — proving `¬ IsLocallyConnective id _ 0` directly via `homotopyDim_le_of_hasCoveringDimLE_opens`.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open TopologicalSpace
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.CoveringDimensionHomotopyDim

noncomputable section

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

/-- The constant simplicial set `constSSet A` on a type `A` is a discrete Kan complex. -/
private def constSSet (A : Type) : SSet.{0} where
  obj _ := A
  map _ := 𝟙 A

private theorem mem_horn_vertex {n : ℕ} (i u : Fin (n + 3)) :
    (stdSimplex.obj₀Equiv.{0}.symm u : (Δ[n + 2] : SSet.{0}) _⦋0⦌) ∈
      (Λ[n + 2, i] : SSet.Subcomplex (Δ[n + 2] : SSet.{0})).obj (op ⦋0⦌) := by
  have hSub : ({u, i} : Finset (Fin (n + 3))).card < (Finset.univ : Finset (Fin (n + 3))).card := by
    have h2 : ({u, i} : Finset (Fin (n + 3))).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨r, _, hrNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hSub
  have hru : r ≠ u := fun h ↦ hrNot (by simp [h])
  have hri : r ≠ i := fun h ↦ hrNot (by simp [h])
  rw [SSet.horn_eq_iSup]
  have hLe : stdSimplex.face ({r}ᶜ : Finset (Fin (n + 3))) ≤
      ⨆ (j : { j : Fin (n + 3) // j ≠ i }), stdSimplex.face ({j.1}ᶜ : Finset (Fin (n + 3))) :=
    le_iSup (fun j : { j : Fin (n + 3) // j ≠ i } ↦ stdSimplex.face ({j.1}ᶜ : Finset (Fin (n + 3)))) ⟨r, hri⟩
  apply hLe (op ⦋0⦌)
  rw [SSet.stdSimplex.mem_face_iff]
  intro t
  rw [Finset.mem_compl, Finset.mem_singleton]
  exact hru.symm

private theorem constSSet_kanComplex (A : Type) : (constSSet A).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have ⟨j₀, hj₀⟩ : ∃ j : Fin (n + 2), j ≠ i := by
    by_cases h0 : (0 : Fin (n + 2)) = i
    · exact ⟨1, by intro h; exact Fin.zero_ne_one (h0.trans h.symm)⟩
    · exact ⟨0, h0⟩
  let a : A := SSet.yonedaEquiv (f j₀ hj₀)
  refine ⟨{ app _ := TypeCat.ofHom fun _ ↦ a, naturality _ _ _ := by ext _; rfl }, fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  obtain ⟨g, hg⟩ := hf.exists_desc
  have h1 := congrArg (fun φ : (Δ[n] : SSet.{0}) ⟶ constSSet A ↦
    ((φ.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) : A)) (hg j₀ hj₀)
  have h2 := congrArg (fun φ : (Δ[n] : SSet.{0}) ⟶ constSSet A ↦
    ((φ.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) : A)) (hg j hj)
  have hv (k : Fin (n + 2)) (hk : k ≠ i) :
      (((f k hk).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) : A) =
        (SSet.yonedaEquiv (f k hk) : A) := by
    have hNat := ConcreteCategory.congr_hom ((f k hk).naturality (⦋0⦌.const ⦋n⦌ 0).op)
      (stdSimplex.objMk OrderHom.id)
    have hMap : (Δ[n] : SSet.{0}).map (⦋0⦌.const ⦋n⦌ 0).op (stdSimplex.objMk OrderHom.id) =
        stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    change ((f k hk).app (op ⦋0⦌) ((Δ[n] : SSet.{0}).map (⦋0⦌.const ⦋n⦌ 0).op
      (stdSimplex.objMk OrderHom.id)) : A) = ((f k hk).app (op ⦋n⦌) (stdSimplex.objMk OrderHom.id) : A) at hNat
    rw [hMap] at hNat
    exact hNat
  change (SSet.yonedaEquiv (f j₀ hj₀) : A) = (SSet.yonedaEquiv (f j hj) : A)
  rw [← hv j₀ hj₀, ← hv j hj, ← h1, ← h2]
  cases n with
  | zero =>
    have hEq : j = j₀ := by
      have hi := i.isLt
      have hjLt := j.isLt
      have hj₀Lt := j₀.isLt
      apply Fin.ext
      omega
    subst hEq
    rfl
  | succ n =>
    have hEdge : ∀ u v : Fin (n + 3), u ≤ v → (∃ r : Fin (n + 3), r ≠ i ∧ r ≠ u ∧ r ≠ v) →
        ((g.app (op ⦋0⦌)) ⟨stdSimplex.obj₀Equiv.symm u, mem_horn_vertex i u⟩ : A) =
        ((g.app (op ⦋0⦌)) ⟨stdSimplex.obj₀Equiv.symm v, mem_horn_vertex i v⟩ : A) := by
      intro u v huv ⟨r, hri, hru, hrv⟩
      let e : (Δ[n + 2] : SSet.{0}) _⦋1⦌ := stdSimplex.edge (n + 2) u v huv
      have heMem : e ∈ (Λ[n + 2, i] : SSet.Subcomplex (Δ[n + 2] : SSet.{0})).obj (op ⦋1⦌) := by
        rw [SSet.horn_eq_iSup]
        have hLe : stdSimplex.face ({r}ᶜ : Finset (Fin (n + 3))) ≤
            ⨆ (j : { j : Fin (n + 3) // j ≠ i }), stdSimplex.face ({j.1}ᶜ : Finset (Fin (n + 3))) :=
          le_iSup (fun j : { j : Fin (n + 3) // j ≠ i } ↦ stdSimplex.face ({j.1}ᶜ : Finset (Fin (n + 3)))) ⟨r, hri⟩
        apply hLe (op ⦋1⦌)
        rw [SSet.stdSimplex.mem_face_iff]
        intro t
        rw [Finset.mem_compl, Finset.mem_singleton]
        fin_cases t
        · exact hru.symm
        · exact hrv.symm
      have h0 := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (1 : Fin 2)).op) ⟨e, heMem⟩
      have h1' := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (0 : Fin 2)).op) ⟨e, heMem⟩
      have hs0 : ((Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op) ⟨e, heMem⟩ =
          ⟨stdSimplex.obj₀Equiv.symm u, mem_horn_vertex i u⟩ := by
        apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
      have hs1 : ((Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op) ⟨e, heMem⟩ =
          ⟨stdSimplex.obj₀Equiv.symm v, mem_horn_vertex i v⟩ := by
        apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
      change ((g.app (op ⦋0⦌)) (((Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op)
        ⟨e, heMem⟩) : A) = ((g.app (op ⦋1⦌)) ⟨e, heMem⟩ : A) at h0
      change ((g.app (op ⦋0⦌)) (((Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op)
        ⟨e, heMem⟩) : A) = ((g.app (op ⦋1⦌)) ⟨e, heMem⟩ : A) at h1'
      rw [hs0] at h0
      rw [hs1] at h1'
      exact h0.trans h1'.symm
    have hToI : ∀ u : Fin (n + 3),
        ((g.app (op ⦋0⦌)) ⟨stdSimplex.obj₀Equiv.symm u, mem_horn_vertex i u⟩ : A) =
        ((g.app (op ⦋0⦌)) ⟨stdSimplex.obj₀Equiv.symm i, mem_horn_vertex i i⟩ : A) := by
      intro u
      by_cases hui : u = i
      · subst hui; rfl
      · have hSub : ({u, i} : Finset (Fin (n + 3))).card < (Finset.univ : Finset (Fin (n + 3))).card := by
          have h2 : ({u, i} : Finset (Fin (n + 3))).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨r, _, hrNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hSub
        have hru : r ≠ u := fun h ↦ hrNot (by simp [h])
        have hri : r ≠ i := fun h ↦ hrNot (by simp [h])
        rcases le_total u i with hle | hle
        · exact hEdge u i hle ⟨r, hri, hru, hri⟩
        · exact (hEdge i u hle ⟨r, hri, hri, hru⟩).symm
    have hFace (k : Fin (n + 3)) (hk : k ≠ i) :
        ((SSet.horn.ι i k hk : (Δ[n + 1] : SSet.{0}) ⟶ Λ[n + 2, i]).app (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0) =
        ⟨stdSimplex.obj₀Equiv.symm (Fin.succAbove k 0), mem_horn_vertex i (Fin.succAbove k 0)⟩ := by
      apply Subtype.ext
      apply stdSimplex.obj₀Equiv.injective
      rfl
    change ((g.app (op ⦋0⦌)) (((SSet.horn.ι i j₀ hj₀).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)) : A) =
      ((g.app (op ⦋0⦌)) (((SSet.horn.ι i j hj).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)) : A)
    rw [hFace j₀ hj₀, hFace j hj]
    exact (hToI _).trans (hToI _).symm

/-! ### Example 1: Constant terminal sheaf `Δ[0]` on `PUnit` (`ParacompactOpenBasis` and `Opens`) -/

private def terminalPresheaf (B : Type) [Preorder B] : Bᵒᵖ ⥤ SSet.{0} :=
  (Functor.const Bᵒᵖ).obj (constSSet PUnit)

private theorem terminalPresheaf_isSheaf {X : Type} [TopologicalSpace X]
    {B : Type} [SemilatticeInf B] (toOpen : B → Opens X) :
    IsSimplicialPresheafSheaf (openCoverCoverage toOpen) (terminalPresheaf B) := by
  intro U S hS hU _ R r _ _
  have hTerm (P : Bᵒᵖ ⥤ SSet.{0}) :
      IsTerminal (simplicialPresheafMappingSpace P (terminalPresheaf B)) :=
    IsTerminal.ofUniqueHom
      (fun _ ↦
        { app _ := TypeCat.ofHom fun _ ↦
            { app _ := { app _ := TypeCat.ofHom fun _ ↦ PUnit.unit, naturality _ _ _ := by ext _; rfl }
              naturality _ _ _ := by ext _ _; rfl }
          naturality _ _ _ := by
            ext _; apply NatTrans.ext; funext _; ext _ _; rfl })
      (fun _ _ ↦ by
        ext _ _; apply NatTrans.ext; funext _; ext _ _; rfl)
  have hIso : IsIso (simplicialPresheafMappingPrecomp (terminalPresheaf B)
      (r ≫ sieveInclusion hS hU)) :=
    isIso_of_isTerminal (hTerm _) (hTerm _) _
  exact simplicialGeometricWeakEquivalences.of_isIso _

private theorem terminalPresheaf_locallyConnective {X : Type} [TopologicalSpace X]
    {B : Type} [Preorder B] (toOpen : B → Opens X) (n : ℕ) :
    IsLocallyConnective toOpen (terminalPresheaf B) n := by
  intro U k _ _
  refine ⟨PUnit, fun _ ↦ U, fun _ ↦ le_rfl, fun x hx ↦ Set.mem_iUnion.mpr ⟨PUnit.unit, hx⟩, fun _ ↦ ?_⟩
  refine ⟨{ app _ := TypeCat.ofHom fun _ ↦ PUnit.unit, naturality _ _ _ := by ext _; rfl }, ?_⟩
  ext _ _
  rfl

/-- Positive witness 1a: HTT Theorem `7.2.3.6` on `ParacompactOpenBasis PUnit`. -/
example : Nonempty (((terminalPresheaf (ParacompactOpenBasis PUnit)).obj (op ⊤)) _⦋0⦌) :=
  homotopyDim_le_of_hasCoveringDimLE_paracompactOpenBasis
    (hasCoveringDimLE_zero_of_subsingleton (X := PUnit))
    (terminalPresheaf (ParacompactOpenBasis PUnit))
    (fun _ ↦ constSSet_kanComplex PUnit)
    (terminalPresheaf_isSheaf ParacompactOpenBasis.toOpen)
    (terminalPresheaf_locallyConnective ParacompactOpenBasis.toOpen 0)

/-- Positive witness 1b: HTT Theorem `7.2.3.6` on `Opens PUnit`. -/
example : Nonempty (((terminalPresheaf (Opens PUnit)).obj (op ⊤)) _⦋0⦌) :=
  homotopyDim_le_of_hasCoveringDimLE_opens
    (hasCoveringDimLE_zero_of_subsingleton (X := PUnit))
    (terminalPresheaf (Opens PUnit))
    (fun _ ↦ constSSet_kanComplex PUnit)
    (terminalPresheaf_isSheaf id)
    (terminalPresheaf_locallyConnective id 0)

/-- Positive witness 1c: HTT Theorem `7.2.3.6` at `n = 1` on `ParacompactOpenBasis PUnit`. -/
example : Nonempty (((terminalPresheaf (ParacompactOpenBasis PUnit)).obj (op ⊤)) _⦋0⦌) :=
  homotopyDim_le_of_hasCoveringDimLE_paracompactOpenBasis
    (HasCoveringDimLE.mono (hasCoveringDimLE_zero_of_subsingleton (X := PUnit)) (Nat.zero_le 1))
    (terminalPresheaf (ParacompactOpenBasis PUnit))
    (fun _ ↦ constSSet_kanComplex PUnit)
    (terminalPresheaf_isSheaf ParacompactOpenBasis.toOpen)
    (terminalPresheaf_locallyConnective ParacompactOpenBasis.toOpen 1)

/-! ### Example 2: Non-constant discrete sheaf `U ↦ (U → Bool)` on 2-point discrete space `Bool` -/

/-- Discrete sheaf of functions into `Bool` on `Opens Bool`: has 1 section over `∅`, 2 over each
singleton, and 4 over `⊤`. -/
private def boolFunctionsSheaf : (Opens Bool)ᵒᵖ ⥤ SSet.{0} where
  obj U := constSSet (U.unop → Bool)
  map f :=
    { app _ := TypeCat.ofHom fun g x ↦ g ⟨x.1, (leOfHom f.unop) x.2⟩
      naturality _ _ _ := by ext _; rfl }
  map_id _ := by ext _ _; rfl
  map_comp _ _ := by ext _ _; rfl

/-- Helper: any projective trivial fibration `r : R ⟶ χ_S` has nonempty path-connected fibers
`R(V)` for every `V ∈ S`. -/
private theorem trivialFibration_to_sieve_nonempty_connected
    {B : Type} [SemilatticeInf B] {S : Set B} {hS : IsLowerSet S}
    {R : Bᵒᵖ ⥤ SSet.{0}} (r : R ⟶ sieveSimplicialPresheaf S hS)
    (hr : trivialFibrations (Bᵒᵖ ⥤ SSet.{0}) r)
    (V : B) (hV : V ∈ S) :
    Nonempty ((R.obj (op V)) _⦋0⦌) ∧
    ∀ a b : (R.obj (op V)) _⦋0⦌,
      ∃ e : (R.obj (op V)) _⦋1⦌,
        (R.obj (op V)).map (SimplexCategory.δ (1 : Fin 2)).op e = a ∧
        (R.obj (op V)).map (SimplexCategory.δ (0 : Fin 2)).op e = b := by
  obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff r).1 hr
  have hFibV : Fibration (r.app (op V)) := by
    have hFib : fibrations (Bᵒᵖ ⥤ SSet.{0}) r := (fibration_iff r).1 hf
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at hFib
    exact (modelCategoryQuillen.fibration_iff (r.app (op V))).2 (hFib (op V))
  have hWEV : simplicialGeometricWeakEquivalences (r.app (op V)) := by
    have hWE : weakEquivalences (Bᵒᵖ ⥤ SSet.{0}) r := (weakEquivalence_iff r).1 hw
    rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hWE
    exact hWE (op V)
  have hRLP : (monomorphisms SSet.{0}).rlp (r.app (op V)) :=
    (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration (r.app (op V))).2 hWEV
  constructor
  · have hLift : HasLiftingProperty (SSet.boundary 0).ι (r.app (op V)) :=
      hRLP _ (monomorphisms.infer_property _)
    let top0 : (∂Δ[0] : SSet.{0}) ⟶ R.obj (op V) :=
      { app _ := TypeCat.ofHom fun α ↦
          (α.2 fun j ↦ ⟨0, Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
            (Nat.lt_one_iff.mp (Fin.isLt _)).symm)⟩).elim
        naturality _ _ _ := by
          apply ConcreteCategory.hom_ext; intro α
          exact (α.2 fun j ↦ ⟨0, Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
            (Nat.lt_one_iff.mp (Fin.isLt _)).symm)⟩).elim }
    let bot0 : (Δ[0] : SSet.{0}) ⟶ (sieveSimplicialPresheaf S hS).obj (op V) :=
      { app _ := TypeCat.ofHom fun _ ↦ ULift.up (PLift.up hV)
        naturality _ _ _ := by ext _; rfl }
    have sq0 : CommSq top0 (SSet.boundary 0).ι (r.app (op V)) bot0 := ⟨by
      apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro α
      exact (α.2 fun j ↦ ⟨0, Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
        (Nat.lt_one_iff.mp (Fin.isLt _)).symm)⟩).elim⟩
    obtain ⟨l⟩ := (hLift.sq_hasLift sq0).exists_lift
    exact ⟨SSet.yonedaEquiv l.l⟩
  · intro a b
    have hLift : HasLiftingProperty (SSet.boundary 1).ι (r.app (op V)) :=
      hRLP _ (monomorphisms.infer_property _)
    -- Any simplex in `∂Δ[1]` has constant image `0` or `1` in `Fin 2`:
    let top1 : (∂Δ[1] : SSet.{0}) ⟶ R.obj (op V) :=
      { app q := TypeCat.ofHom fun α ↦
          if stdSimplex.asOrderHom α.1 0 = 0 then
            (R.obj (op V)).map (q.unop.const ⦋0⦌ 0).op a
          else
            (R.obj (op V)).map (q.unop.const ⦋0⦌ 0).op b
        naturality q₂ q₁ f := by
          apply ConcreteCategory.hom_ext
          intro α
          have hConst : ∀ t : Fin (q₂.unop.len + 1),
              stdSimplex.asOrderHom α.1 t = stdSimplex.asOrderHom α.1 0 := by
            intro t
            by_contra hNe
            apply α.2
            intro j
            have h0lt := (stdSimplex.asOrderHom α.1 0).isLt
            have htlt := (stdSimplex.asOrderHom α.1 t).isLt
            fin_cases j
            · by_cases h0 : stdSimplex.asOrderHom α.1 0 = 0
              · exact ⟨0, h0⟩
              · refine ⟨t, Fin.ext ?_⟩
                have h0ne : (stdSimplex.asOrderHom α.1 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
                have hne : (stdSimplex.asOrderHom α.1 t).val ≠ (stdSimplex.asOrderHom α.1 0).val :=
                  fun h ↦ hNe (Fin.ext h)
                change (stdSimplex.asOrderHom α.1 t).val = 0
                omega
            · by_cases h0 : stdSimplex.asOrderHom α.1 0 = 1
              · exact ⟨0, h0⟩
              · refine ⟨t, Fin.ext ?_⟩
                have h0ne : (stdSimplex.asOrderHom α.1 0).val ≠ 1 := fun h ↦ h0 (Fin.ext h)
                have hne : (stdSimplex.asOrderHom α.1 t).val ≠ (stdSimplex.asOrderHom α.1 0).val :=
                  fun h ↦ hNe (Fin.ext h)
                change (stdSimplex.asOrderHom α.1 t).val = 1
                omega
          have hValEq : stdSimplex.asOrderHom ((Δ[1] : SSet.{0}).map f α.1) 0 =
              stdSimplex.asOrderHom α.1 0 := hConst (f.unop.toOrderHom 0)
          have hMapComp (x : (R.obj (op V)) _⦋0⦌) :
              (R.obj (op V)).map (q₁.unop.const ⦋0⦌ 0).op x =
              (R.obj (op V)).map f ((R.obj (op V)).map (q₂.unop.const ⦋0⦌ 0).op x) := by
            have hHom : (q₁.unop.const ⦋0⦌ 0).op = (q₂.unop.const ⦋0⦌ 0).op ≫ f := by
              apply Quiver.Hom.unop_inj
              apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext _
              exact Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
                (Nat.lt_one_iff.mp (Fin.isLt _)).symm)
            rw [hHom, CategoryTheory.Functor.map_comp]
            rfl
          change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{0}).map f α.1) 0 = 0 then _ else _) =
            (R.obj (op V)).map f (if stdSimplex.asOrderHom α.1 0 = 0 then _ else _)
          rw [hValEq]
          split_ifs <;> exact hMapComp _ }
    let bot1 : (Δ[1] : SSet.{0}) ⟶ (sieveSimplicialPresheaf S hS).obj (op V) :=
      { app _ := TypeCat.ofHom fun _ ↦ ULift.up (PLift.up hV)
        naturality _ _ _ := by ext _; rfl }
    have sq1 : CommSq top1 (SSet.boundary 1).ι (r.app (op V)) bot1 := ⟨by ext _ _; rfl⟩
    obtain ⟨l⟩ := (hLift.sq_hasLift sq1).exists_lift
    refine ⟨SSet.yonedaEquiv l.l, ?_, ?_⟩
    · have hNotSurj0 : ¬ Function.Surjective (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2))) := by
        intro hS'; obtain ⟨t, ht⟩ := hS' 1; exact Fin.zero_ne_one ht
      have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋0⦌))
        ⟨stdSimplex.obj₀Equiv.symm 0, hNotSurj0⟩
      have hNat := ConcreteCategory.congr_hom (l.l.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (stdSimplex.objMk OrderHom.id)
      have hMap : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op (stdSimplex.objMk OrderHom.id) =
          stdSimplex.obj₀Equiv.symm 0 := by apply stdSimplex.obj₀Equiv.injective; rfl
      have hTop : (top1.app (op ⦋0⦌)) ⟨stdSimplex.obj₀Equiv.symm 0, hNotSurj0⟩ = a := by
        dsimp only [top1]
        change (if (0 : Fin 2) = 0 then (R.obj (op V)).map (⦋0⦌.const ⦋0⦌ 0).op a
          else (R.obj (op V)).map (⦋0⦌.const ⦋0⦌ 0).op b) = a
        simp only [↓reduceIte]
        have hId : (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
        rw [hId, CategoryTheory.Functor.map_id]
        rfl
      rw [hTop] at hFac
      change (R.obj (op V)).map (SimplexCategory.δ (1 : Fin 2)).op
        (l.l.app (op ⦋1⦌) (stdSimplex.objMk OrderHom.id)) = a
      rw [← hFac]
      have h1 : (l.l.app (op ⦋0⦌)) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
          (stdSimplex.objMk OrderHom.id)) =
          (R.obj (op V)).map (SimplexCategory.δ (1 : Fin 2)).op
            (l.l.app (op ⦋1⦌) (stdSimplex.objMk OrderHom.id)) := hNat
      rw [hMap] at h1
      exact h1.symm
    · have hNotSurj1 : ¬ Function.Surjective (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2))) := by
        intro hS'; obtain ⟨t, ht⟩ := hS' 0; exact Fin.zero_ne_one.symm ht
      have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋0⦌))
        ⟨stdSimplex.obj₀Equiv.symm 1, hNotSurj1⟩
      have hNat := ConcreteCategory.congr_hom (l.l.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (stdSimplex.objMk OrderHom.id)
      have hMap : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op (stdSimplex.objMk OrderHom.id) =
          stdSimplex.obj₀Equiv.symm 1 := by apply stdSimplex.obj₀Equiv.injective; rfl
      have hTop : (top1.app (op ⦋0⦌)) ⟨stdSimplex.obj₀Equiv.symm 1, hNotSurj1⟩ = b := by
        dsimp only [top1]
        change (if (1 : Fin 2) = 0 then (R.obj (op V)).map (⦋0⦌.const ⦋0⦌ 0).op a
          else (R.obj (op V)).map (⦋0⦌.const ⦋0⦌ 0).op b) = b
        simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        have hId : (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
        rw [hId, CategoryTheory.Functor.map_id]
        rfl
      rw [hTop] at hFac
      change (R.obj (op V)).map (SimplexCategory.δ (0 : Fin 2)).op
        (l.l.app (op ⦋1⦌) (stdSimplex.objMk OrderHom.id)) = b
      rw [← hFac]
      have h1 : (l.l.app (op ⦋0⦌)) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
          (stdSimplex.objMk OrderHom.id)) =
          (R.obj (op V)).map (SimplexCategory.δ (0 : Fin 2)).op
            (l.l.app (op ⦋1⦌) (stdSimplex.objMk OrderHom.id)) := hNat
      rw [hMap] at h1
      exact h1.symm

/-- Helper: in any simplicial presheaf `P`, if `P(W)` is path-connected and `α : P ⊗ Δ[q] ⟶ F`
lands in `boolFunctionsSheaf`, then `α` at `(W, ⦋0⦌)` is independent of the choice of vertex in
`P(W) × Δ[q]`. -/
private theorem boolFunctionsSheaf_eval_const_on_connected
    {P : (Opens Bool)ᵒᵖ ⥤ SSet.{0}} {q : SimplexCategoryᵒᵖ}
    (α : presheafTensor P (stdSimplex.obj q.unop) ⟶ boolFunctionsSheaf)
    (W : Opens Bool) (x : W)
    (hConn : ∀ a₁ a₂ : (P.obj (op W)) _⦋0⦌,
      ∃ e : (P.obj (op W)) _⦋1⦌,
        (P.obj (op W)).map (SimplexCategory.δ (1 : Fin 2)).op e = a₁ ∧
        (P.obj (op W)).map (SimplexCategory.δ (0 : Fin 2)).op e = a₂)
    (a₁ a₂ : (P.obj (op W)) _⦋0⦌) (b₁ b₂ : (stdSimplex.obj q.unop) _⦋0⦌) :
    ((α.app (op W)).app (op ⦋0⦌) (a₁, b₁)) x = ((α.app (op W)).app (op ⦋0⦌) (a₂, b₂)) x := by
  have hStepA : ((α.app (op W)).app (op ⦋0⦌) (a₁, b₁)) x =
      ((α.app (op W)).app (op ⦋0⦌) (a₂, b₁)) x := by
    obtain ⟨eA, he0, he1⟩ := hConn a₁ a₂
    let eB : (stdSimplex.obj q.unop) _⦋1⦌ := (stdSimplex.obj q.unop).map (⦋1⦌.const ⦋0⦌ 0).op b₁
    let pair : ((presheafTensor P (stdSimplex.obj q.unop)).obj (op W)) _⦋1⦌ := (eA, eB)
    have h0 := congrFun (ConcreteCategory.congr_hom
      ((α.app (op W)).naturality (SimplexCategory.δ (1 : Fin 2)).op) pair) x
    have h1 := congrFun (ConcreteCategory.congr_hom
      ((α.app (op W)).naturality (SimplexCategory.δ (0 : Fin 2)).op) pair) x
    have hb0 : (stdSimplex.obj q.unop).map (SimplexCategory.δ (1 : Fin 2)).op eB = b₁ := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    have hb1 : (stdSimplex.obj q.unop).map (SimplexCategory.δ (0 : Fin 2)).op eB = b₁ := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    change ((α.app (op W)).app (op ⦋0⦌)
      ((P.obj (op W)).map (SimplexCategory.δ (1 : Fin 2)).op eA,
        (stdSimplex.obj q.unop).map (SimplexCategory.δ (1 : Fin 2)).op eB)) x = _ at h0
    change ((α.app (op W)).app (op ⦋0⦌)
      ((P.obj (op W)).map (SimplexCategory.δ (0 : Fin 2)).op eA,
        (stdSimplex.obj q.unop).map (SimplexCategory.δ (0 : Fin 2)).op eB)) x = _ at h1
    rw [he0, hb0] at h0
    rw [he1, hb1] at h1
    exact h0.trans h1.symm
  have hEdgeB : ∀ (c₁ c₂ : (stdSimplex.obj q.unop) _⦋0⦌),
      stdSimplex.obj₀Equiv c₁ ≤ stdSimplex.obj₀Equiv c₂ →
      ((α.app (op W)).app (op ⦋0⦌) (a₂, c₁)) x = ((α.app (op W)).app (op ⦋0⦌) (a₂, c₂)) x := by
    intro c₁ c₂ hle
    let eA : (P.obj (op W)) _⦋1⦌ := (P.obj (op W)).map (⦋1⦌.const ⦋0⦌ 0).op a₂
    let eB : (stdSimplex.obj q.unop) _⦋1⦌ :=
      stdSimplex.edge q.unop.len (stdSimplex.obj₀Equiv c₁) (stdSimplex.obj₀Equiv c₂) hle
    let pair : ((presheafTensor P (stdSimplex.obj q.unop)).obj (op W)) _⦋1⦌ := (eA, eB)
    have h0 := congrFun (ConcreteCategory.congr_hom
      ((α.app (op W)).naturality (SimplexCategory.δ (1 : Fin 2)).op) pair) x
    have h1 := congrFun (ConcreteCategory.congr_hom
      ((α.app (op W)).naturality (SimplexCategory.δ (0 : Fin 2)).op) pair) x
    have ha0 : (P.obj (op W)).map (SimplexCategory.δ (1 : Fin 2)).op eA = a₂ := by
      have hComp : (⦋1⦌.const ⦋0⦌ 0).op ≫ (SimplexCategory.δ (1 : Fin 2)).op = 𝟙 (op ⦋0⦌) := by
        rw [← op_comp]
        have hId : (SimplexCategory.δ (1 : Fin 2) ≫ ⦋1⦌.const ⦋0⦌ 0) = 𝟙 ⦋0⦌ := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext _
          exact Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
            (Nat.lt_one_iff.mp (Fin.isLt _)).symm)
        rw [hId, op_id]
      have hEq := ConcreteCategory.congr_hom
        ((CategoryTheory.Functor.map_comp (P.obj (op W)) (⦋1⦌.const ⦋0⦌ 0).op
          (SimplexCategory.δ (1 : Fin 2)).op).symm.trans (by rw [hComp, CategoryTheory.Functor.map_id])) a₂
      exact hEq
    have ha1 : (P.obj (op W)).map (SimplexCategory.δ (0 : Fin 2)).op eA = a₂ := by
      have hComp : (⦋1⦌.const ⦋0⦌ 0).op ≫ (SimplexCategory.δ (0 : Fin 2)).op = 𝟙 (op ⦋0⦌) := by
        rw [← op_comp]
        have hId : (SimplexCategory.δ (0 : Fin 2) ≫ ⦋1⦌.const ⦋0⦌ 0) = 𝟙 ⦋0⦌ := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext _
          exact Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
            (Nat.lt_one_iff.mp (Fin.isLt _)).symm)
        rw [hId, op_id]
      have hEq := ConcreteCategory.congr_hom
        ((CategoryTheory.Functor.map_comp (P.obj (op W)) (⦋1⦌.const ⦋0⦌ 0).op
          (SimplexCategory.δ (0 : Fin 2)).op).symm.trans (by rw [hComp, CategoryTheory.Functor.map_id])) a₂
      exact hEq
    have hb0 : (stdSimplex.obj q.unop).map (SimplexCategory.δ (1 : Fin 2)).op eB = c₁ := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    have hb1 : (stdSimplex.obj q.unop).map (SimplexCategory.δ (0 : Fin 2)).op eB = c₂ := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    change ((α.app (op W)).app (op ⦋0⦌)
      ((P.obj (op W)).map (SimplexCategory.δ (1 : Fin 2)).op eA,
        (stdSimplex.obj q.unop).map (SimplexCategory.δ (1 : Fin 2)).op eB)) x = _ at h0
    change ((α.app (op W)).app (op ⦋0⦌)
      ((P.obj (op W)).map (SimplexCategory.δ (0 : Fin 2)).op eA,
        (stdSimplex.obj q.unop).map (SimplexCategory.δ (0 : Fin 2)).op eB)) x = _ at h1
    rw [ha0, hb0] at h0
    rw [ha1, hb1] at h1
    exact h0.trans h1.symm
  have hStepB : ((α.app (op W)).app (op ⦋0⦌) (a₂, b₁)) x =
      ((α.app (op W)).app (op ⦋0⦌) (a₂, b₂)) x := by
    rcases le_total (stdSimplex.obj₀Equiv b₁) (stdSimplex.obj₀Equiv b₂) with hle | hle
    · exact hEdgeB b₁ b₂ hle
    · exact (hEdgeB b₂ b₁ hle).symm
  exact hStepA.trans hStepB

private theorem boolFunctionsSheaf_isSheaf :
    IsSimplicialPresheafSheaf (openCoverCoverage id) boolFunctionsSheaf := by
  intro U S hS hU hCov R r _ hr
  classical
  have hFiber (V : Opens Bool) (hV : V ∈ S) :=
    trivialFibration_to_sieve_nonempty_connected r hr V hV
  have hPick (x : U) : ∃ W : Opens Bool, W ∈ S ∧ x.1 ∈ (W : Set Bool) := by
    obtain ⟨W, hWS, hxW⟩ := Set.mem_iUnion₂.mp (hCov x.2)
    exact ⟨W, hWS, hxW⟩
  let pre := simplicialPresheafMappingPrecomp boolFunctionsSheaf (r ≫ sieveInclusion hS hU)
  let invMap : simplicialPresheafMappingSpace R boolFunctionsSheaf ⟶
      simplicialPresheafMappingSpace (representableSimplicialPresheaf U) boolFunctionsSheaf :=
    { app q := TypeCat.ofHom fun α ↦
        { app V :=
            { app k := TypeCat.ofHom fun pair x ↦
                let xU : U := ⟨x.1, pair.1.down.down x.2⟩
                let W : Opens Bool := (hPick xU).choose
                have hWS : W ∈ S := (hPick xU).choose_spec.1
                have hxW : x.1 ∈ (W : Set Bool) := (hPick xU).choose_spec.2
                let vW : (R.obj (op W)) _⦋0⦌ := (hFiber W hWS).1.some
                ((α.app (op W)).app (op ⦋0⦌) (vW, stdSimplex.obj₀Equiv.symm 0)) ⟨x.1, hxW⟩
              naturality _ _ _ := by ext _; rfl }
          naturality _ _ _ := by ext _ _; rfl }
      naturality q₂ q₁ f := by
        apply ConcreteCategory.hom_ext; intro α
        apply NatTrans.ext; funext V; apply NatTrans.ext; funext k
        apply ConcreteCategory.hom_ext; intro pair; funext x
        let xU : U := ⟨x.1, pair.1.down.down x.2⟩
        let W : Opens Bool := (hPick xU).choose
        have hWS : W ∈ S := (hPick xU).choose_spec.1
        have hxW : x.1 ∈ (W : Set Bool) := (hPick xU).choose_spec.2
        let vW : (R.obj (op W)) _⦋0⦌ := (hFiber W hWS).1.some
        exact boolFunctionsSheaf_eval_const_on_connected α W ⟨x.1, hxW⟩ (hFiber W hWS).2
          vW vW ((stdSimplex.map f.unop).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
          (stdSimplex.obj₀Equiv.symm 0) }
  have hIso : IsIso pre := by
    refine ⟨invMap, ?_, ?_⟩
    · -- `pre ≫ invMap = 𝟙`:
      apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro β
      apply NatTrans.ext; funext V; apply NatTrans.ext; funext k
      apply ConcreteCategory.hom_ext; intro pair; funext x
      let xU : U := ⟨x.1, pair.1.down.down x.2⟩
      let W : Opens Bool := (hPick xU).choose
      have hWS : W ∈ S := (hPick xU).choose_spec.1
      have hxW : x.1 ∈ (W : Set Bool) := (hPick xU).choose_spec.2
      let M : Opens Bool := V.unop ⊓ W
      have hxM : x.1 ∈ (M : Set Bool) := ⟨x.2, hxW⟩
      have hStep1 :
          ((β.app (op W)).app (op ⦋0⦌) (ULift.up (PLift.up (hU W hWS)), stdSimplex.obj₀Equiv.symm 0))
            ⟨x.1, hxW⟩ =
          ((β.app (op M)).app (op ⦋0⦌)
            (ULift.up (PLift.up (inf_le_right.trans (hU W hWS))), stdSimplex.obj₀Equiv.symm 0))
            ⟨x.1, hxM⟩ := by
        let pW : ((presheafTensor (representableSimplicialPresheaf U) (stdSimplex.obj q.unop)).obj (op W)) _⦋0⦌ :=
          (ULift.up (PLift.up (hU W hWS)), stdSimplex.obj₀Equiv.symm 0)
        exact (congrFun (ConcreteCategory.congr_hom
          (NatTrans.congr_app (β.naturality (homOfLE (inf_le_right : M ≤ W)).op) (op ⦋0⦌)) pW)
          ⟨x.1, hxM⟩).symm
      have hStep2 :
          ((β.app V).app k pair) x =
          ((β.app (op M)).app (op ⦋0⦌)
            (ULift.up (PLift.up (Set.mem_Iic.mpr (inf_le_left.trans pair.1.down.down))),
              (stdSimplex.obj q.unop).map (⦋0⦌.const k.unop 0).op pair.2)) ⟨x.1, hxM⟩ := by
        have hNatV := congrFun (ConcreteCategory.congr_hom
          (NatTrans.congr_app (β.naturality (homOfLE (inf_le_left : M ≤ V.unop)).op) k) pair) ⟨x.1, hxM⟩
        let pM : ((presheafTensor (representableSimplicialPresheaf U) (stdSimplex.obj q.unop)).obj (op M)).obj k :=
          (ULift.up (PLift.up (Set.mem_Iic.mpr (inf_le_left.trans pair.1.down.down))), pair.2)
        have hNatK := congrFun (ConcreteCategory.congr_hom
          ((β.app (op M)).naturality (⦋0⦌.const k.unop 0).op) pM) ⟨x.1, hxM⟩
        exact hNatV.symm.trans hNatK.symm
      change ((β.app (op W)).app (op ⦋0⦌)
        (ULift.up (PLift.up (hU W hWS)), stdSimplex.obj₀Equiv.symm 0)) ⟨x.1, hxW⟩ =
        ((β.app V).app k pair) x
      rw [hStep1, hStep2]
      exact boolFunctionsSheaf_eval_const_on_connected β M ⟨x.1, hxM⟩
        (fun a₁ a₂ ↦ ⟨ULift.up (PLift.up (Set.mem_Iic.mpr (inf_le_left.trans pair.1.down.down))), rfl, rfl⟩)
        _ _ _ _
    · -- `invMap ≫ pre = 𝟙`:
      apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro α
      apply NatTrans.ext; funext V; apply NatTrans.ext; funext k
      apply ConcreteCategory.hom_ext; intro pair; funext x
      have hVS : V.unop ∈ S := ((r.app V).app k pair.1).down.down
      let xU : U := ⟨x.1, (hU V.unop hVS) x.2⟩
      let W : Opens Bool := (hPick xU).choose
      have hWS : W ∈ S := (hPick xU).choose_spec.1
      have hxW : x.1 ∈ (W : Set Bool) := (hPick xU).choose_spec.2
      let vW : (R.obj (op W)) _⦋0⦌ := (hFiber W hWS).1.some
      let M : Opens Bool := V.unop ⊓ W
      have hMS : M ∈ S := hS inf_le_right hWS
      have hxM : x.1 ∈ (M : Set Bool) := ⟨x.2, hxW⟩
      have hStep1 :
          ((α.app (op W)).app (op ⦋0⦌) (vW, stdSimplex.obj₀Equiv.symm 0)) ⟨x.1, hxW⟩ =
          ((α.app (op M)).app (op ⦋0⦌)
            (((R.map (homOfLE (inf_le_right : M ≤ W)).op).app (op ⦋0⦌) vW),
              stdSimplex.obj₀Equiv.symm 0)) ⟨x.1, hxM⟩ := by
        let pW : ((presheafTensor R (stdSimplex.obj q.unop)).obj (op W)) _⦋0⦌ :=
          (vW, stdSimplex.obj₀Equiv.symm 0)
        exact (congrFun (ConcreteCategory.congr_hom
          (NatTrans.congr_app (α.naturality (homOfLE (inf_le_right : M ≤ W)).op) (op ⦋0⦌)) pW)
          ⟨x.1, hxM⟩).symm
      have hStep2 :
          ((α.app V).app k pair) x =
          ((α.app (op M)).app (op ⦋0⦌)
            ((R.obj (op M)).map (⦋0⦌.const k.unop 0).op
              ((R.map (homOfLE (inf_le_left : M ≤ V.unop)).op).app k pair.1),
              (stdSimplex.obj q.unop).map (⦋0⦌.const k.unop 0).op pair.2)) ⟨x.1, hxM⟩ := by
        have hNatV := congrFun (ConcreteCategory.congr_hom
          (NatTrans.congr_app (α.naturality (homOfLE (inf_le_left : M ≤ V.unop)).op) k) pair) ⟨x.1, hxM⟩
        let pM : ((presheafTensor R (stdSimplex.obj q.unop)).obj (op M)).obj k :=
          ((R.map (homOfLE (inf_le_left : M ≤ V.unop)).op).app k pair.1, pair.2)
        have hNatK := congrFun (ConcreteCategory.congr_hom
          ((α.app (op M)).naturality (⦋0⦌.const k.unop 0).op) pM) ⟨x.1, hxM⟩
        exact hNatV.symm.trans hNatK.symm
      change ((α.app (op W)).app (op ⦋0⦌) (vW, stdSimplex.obj₀Equiv.symm 0)) ⟨x.1, hxW⟩ =
        ((α.app V).app k pair) x
      rw [hStep1, hStep2]
      exact boolFunctionsSheaf_eval_const_on_connected α M ⟨x.1, hxM⟩ (hFiber M hMS).2 _ _ _ _
  exact simplicialGeometricWeakEquivalences.of_isIso pre

private theorem boolFunctionsSheaf_locallyConnective :
    IsLocallyConnective id boolFunctionsSheaf 0 := by
  intro U k hk _
  have hk0 : k = 0 := Nat.le_zero.mp hk
  subst hk0
  refine ⟨PUnit, fun _ ↦ U, fun _ ↦ le_rfl, fun x hx ↦ Set.mem_iUnion.mpr ⟨PUnit.unit, hx⟩, fun _ ↦ ?_⟩
  refine ⟨{ app _ := TypeCat.ofHom fun _ _ ↦ false, naturality _ _ _ := by ext _; rfl }, ?_⟩
  apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro α
  have hNotSurj : ¬ Function.Surjective (stdSimplex.asOrderHom α.1) := α.2
  exact (hNotSurj fun j ↦ ⟨0, Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
    (Nat.lt_one_iff.mp (Fin.isLt _)).symm)⟩).elim

/-- Positive witness 2: HTT Theorem `7.2.3.6` on the nontrivial discrete sheaf `U ↦ (U → Bool)`
over the 2-point discrete space `Bool` (`HasCoveringDimLE Bool 0`). -/
example : Nonempty ((boolFunctionsSheaf.obj (op ⊤)) _⦋0⦌) :=
  homotopyDim_le_of_hasCoveringDimLE_opens
    (hasCoveringDimLE_zero_of_discrete (X := Bool))
    boolFunctionsSheaf
    (fun V ↦ constSSet_kanComplex (V → Bool))
    boolFunctionsSheaf_isSheaf
    boolFunctionsSheaf_locallyConnective

/-! ### Example 3: Empty space `PEmpty` (homotopy dimension `≤ -1`) -/

/-- Positive witness 3: On `PEmpty`, any projectively fibrant simplicial sheaf has weakly
contractible (hence nonempty) global sections without any connectivity hypothesis. -/
example (F : (Opens PEmpty.{1})ᵒᵖ ⥤ SSet.{0})
    (hFib : ∀ V : Opens PEmpty.{1}, (F.obj (op V)).KanComplex)
    (hSheaf : IsSimplicialPresheafSheaf (openCoverCoverage id) F) :
    Nonempty ((F.obj (op ⊤)) _⦋0⦌) :=
  (homotopyDim_empty (isRefinableOpenBasis_opens PEmpty.{1}) F hFib hSheaf).2

/-! ### Example 4 (Negative control 1): Sheaf condition cannot be dropped -/

/-- On `Bool`, the projectively fibrant presheaf sending proper opens (`U ≠ ⊤`) to `Δ[0]` and `⊤` to
`∅`. It is locally `0`-connective (since `Bool` is covered by `{false}` and `{true}`), yet has no
global sections — proving it cannot be a sheaf via HTT Theorem `7.2.3.6`. -/
private def properOpenPresheaf : (Opens Bool)ᵒᵖ ⥤ SSet.{0} where
  obj U := constSSet (PLift (U.unop ≠ ⊤))
  map {V₂ V₁} f :=
    { app _ := TypeCat.ofHom fun h ↦ PLift.up fun hTop ↦ h.down (top_unique (hTop ▸ leOfHom f.unop))
      naturality _ _ _ := by ext _; rfl }
  map_id _ := by ext _ _; rfl
  map_comp _ _ := by ext _ _; rfl

/-- Negative control 1: `properOpenPresheaf` is projectively fibrant and locally `0`-connective on
`Bool` (`HasCoveringDimLE Bool 0`), yet has empty global sections, so it fails
`IsSimplicialPresheafSheaf`. -/
example : ¬ IsSimplicialPresheafSheaf (openCoverCoverage id) properOpenPresheaf := by
  intro hSheaf
  have hConn : IsLocallyConnective id properOpenPresheaf 0 := by
    intro U k hk _
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    refine ⟨Bool, fun b ↦ U ⊓ ⟨{b}, isOpen_discrete _⟩, fun _ ↦ inf_le_left, ?_, fun b ↦ ?_⟩
    · intro x hx
      exact Set.mem_iUnion.mpr ⟨x, hx, rfl⟩
    · have hNeTop : U ⊓ ⟨{b}, isOpen_discrete _⟩ ≠ ⊤ := by
        intro hEq
        have hMem : (!b) ∈ ((⊤ : Opens Bool) : Set Bool) := trivial
        rw [← hEq] at hMem
        exact Bool.not_ne_self b hMem.2
      refine ⟨{ app _ := TypeCat.ofHom fun _ ↦ PLift.up hNeTop, naturality _ _ _ := by ext _; rfl }, ?_⟩
      apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro α
      exact (α.2 fun j ↦ ⟨0, Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
        (Nat.lt_one_iff.mp (Fin.isLt _)).symm)⟩).elim
  obtain ⟨v⟩ := homotopyDim_le_of_hasCoveringDimLE_opens
    (hasCoveringDimLE_zero_of_discrete (X := Bool))
    properOpenPresheaf
    (fun V ↦ constSSet_kanComplex (PLift (V ≠ ⊤)))
    hSheaf
    hConn
  exact v.down rfl

/-! ### Example 5 (Negative control 2): Local `n`-connectivity cannot be dropped -/

/-- On `PUnit`, the initial sheaf sending `⊥` to `Δ[0]` and `⊤` to `∅`. -/
private def emptySheafOnPUnit : (Opens PUnit)ᵒᵖ ⥤ SSet.{0} where
  obj U := constSSet (PLift (U.unop = ⊥))
  map {V₂ V₁} f :=
    { app _ := TypeCat.ofHom fun h ↦ PLift.up (le_bot_iff.mp (h.down ▸ leOfHom f.unop))
      naturality _ _ _ := by ext _; rfl }
  map_id _ := by ext _ _; rfl
  map_comp _ _ := by ext _ _; rfl

/-- Negative control 2: `emptySheafOnPUnit` is a genuine projectively fibrant simplicial sheaf on
`PUnit` (`HasCoveringDimLE PUnit 0`), yet has empty global sections, so by HTT Theorem `7.2.3.6` it
cannot be locally `0`-connective. -/
example : IsSimplicialPresheafSheaf (openCoverCoverage id) emptySheafOnPUnit ∧
    ¬ IsLocallyConnective id emptySheafOnPUnit 0 := by
  have hSheaf : IsSimplicialPresheafSheaf (openCoverCoverage id) emptySheafOnPUnit := by
    intro U S hS hU hCov R r _ hr
    by_cases hUbot : U = ⊥
    · subst hUbot
      have hTerm₁ : IsTerminal
          (simplicialPresheafMappingSpace (representableSimplicialPresheaf (⊥ : Opens PUnit))
            emptySheafOnPUnit) :=
        IsTerminal.ofUniqueHom
          (fun _ ↦
            { app _ := TypeCat.ofHom fun _ ↦
                { app V :=
                    { app _ := TypeCat.ofHom fun p ↦ PLift.up (le_bot_iff.mp p.1.down.down)
                      naturality _ _ _ := by ext _; rfl }
                  naturality _ _ _ := by ext _ _; rfl }
              naturality _ _ _ := by ext _; apply NatTrans.ext; funext _; ext _ _; rfl })
          (fun _ _ ↦ by ext _ _; apply NatTrans.ext; funext _; ext _ _; rfl)
      have hTerm₂ : IsTerminal (simplicialPresheafMappingSpace R emptySheafOnPUnit) :=
        IsTerminal.ofUniqueHom
          (fun _ ↦
            { app _ := TypeCat.ofHom fun _ ↦
                { app V :=
                    { app k := TypeCat.ofHom fun p ↦
                        PLift.up (le_bot_iff.mp (hU V.unop ((r.app V).app k p.1).down.down))
                      naturality _ _ _ := by ext _; rfl }
                  naturality _ _ _ := by ext _ _; rfl }
              naturality _ _ _ := by ext _; apply NatTrans.ext; funext _; ext _ _; rfl })
          (fun _ _ ↦ by ext _ _; apply NatTrans.ext; funext _; ext _ _; rfl)
      have hIso : IsIso (simplicialPresheafMappingPrecomp emptySheafOnPUnit
          (r ≫ sieveInclusion hS hU)) :=
        isIso_of_isTerminal hTerm₁ hTerm₂ _
      exact simplicialGeometricWeakEquivalences.of_isIso _
    · have hUtop : U = ⊤ := by
        apply Opens.ext; ext x
        simp only [Opens.coe_top, Set.mem_univ, iff_true]
        by_contra hx
        apply hUbot
        apply Opens.ext; ext y
        have hy : y = x := Subsingleton.elim y x
        subst hy
        simp [hx]
      have hTopMem : (⊤ : Opens PUnit) ∈ S := by
        obtain ⟨W, hWS, hxW⟩ := Set.mem_iUnion₂.mp (hCov (show PUnit.unit ∈ (U : Set PUnit) by
          rw [hUtop]; trivial))
        have hWtop : W = ⊤ := by
          apply Opens.ext; ext y
          have hy : y = PUnit.unit := Subsingleton.elim y PUnit.unit
          subst hy
          simp only [Opens.coe_top, Set.mem_univ, iff_true]
          exact hxW
        exact hWtop ▸ hWS
      have hTopNonempty : Nonempty ((R.obj (op (⊤ : Opens PUnit))) _⦋0⦌) :=
        (trivialFibration_to_sieve_nonempty_connected r hr ⊤ hTopMem).1
      let vTop : (R.obj (op (⊤ : Opens PUnit))) _⦋0⦌ := hTopNonempty.some
      have hInit₁ : IsInitial
          (simplicialPresheafMappingSpace (representableSimplicialPresheaf U) emptySheafOnPUnit) :=
        IsInitial.ofUniqueHom
          (fun _ ↦
            { app q := TypeCat.ofHom fun α ↦
                let p : ((presheafTensor (representableSimplicialPresheaf U) (stdSimplex.obj q.unop)).obj
                  (op U)) _⦋0⦌ := (ULift.up (PLift.up (Set.mem_Iic.mpr le_rfl)), stdSimplex.obj₀Equiv.symm 0)
                (hUbot (((α.app (op U)).app (op ⦋0⦌) p).down)).elim
              naturality q₂ _ _ := by
                ext α
                let p : ((presheafTensor (representableSimplicialPresheaf U) (stdSimplex.obj q₂.unop)).obj
                  (op U)) _⦋0⦌ := (ULift.up (PLift.up (Set.mem_Iic.mpr le_rfl)), stdSimplex.obj₀Equiv.symm 0)
                exact (hUbot (((α.app (op U)).app (op ⦋0⦌) p).down)).elim })
          (fun _ _ ↦ by
            ext q α
            let p : ((presheafTensor (representableSimplicialPresheaf U) (stdSimplex.obj q.unop)).obj
              (op U)) _⦋0⦌ := (ULift.up (PLift.up (Set.mem_Iic.mpr le_rfl)), stdSimplex.obj₀Equiv.symm 0)
            exact (hUbot (((α.app (op U)).app (op ⦋0⦌) p).down)).elim)
      have hInit₂ : IsInitial (simplicialPresheafMappingSpace R emptySheafOnPUnit) :=
        IsInitial.ofUniqueHom
          (fun _ ↦
            { app q := TypeCat.ofHom fun α ↦
                let p : ((presheafTensor R (stdSimplex.obj q.unop)).obj (op (⊤ : Opens PUnit))) _⦋0⦌ :=
                  (vTop, stdSimplex.obj₀Equiv.symm 0)
                (hUbot (hUtop.trans (((α.app (op (⊤ : Opens PUnit))).app (op ⦋0⦌) p).down))).elim
              naturality q₂ _ _ := by
                ext α
                let p : ((presheafTensor R (stdSimplex.obj q₂.unop)).obj (op (⊤ : Opens PUnit))) _⦋0⦌ :=
                  (vTop, stdSimplex.obj₀Equiv.symm 0)
                exact (hUbot (hUtop.trans (((α.app (op (⊤ : Opens PUnit))).app (op ⦋0⦌) p).down))).elim })
          (fun _ _ ↦ by
            ext q α
            let p : ((presheafTensor R (stdSimplex.obj q.unop)).obj (op (⊤ : Opens PUnit))) _⦋0⦌ :=
              (vTop, stdSimplex.obj₀Equiv.symm 0)
            exact (hUbot (hUtop.trans (((α.app (op (⊤ : Opens PUnit))).app (op ⦋0⦌) p).down))).elim)
      have hIso : IsIso (simplicialPresheafMappingPrecomp emptySheafOnPUnit
          (r ≫ sieveInclusion hS hU)) :=
        isIso_of_isInitial hInit₁ hInit₂ _
      exact simplicialGeometricWeakEquivalences.of_isIso _
  refine ⟨hSheaf, fun hConn ↦ ?_⟩
  obtain ⟨v⟩ := homotopyDim_le_of_hasCoveringDimLE_opens
    (hasCoveringDimLE_zero_of_subsingleton (X := PUnit))
    emptySheafOnPUnit
    (fun V ↦ constSSet_kanComplex (PLift (V = ⊥)))
    hSheaf
    hConn
  have hv : (⊤ : Opens PUnit) = ⊥ := v.down
  have hMem : PUnit.unit ∈ ((⊤ : Opens PUnit) : Set PUnit) := trivial
  rw [hv] at hMem
  exact hMem

end

end HigherToposTheory.Examples.CoveringDimensionHomotopyDim
