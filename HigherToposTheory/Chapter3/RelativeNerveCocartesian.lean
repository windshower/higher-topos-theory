module

public import HigherToposTheory.Chapter3.RelativeNerve
public import HigherToposTheory.Chapter2.CocartesianEdges
import all HigherToposTheory.Chapter3.RelativeNerve
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.FirstOuterHornFilling
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import all LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration

/-!
# CoCartesian fibrancy of relative nerves

The relative nerve of a diagram of quasicategories is coCartesian over the
nerve of its indexing category. Its coCartesian edges are precisely the
edges whose value in the target diagram object is an equivalence. These are
parts (1) and (2) of HTT Proposition 3.2.5.21 (April 2017, printed p. 204,
[PDF p. 222](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=222)).
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

open LeanFormalizations.Quasicategories (hasLift_firstOuterHorn_of_invStruct
  initialVertexHornIso initialVertexHornIso_hom_ι)

variable {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}

/-- The edge in the diagram value at the target of the indexing arrow. -/
abbrev edgeTargetValue (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F) :
    (Δ[1] : SSet.{u}) ⟶ F.obj ((SSet.yonedaEquiv e).base.obj 1) :=
  (SSet.yonedaEquiv e).value 1

/-- The target-value edge is an equivalence, expressed by inverse triangles. -/
@[expose] def IsEquivalenceInTarget (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F) : Prop :=
  Nonempty (Edge.mk' (SSet.yonedaEquiv (edgeTargetValue e))).InvStruct

/-- Reindexing changes the base chain and keeps the target-value edge. -/
theorem isEquivalenceInTarget_reindex_iff {C' : Type u} [SmallCategory C'] (Q : C' ⥤ C)
    (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve (Q ⋙ F)) :
    IsEquivalenceInTarget (e ≫ relativeNerveReindex Q F) ↔ IsEquivalenceInTarget e := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  simp only [IsEquivalenceInTarget, edgeTargetValue, SSet.yonedaEquiv_comp]
  rfl

/-- On a constant base edge the target-value test is the equivalence test
in the actual diagram fiber. -/
theorem isEquivalenceInTarget_fiberInclusion_iff (a : C)
    (e : (Δ[1] : SSet.{u}) ⟶ F.obj a) :
    IsEquivalenceInTarget (e ≫ relativeNerveFiberInclusion F a) ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  simp only [IsEquivalenceInTarget, edgeTargetValue, SSet.yonedaEquiv_comp]
  change Nonempty (Edge.mk' (SSet.yonedaEquiv
    ((constantBaseSimplex F a ⦋1⦌ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))).value
      (Fin.last 1)))).InvStruct ↔ _
  rw [lastValue_constantBaseSimplex, Equiv.symm_apply_apply]
  rfl

private theorem isEquivalence_terminalEvaluation {t : C} (ht : IsTerminal t)
    {e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F} (h : IsEquivalenceInTarget e) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ terminalEvaluation F ht))).InvStruct := by
  obtain ⟨I⟩ := h
  rw [terminalEvaluation_comp]
  change Nonempty (Edge.mk' (SSet.yonedaEquiv
    (edgeTargetValue e ≫ F.map (ht.from _)))).InvStruct
  rw [SSet.yonedaEquiv_comp]
  exact ⟨(I.map _).ofEq rfl⟩

private theorem isEquivalence_terminalEvaluation_iff {t : C} (ht : IsTerminal t)
    {e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F}
    (hLast : (SSet.yonedaEquiv e).base.obj 1 = t) :
    IsEquivalenceInTarget e ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ terminalEvaluation F ht))).InvStruct := by
  refine ⟨isEquivalence_terminalEvaluation ht, fun he ↦ ?_⟩
  let f := F.map (ht.from ((SSet.yonedaEquiv e).base.obj 1))
  have : IsIso f := by
    change IsIso (F.map (ht.from _))
    rw [ht.hom_ext (ht.from _) (eqToHom hLast)]
    infer_instance
  obtain ⟨I⟩ := he
  have hv : e ≫ terminalEvaluation F ht = edgeTargetValue e ≫ f := terminalEvaluation_comp ht e
  have h := I.map (inv f)
  refine ⟨h.ofEq ?_⟩
  rw [Edge.map_edge, Edge.mk'_edge, hv, ← SSet.yonedaEquiv_comp, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]
  rfl

/-- The relative nerve projection of a diagram of quasicategories is an
inner fibration, using inner horn filling in the final diagram value. -/
theorem innerFibration_relativeNerveProjection (hF : ∀ c, (F.obj c).Quasicategory) :
    InnerFibration (relativeNerveProjection F) := by
  constructor
  intro A B j hj
  obtain @⟨n, i, hi₀, hi⟩ := hj
  constructor
  intro a b sq
  apply hasLift_horn_of_terminal_filler hi sq
  intro a' _
  let : ((liftOrdinalChain b ⋙ F).obj (terminalOrdinalVertex (n + 2))).Quasicategory :=
    hF ((liftOrdinalChain b).obj (terminalOrdinalVertex (n + 2)))
  exact Quasicategory.hornFilling hi₀ hi
    (a' ≫ terminalEvaluation _ (terminalOrdinalVertex_isTerminal _))

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence in the target value makes the relative nerve edge
coCartesian: the first outer horn fills after evaluation at the last value. -/
theorem isCocartesianEdge_of_isEquivalenceInTarget (hF : ∀ c, (F.obj c).Quasicategory)
    {e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F} (he : IsEquivalenceInTarget e) :
    IsCocartesianEdge (relativeNerveProjection F) e := by
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
  intro n a b sq hEdge
  apply hasLift_horn_of_terminal_filler (by simp [Fin.lt_def]) sq
  intro a' ha'
  let Q := liftOrdinalChain b
  let t := terminalOrdinalVertex.{u} (0 + n + 2)
  let ht := terminalOrdinalVertex_isTerminal.{u} (0 + n + 2)
  have hTarget : IsEquivalenceInTarget (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ a') :=
    (isEquivalenceInTarget_reindex_iff Q _).1 (by
      rw [Category.assoc, ha']
      exact hEdge.symm ▸ he)
  let f := a' ≫ terminalEvaluation (Q ⋙ F) ht
  let : ((Q ⋙ F).obj t).Quasicategory := hF (Q.obj t)
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : InnerFibration (terminal.from ((Q ⋙ F).obj t)) :=
    (quasicategory_iff_innerFibration _).1 inferInstance
  have sq' : CommSq f (horn (0 + n + 2) 0).ι (terminal.from ((Q ⋙ F).obj t))
      (terminal.from _) := ⟨Subsingleton.elim _ _⟩
  have he' := isEquivalence_terminalEvaluation ht hTarget
  rw [Category.assoc] at he'
  obtain ⟨l⟩ := (hasLift_firstOuterHorn_of_invStruct _ n sq' he').exists_lift
  exact ⟨l.l, l.fac_left.symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_equivalenceLift_over_terminal {t : C} (ht : IsTerminal t)
    (g : (Δ[1] : SSet.{u}) ⟶ nerve C) (hg : (SSet.yonedaEquiv g).obj 1 = t)
    (x : (Δ[0] : SSet.{u}) ⟶ relativeNerve F) (hx : x ≫ relativeNerveProjection F = stdSimplex.δ 1 ≫ g) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ relativeNerve F,
      stdSimplex.δ 1 ≫ l = x ∧ l ≫ relativeNerveProjection F = g ∧
      IsEquivalenceInTarget l ∧ l ≫ terminalEvaluation F ht = stdSimplex.σ 0 ≫ x ≫ terminalEvaluation F ht := by
  let a := initialVertexHornIso.inv ≫ x
  have sq : CommSq a (horn 1 0).ι (relativeNerveProjection F) g := ⟨by
    dsimp only [a]
    rw [Category.assoc, hx, ← initialVertexHornIso_hom_ι]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]⟩
  let v := stdSimplex.σ 0 ≫ x ≫ terminalEvaluation F ht
  have hδσ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
  have hv : a ≫ terminalEvaluation F ht = (horn 1 0).ι ≫ v := by
    apply (cancel_epi initialVertexHornIso.hom).1
    simp only [a, v, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc initialVertexHornIso.hom, initialVertexHornIso_hom_ι,
      ← Category.assoc, hδσ, Category.id_comp]
  obtain ⟨L, hL⟩ := exists_lift_horn_terminal (n := 0) (i := 0) (by decide) ht hg sq v hv
  have hLLast : (SSet.yonedaEquiv L.l).base.obj 1 = t := by
    rw [← projection_comp, L.fac_right, hg]
  refine ⟨L.l, ?_, L.fac_right, (isEquivalence_terminalEvaluation_iff ht hLLast).2 ?_, hL⟩
  · rw [← initialVertexHornIso_hom_ι, Category.assoc, L.fac_left]
    dsimp only [a]
    exact initialVertexHornIso.hom_inv_id_assoc x
  · rw [hL]
    let z := SSet.yonedaEquiv (x ≫ terminalEvaluation F ht)
    have hz : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ F.obj t) = x ≫ terminalEvaluation F ht := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    change Nonempty (Edge.mk' (SSet.yonedaEquiv (stdSimplex.σ 0 ≫ x ≫ terminalEvaluation F ht))).InvStruct
    rw [← hz, SSet.comp_const]
    refine ⟨(Edge.InvStruct.invStructId z).ofEq ?_⟩
    rw [Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual relative nerve of a diagram of quasicategories is a
coCartesian fibration (HTT Proposition 3.2.5.21 (1)). -/
theorem isCocartesianFibration_relativeNerveProjection (hF : ∀ c, (F.obj c).Quasicategory) :
    IsCocartesianFibration (relativeNerveProjection F) := by
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨innerFibration_relativeNerveProjection hF, fun g x hx ↦ ?_⟩
  let Q := liftOrdinalChain g
  let P := isPullback_relativeNerveReindex Q F
  let b := (stdSimplex.isoNerve.{u} 1).hom
  have hx' : x ≫ relativeNerveProjection F = (stdSimplex.δ (1 : Fin 2) ≫ b) ≫ nerveMap Q := by
    rw [Category.assoc, liftOrdinalChain_nerve g]
    exact hx
  let x' := P.lift x (stdSimplex.δ 1 ≫ b) hx'
  let ht := terminalOrdinalVertex_isTerminal.{u} 1
  obtain ⟨l, h₀, hBase, hm, _⟩ := exists_equivalenceLift_over_terminal ht b rfl x'
    (P.lift_snd _ _ _)
  refine ⟨l ≫ relativeNerveReindex Q F, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀, P.lift_fst]
  · rw [Category.assoc, P.w, ← Category.assoc, hBase, liftOrdinalChain_nerve g]
  · exact isCocartesianEdge_of_isEquivalenceInTarget hF ((isEquivalenceInTarget_reindex_iff Q l).2 hm)

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceInTarget_of_isCocartesianEdge_terminal
    (hF : ∀ c, (F.obj c).Quasicategory) {t : C} (ht : IsTerminal t)
    {e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F} (hLast : (SSet.yonedaEquiv e).base.obj 1 = t)
    (hc : IsCocartesianEdge (relativeNerveProjection F) e) : IsEquivalenceInTarget e := by
  let g := e ≫ relativeNerveProjection F
  let x := stdSimplex.δ (1 : Fin 2) ≫ e
  have hg : (SSet.yonedaEquiv g).obj 1 = t := by
    dsimp only [g]
    rw [projection_comp]
    exact hLast
  obtain ⟨l, hl₀, hlp, hl, _⟩ := exists_equivalenceLift_over_terminal ht g hg x (Category.assoc _ _ _)
  have hlCart := isCocartesianEdge_of_isEquivalenceInTarget hF hl
  let σ := stdSimplex.σ (1 : Fin 2) ≫ g
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide :
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))
  let a := horn₂₀.isPushout.desc e l hl₀.symm
  have ha₀ : horn₂₀.ι₀₁ ≫ a = e := horn₂₀.isPushout.inl_desc _ _ _
  have ha₁ : horn₂₀.ι₀₂ ≫ a = l := horn₂₀.isPushout.inr_desc _ _ _
  have hFace₂ : horn₂₀.ι₀₁.{u} ≫ (horn 2 0).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hFace₁ : horn₂₀.ι₀₂.{u} ≫ (horn 2 0).ι = stdSimplex.δ (1 : Fin 3) := by simp
  have sq : CommSq a (horn 2 0).ι (relativeNerveProjection F) σ := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · dsimp only [σ]
      rw [← Category.assoc, ha₀, ← Category.assoc, hFace₂, ← Category.assoc, hδ₂, Category.id_comp]
    · dsimp only [σ]
      rw [← Category.assoc, ha₁, hlp, ← Category.assoc, hFace₁, ← Category.assoc, hδ₁, Category.id_comp]⟩
  have hEdge : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
    apply (cancel_mono (horn 2 0).ι).1
    rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι, hFace₂]
    exact congrArg stdSimplex.map (by decide)
  obtain ⟨T⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 hc 0 sq
    (hEdge.symm ▸ ha₀)).exists_lift
  have hT₂ : stdSimplex.δ (2 : Fin 3) ≫ T.l = e := by
    rw [← hFace₂, Category.assoc, T.fac_left, ha₀]
  have hT₁ : stdSimplex.δ (1 : Fin 3) ≫ T.l = l := by
    rw [← hFace₁, Category.assoc, T.fac_left, ha₁]
  let z := stdSimplex.δ (0 : Fin 3) ≫ T.l
  let : InnerFibration (relativeNerveProjection F) := innerFibration_relativeNerveProjection hF
  have hz : IsCocartesianEdge (relativeNerveProjection F) z := by
    apply (isCocartesianEdge_iff_shared _ _).2
    exact (LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
      (relativeNerveProjection F) T.l (by rw [hT₂]; exact (isCocartesianEdge_iff_shared _ _).1 hc)).2
        (by rw [hT₁]; exact (isCocartesianEdge_iff_shared _ _).1 hlCart)
  have hgTarget : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const (nerveEquiv.symm t) := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ g) = _
    rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_const]
    apply nerveEquiv.injective
    exact hg
  have hzBase : z ≫ relativeNerveProjection F = SSet.const (nerveEquiv.symm t) := by
    dsimp only [z, σ]
    rw [Category.assoc, T.fac_right, ← Category.assoc, hδ₀, Category.assoc, hgTarget, SSet.comp_const]
  let P := isPullback_relativeNerveFiber F t
  let v := P.lift z (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (by rw [hzBase, SSet.comp_const])
  let : (F.obj t).Quasicategory := hF t
  let : InnerFibration (stdSimplex.isTerminalObj₀.from (F.obj t)) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hv : IsCocartesianEdge (stdSimplex.isTerminalObj₀.from (F.obj t)) v := by
    apply (isCocartesianEdge_iff_shared _ _).2
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback P
    rw [P.lift_fst]
    exact (isCocartesianEdge_iff_shared _ _).1 hz
  have hv' := (isCocartesianEdge_iff_invStruct_of_kanBase _ _).1 hv
  have hzEval : z ≫ terminalEvaluation F ht = v := by
    rw [← P.lift_fst z _ _, Category.assoc, relativeNerveFiberInclusion_terminalEvaluation, Category.comp_id]
  let w := SSet.yonedaEquiv (T.l ≫ terminalEvaluation F ht)
  have hw₀ : Nonempty (Edge.mk' ((F.obj t).δ 0 w)).InvStruct := by
    dsimp only [w]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hzEval]
    exact hv'
  have hw₁ : Nonempty (Edge.mk' ((F.obj t).δ 1 w)).InvStruct := by
    dsimp only [w]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hT₁]
    exact isEquivalence_terminalEvaluation ht hl
  have hw₂ : Nonempty (Edge.mk' ((F.obj t).δ 2 w)).InvStruct := by
    obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, H, hH⟩ := Edge.CompStruct.exists_of_simplex w
    rw [← hH] at hw₀ hw₁ ⊢
    obtain ⟨J⟩ := H.invStruct_twoOutOfThree.2.2
      (hw₀.map (·.ofEq H.d₀)) (hw₁.map (·.ofEq H.d₁))
    exact ⟨J.ofEq H.d₂.symm⟩
  dsimp only [w] at hw₂
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hT₂] at hw₂
  exact (isEquivalence_terminalEvaluation_iff ht hLast).2 hw₂

set_option backward.isDefEq.respectTransparency false in
/-- An edge of the actual relative nerve is coCartesian precisely when
its target-value edge is an equivalence (HTT Proposition 3.2.5.21 (2)). -/
theorem isCocartesianEdge_iff_isEquivalenceInTarget (hF : ∀ c, (F.obj c).Quasicategory)
    (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F) :
    IsCocartesianEdge (relativeNerveProjection F) e ↔ IsEquivalenceInTarget e := by
  refine ⟨fun hc ↦ ?_, isCocartesianEdge_of_isEquivalenceInTarget hF⟩
  let g := e ≫ relativeNerveProjection F
  let Q := liftOrdinalChain g
  let P := isPullback_relativeNerveReindex Q F
  let b := (stdSimplex.isoNerve.{u} 1).hom
  have hg : e ≫ relativeNerveProjection F = b ≫ nerveMap Q := (liftOrdinalChain_nerve g).symm
  let e' := P.lift e b hg
  have hc' : IsCocartesianEdge (relativeNerveProjection (Q ⋙ F)) e' := by
    apply (isCocartesianEdge_iff_shared _ _).2
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback P
    rw [P.lift_fst]
    exact (isCocartesianEdge_iff_shared _ _).1 hc
  have hLast : (SSet.yonedaEquiv e').base.obj 1 = terminalOrdinalVertex.{u} 1 := by
    rw [← projection_comp, P.lift_snd]
    rfl
  have hm := isEquivalenceInTarget_of_isCocartesianEdge_terminal
    (fun c ↦ hF (Q.obj c)) (terminalOrdinalVertex_isTerminal 1) hLast hc'
  have hm' := (isEquivalenceInTarget_reindex_iff Q e').2 hm
  rwa [P.lift_fst] at hm'

end HigherToposTheory.RelativeNerve
