import HigherToposTheory.Chapter1.FunctorSimplicialSets
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-! HTT Proposition 2.4.7.10 and Corollaries 2.4.7.11 and 2.4.7.12 on concrete witnesses.

The witnesses are:
* the correspondence `Δ² ⟶ Δ¹` collapsing the edge `0 ⟶ 1`, from `C = Δ^{0,1}` to `D = {2}`;
* the product correspondences `C × Δ¹ ⟶ Δ¹` and the arrows of the nerve of a category;
* for the identity `f : Δ¹ ⟶ Δ¹` in Corollary 2.4.7.12, a Cartesian edge over the edge `0 ⟶ 1`
  of the base, from the arrow `0 ⟶ 1` to the identity arrow of `1`, and a non-Cartesian edge
  whose image in `C = Δ¹` is the edge `0 ⟶ 1`;
* the arrows of `Δ¹` with the factors in the order `C × D` of the source, which do not form a
  bifibration. This checks the factor order of Proposition 2.4.7.10. -/

open CategoryTheory Limits HigherToposTheory SSet CartesianMonoidalCategory MonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace ArrowBifibrationsTests

noncomputable section

open SSet.HomotopyCategory (homMk)

/-! ### Proposition 2.4.7.10 -/

/-- The map `Δ² ⟶ Δ¹` sending `0` and `1` to `0` and `2` to `1`. -/
abbrev collapse : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.mkHom
    ⟨fun i ↦ if i = 2 then 1 else 0, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]⟩)

/-- A map from an ∞-category to `Δ¹` is an inner fibration (HTT Proposition 2.3.1.5). -/
instance : InnerFibration collapse.{u} := by
  let e := stdSimplex.isoNerve.{u} 1
  have h : InnerFibration (collapse.{u} ≫ e.hom) :=
    (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  have h' : collapse.{u} = (collapse ≫ e.hom) ≫ e.inv := by simp
  rw [h']
  rw [innerFibration_iff] at h ⊢
  exact innerFibrations.comp_mem _ _ h (innerFibrations.of_isIso _)

-- Proposition 2.4.7.10 for the correspondence `Δ² ⟶ Δ¹`.
example : IsBifibration (correspondenceEndpoints collapse.{u}) :=
  isBifibration_correspondenceEndpoints collapse

-- Proposition 2.4.7.10 for a product correspondence `C × Δ¹ ⟶ Δ¹`.
example (C : SSet.{u}) [C.Quasicategory] :
    IsBifibration (correspondenceEndpoints (snd C (Δ[1] : SSet.{u}))) :=
  isBifibration_correspondenceEndpoints _

/-! ### Corollary 2.4.7.11 -/

example :
    IsBifibration (lift (arrowEndpoint (nerve (Fin 3)) 1) (arrowEndpoint (nerve (Fin 3)) 0)) :=
  isBifibration_arrowEndpoint _

example (C : SSet.{u}) [C.Quasicategory] :
    IsBifibration (lift (arrowEndpoint C 1) (arrowEndpoint C 0) :
      functorSimplicialSet Δ[1] C ⟶ C ⊗ C) :=
  isBifibration_arrowEndpoint C

/-! ### Corollary 2.4.7.12 -/

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    IsCartesianFibration (pullback.fst (arrowEndpoint D 1) f ≫ arrowEndpoint D 0) :=
  isCartesianFibration_arrowTargetPullbackSource f

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D)
    {x y : (pullback (arrowEndpoint D 1) f) _⦋0⦌} (e : Edge x y) :
    IsCartesianEdge (pullback.fst (arrowEndpoint D 1) f ≫ arrowEndpoint D 0)
        (yonedaEquiv.symm e.edge) ↔
      IsIso (homMk (e.map (pullback.snd _ _))) :=
  isCartesianEdge_arrowTargetPullbackSource_iff_isIso f e

/-- The vertex `i` of `Δ¹`. -/
abbrev vertex (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

/-- The edge of `Fun(Δ¹, Δ¹)` from the arrow `0 ⟶ 1` to the identity arrow of `1`, given by
`max : Δ¹ × Δ¹ ⟶ Δ¹`. -/
def maxEdge : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Δ[1] :=
  MonoidalClosed.curry (HornPrism.retraction
    ⟨fun ab ↦ max ab.1 ab.2, fun _ _ h ↦ max_le_max h.1 h.2⟩)

theorem maxEdge_target :
    maxEdge.{u} ≫ arrowEndpoint Δ[1] 1 = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [maxEdge, curry_arrowEndpoint]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro j
  change max (1 : Fin 2) (z j) = 1
  exact max_eq_left (Fin.le_last _)

theorem maxEdge_source :
    maxEdge.{u} ≫ arrowEndpoint Δ[1] 0 = 𝟙 _ := by
  rw [maxEdge, curry_arrowEndpoint]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro j
  change max (0 : Fin 2) (z j) = z j
  exact max_eq_right (Fin.zero_le _)

/-- For `f = 𝟙 : Δ¹ ⟶ Δ¹`, the edge of `Fun(Δ¹, Δ¹) ×_{Δ¹} Δ¹` given by `maxEdge`, whose image
in `C = Δ¹` is the identity of `1`. -/
def cartesianWitness : (Δ[1] : SSet.{u}) ⟶ arrowTargetPullback (𝟙 (Δ[1] : SSet.{u})) :=
  pullback.lift maxEdge (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (by rw [maxEdge_target, Category.comp_id])

-- It lies over the edge `0 ⟶ 1` of `D = Δ¹`.
example : cartesianWitness.{u} ≫ arrowTargetPullbackSource (𝟙 _) = 𝟙 _ := by
  rw [arrowTargetPullbackSource, cartesianWitness, pullback.lift_fst_assoc, maxEdge_source]

-- Its image in `C` is degenerate, so it is Cartesian.
theorem isCartesianEdge_cartesianWitness :
    IsCartesianEdge (arrowTargetPullbackSource (𝟙 (Δ[1] : SSet.{u}))) cartesianWitness := by
  rw [isCartesianEdge_arrowTargetPullbackSource_iff, cartesianWitness, pullback.lift_snd]
  exact (isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_isDegenerateEdge ⟨_, rfl⟩)

/-- The edge of `Fun(Δ¹, Δ¹)` from the identity arrow of `0` to the identity arrow of `1`. -/
def identityEdge : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Δ[1] :=
  MonoidalClosed.curry (snd _ _)

/-- For `f = 𝟙 : Δ¹ ⟶ Δ¹`, the edge of `Fun(Δ¹, Δ¹) ×_{Δ¹} Δ¹` given by `identityEdge`, whose
image in `C = Δ¹` is the edge `0 ⟶ 1`. -/
def nonCartesianWitness : (Δ[1] : SSet.{u}) ⟶ arrowTargetPullback (𝟙 (Δ[1] : SSet.{u})) :=
  pullback.lift identityEdge (𝟙 _)
    (by rw [identityEdge, curry_arrowEndpoint, leftCylinderEndpoint, lift_snd, Category.comp_id])

-- It also lies over the edge `0 ⟶ 1` of `D = Δ¹`, but it is not Cartesian: `0 ⟶ 1` is not an
-- equivalence of `Δ¹`.
example : nonCartesianWitness.{u} ≫ arrowTargetPullbackSource (𝟙 _) = 𝟙 _ := by
  rw [arrowTargetPullbackSource, nonCartesianWitness, pullback.lift_fst_assoc, identityEdge,
    curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]

theorem not_isCartesianEdge_nonCartesianWitness :
    ¬ IsCartesianEdge (arrowTargetPullbackSource (𝟙 (Δ[1] : SSet.{u}))) nonCartesianWitness := by
  rw [isCartesianEdge_arrowTargetPullbackSource_iff, nonCartesianWitness, pullback.lift_snd]
  intro h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 h
  exact stdSimplex_one_false_of_edge I.inv rfl rfl

/-! ### The order of the factors -/

/-- The constant arrow at `0`, a vertex of `Fun(Δ¹, Δ¹)`. -/
abbrev constArrowZero : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Δ[1] :=
  MonoidalClosed.curry (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The edge `(0 ⟶ 1, id₀)` of `Δ¹ × Δ¹`. -/
abbrev sourceStep : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

-- With the source first, as in the statement of Proposition 2.4.7.10 in the source, the arrows of
-- `Δ¹` do not form a bifibration: the first condition with `n = 1` would lift the edge
-- `(0 ⟶ 1, id₀)` from the constant arrow at `0` to an edge ending at an arrow from `1` to `0`.
theorem not_isBifibration_sourceTarget :
    ¬ IsBifibration (lift (arrowEndpoint (Δ[1] : SSet.{u}) 0) (arrowEndpoint Δ[1] 1)) := by
  intro hp
  have hx : constArrowZero.{u} ≫ lift (arrowEndpoint Δ[1] 0) (arrowEndpoint Δ[1] 1) =
      stdSimplex.δ (1 : Fin 2) ≫ sourceStep := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, curry_arrowEndpoint, SSet.comp_const, Category.assoc,
        lift_fst, Category.comp_id, stdSimplex.δ_one_eq_const]
    · rw [Category.assoc, lift_snd, curry_arrowEndpoint, SSet.comp_const, Category.assoc,
        lift_snd, SSet.comp_const]
  obtain ⟨e, -, he⟩ := hp.exists_lift_of_source sourceStep constArrowZero hx ⟨_, lift_snd _ _⟩
  let φ := MonoidalClosed.uncurry (stdSimplex.δ (0 : Fin 2) ≫ e)
  have hφ (i : Fin 2) : leftCylinderEndpoint i _ ≫ φ =
      stdSimplex.δ (0 : Fin 2) ≫ e ≫ arrowEndpoint Δ[1] i := by
    rw [← curry_arrowEndpoint, MonoidalClosed.curry_uncurry, Category.assoc]
  have he₀ : e ≫ arrowEndpoint Δ[1] 0 = 𝟙 _ := by
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) he
  have he₁ : e ≫ arrowEndpoint Δ[1] 1 = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) he
  let ψ : (Δ[1] : SSet.{u}) ⟶ Δ[1] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ φ
  have hψ (i j : Fin 2) (hij : stdSimplex.δ i = SSet.const (stdSimplex.obj₀Equiv.symm j)) :
      stdSimplex.δ i ≫ ψ = stdSimplex.δ (0 : Fin 2) ≫ e ≫ arrowEndpoint Δ[1] j := by
    rw [← hφ, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, leftCylinderEndpoint, lift_fst, hij]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  apply stdSimplex_one_false_of_edge (Edge.mk' (yonedaEquiv ψ))
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hψ 1 0 stdSimplex.δ_one_eq_const, he₀, Category.comp_id,
      stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hψ 0 1 stdSimplex.δ_zero_eq_const, he₁, SSet.comp_const,
      SSet.yonedaEquiv_const]
    rfl

end

end ArrowBifibrationsTests
