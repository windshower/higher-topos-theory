import HigherToposTheory.Chapter3.MarkedMappingSpaces
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-! HTT §3.1.3 (mapping spaces), Remark 3.1.3.1 and the first assertion of Remark 3.1.3.4.

Over `S = Δ⁰` with `X = K♭`, every simplex of `Map♭(K♭, Q♮) = Qᴷ` is compatible with the
projections, so `Map♭_{Δ⁰}(K♭, Q♮)` is the functor ∞-category `Fun(K, Q)` and `Map♯_{Δ⁰}(K♭, Q♮)`
is its equivalence core. For `K = Δ⁰` and `Q = Δ¹`, the edge of `Map♭_{Δ⁰}((Δ⁰)♭, (Δ¹)♮)` whose
transpose is the projection `Δ¹ × Δ⁰ ⟶ Δ¹` is not in `Map♯_{Δ⁰}((Δ⁰)♭, (Δ¹)♮)`: its value is the
nondegenerate edge of `Δ¹`, which is not Cartesian over the point. For the marked anodyne map
`(Λ²₁)♭ ⊆ (Δ²)♭` over `Δ⁰`, Remark 3.1.3.4 gives the trivial Kan fibration
`Fun(Δ², Q) ⟶ Fun(Λ²₁, Q)`. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedMappingSpacesTests

noncomputable section

/-! ### The definitions -/

example (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ MarkedSSet.flatMap X Y) ≃ (flat.obj K ⊗ X ⟶ Y) :=
  flatMapEquiv K X Y

example (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) ≃ (sharp.obj K ⊗ X ⟶ Y) :=
  sharpMapEquiv K X Y

example {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (flatMapOver X Y : SSet.{u})) ≃
      {φ : flat.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  flatMapOverEquiv K X Y

example {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (sharpMapOver X Y : SSet.{u})) ≃
      {φ : sharp.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  sharpMapOverEquiv K X Y

-- Maps `K♯ ⟶ Z` are maps into the marked core.
example (K : SSet.{u}) (Z : MarkedSSet.{u}) :
    (sharp.obj K ⟶ Z) ≃ (K ⟶ (markedCore Z : SSet.{u})) :=
  sharpHomEquivMarkedCore K Z

/-! ### Over the point: functor ∞-categories -/

/-- `K♭` over `Δ⁰`. -/
abbrev flatOverPoint (K : SSet.{u}) : MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk (flat.obj K) (stdSimplex.isTerminalObj₀.from K)

/-- `Q♮` for the Cartesian fibration `Q ⟶ Δ⁰` of an ∞-category `Q`, over `Δ⁰`. -/
abbrev naturalOverPoint (Q : SSet.{u}) [Q.Quasicategory] : MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk (natural _ (isCartesianFibration_toPoint Q)) (stdSimplex.isTerminalObj₀.from Q)

-- Over the point, `Map♭_{Δ⁰}(K♭, Q♮)` is all of `Map♭(K♭, Q♮)`, which is all of `Qᴷ`.
example (K Q : SSet.{u}) [Q.Quasicategory] :
    flatMapOver (flatOverPoint K) (naturalOverPoint Q) = ⊤ :=
  flatMapOver_eq_top_of_isTerminal stdSimplex.isTerminalObj₀ _ _

example (K Q : SSet.{u}) [Q.Quasicategory] :
    ihomSubcomplex (flat.obj K) (natural _ (isCartesianFibration_toPoint Q)) = ⊤ :=
  ihomSubcomplex_flat_eq_top K _

-- Remark 3.1.3.1 over the point: `Fun(K, Q)` is an ∞-category and its marked part is its core.
example (K Q : SSet.{u}) [Q.Quasicategory] :
    (flatMapOver (flatOverPoint K) (naturalOverPoint Q) : SSet.{u}).Quasicategory :=
  quasicategory_flatMapOver_natural _ _

example (K Q : SSet.{u}) [Q.Quasicategory] :
    sharpMapOver (flatOverPoint K) (naturalOverPoint Q) =
      equivalenceCore (flatMapOver (flatOverPoint K) (naturalOverPoint Q) : SSet.{u}) :=
  sharpMapOver_natural_eq_equivalenceCore _ _

example (K Q : SSet.{u}) [Q.Quasicategory] :
    (sharpMapOver (flatOverPoint K) (naturalOverPoint Q) : SSet.{u}).KanComplex :=
  (isGreatest_kanSubcomplex_sharpMapOver_natural _ _).1

/-! ### An unmarked edge -/

/-- The transpose `(Δ¹)♭ × (Δ⁰)♭ ⟶ (Δ¹)♮` of the edge `η`: the projection to `Δ¹`. -/
def ηTranspose : {φ : flat.obj Δ[1] ⊗ (flatOverPoint (Δ[0] : SSet.{u})).left ⟶
    (naturalOverPoint (Δ[1] : SSet.{u})).left //
      φ ≫ (naturalOverPoint Δ[1]).hom = snd _ _ ≫ (flatOverPoint Δ[0]).hom} :=
  ⟨fst _ _ ≫ (flatHomEquiv _ _).symm (𝟙 _), hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- The edge `η` of `Map♭_{Δ⁰}((Δ⁰)♭, (Δ¹)♮)`, the nondegenerate edge of `Fun(Δ⁰, Δ¹) = Δ¹`. -/
def η : (Δ[1] : SSet.{u}) ⟶ (flatMapOver (flatOverPoint Δ[0]) (naturalOverPoint Δ[1]) : SSet.{u}) :=
  (flatMapOverEquiv Δ[1] _ _).symm ηTranspose

/-- Negative: `η` does not lie in `Map♯_{Δ⁰}((Δ⁰)♭, (Δ¹)♮)`. A factorization through it would give
a marked map `(Δ¹)♯ × (Δ⁰)♭ ⟶ (Δ¹)♮` restricting to the projection, which would make the
nondegenerate edge of `Δ¹` Cartesian over the point. -/
private theorem not_sharp : ¬ ∃ g : (Δ[1] : SSet.{u}) ⟶
    (sharpMapOver (flatOverPoint Δ[0]) (naturalOverPoint Δ[1]) : SSet.{u}),
      g ≫ (sharpMapOver (flatOverPoint Δ[0]) (naturalOverPoint Δ[1])).ι = η := by
  rintro ⟨g, hg⟩
  have h := flatMapOverEquiv_comp_sharpMapOver_ι Δ[1] _ _ g
  rw [hg, η, Equiv.apply_symm_apply] at h
  let ψ := (sharpMapOverEquiv Δ[1] _ _ g).1
  -- The edge `Δ¹ ⟶ Δ¹ × Δ⁰` with first coordinate the identity, marked in `(Δ¹)♯ × (Δ⁰)♭`.
  let e : (Δ[1] : SSet.{u}) ⟶ (sharp.obj Δ[1] ⊗ (flatOverPoint (Δ[0] : SSet.{u})).left).obj :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hc : e ≫ ψ.hom ∈ (naturalOverPoint (Δ[1] : SSet.{u})).left.marked :=
    ψ.map_mem ⟨trivial, mem_flat_stdSimplex_zero_marked _⟩
  have he : e ≫ ψ.hom = 𝟙 _ := by
    have h' := congrArg (fun φ : flat.obj Δ[1] ⊗ (flatOverPoint (Δ[0] : SSet.{u})).left ⟶
        (naturalOverPoint (Δ[1] : SSet.{u})).left ↦
      (show (Δ[1] : SSet.{u}) ⟶ (flat.obj Δ[1] ⊗ (flatOverPoint (Δ[0] : SSet.{u})).left).obj
        from e) ≫ φ.hom) h
    simp only [ηTranspose, comp_hom, whiskerRight_hom, flatToSharp_app_hom, id_whiskerRight,
      fst_hom] at h'
    erw [Category.id_comp, flatHomEquiv_symm_apply_hom, Category.comp_id] at h'
    exact h'.symm.trans (lift_fst _ _)
  rw [he] at hc
  exact not_isCartesianEdge_toPoint hc

-- Positive: Remark 3.1.3.1 identifies the marked part with the equivalence core.
example : sharpMapOver (flatOverPoint (Δ[0] : SSet.{u})) (naturalOverPoint Δ[1]) =
    equivalenceCore (flatMapOver (flatOverPoint Δ[0]) (naturalOverPoint Δ[1]) : SSet.{u}) :=
  sharpMapOver_natural_eq_equivalenceCore _ _

-- With `not_sharp`, the edge `η` is not in the equivalence core of `Fun(Δ⁰, Δ¹)`: it is not an
-- equivalence.
example : SSet.yonedaEquiv (η.{u}) ∉
    (equivalenceCore (flatMapOver (flatOverPoint (Δ[0] : SSet.{u})) (naturalOverPoint Δ[1]) :
      SSet.{u})).obj (Opposite.op ⦋1⦌) := by
  intro h
  rw [← sharpMapOver_natural_eq_equivalenceCore] at h
  refine not_sharp ⟨Subcomplex.lift η ?_, Subcomplex.lift_ι _ _⟩
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv η, Subcomplex.range_eq_ofSimplex,
    Subcomplex.ofSimplex_le_iff]
  exact h

/-! ### Remark 3.1.3.4 -/

/-- The inclusion `(Λ²₁)♭ ⊆ (Δ²)♭` over `Δ⁰`. -/
def hornOverPoint :
    flatOverPoint (Λ[2, 1] : SSet.{u}) ⟶ flatOverPoint (Δ[2] : SSet.{u}) :=
  Over.homMk (flat.map Λ[2, 1].ι) (hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

-- `Fun(Δ², Q) ⟶ Fun(Λ²₁, Q)` is a trivial Kan fibration for every ∞-category `Q`.
example (Q : SSet.{u}) [Q.Quasicategory] :
    trivialKanFibrations (flatMapOverPrecomp hornOverPoint (naturalOverPoint Q)) :=
  trivialKanFibrations_flatMapOverPrecomp_natural hornOverPoint
    (markedAnodyne_flat_map_horn_ι (by decide) (by decide)) _

-- It passes the shared categorical-equivalence test.
example (Q : SSet.{u}) [Q.Quasicategory] :
    SSet.categoricalEquivalences (flatMapOverPrecomp hornOverPoint (naturalOverPoint Q)) :=
  categoricalEquivalences_flatMapOverPrecomp hornOverPoint
    (markedAnodyne_flat_map_horn_ι (by decide) (by decide)) _

/-! ### Precomposition along a proper cofibration over the standard edge -/

private abbrev I : SSet.{0} := Δ[1]

private def boundaryOverEdge :
    MarkedSSetOver.mk (flat.obj (∂Δ[1] : SSet.{0})) (boundary 1).ι ⟶
      MarkedSSetOver.mk (flat.obj I) (𝟙 I) :=
  Over.homMk (flat.map (boundary 1).ι) (MarkedSSet.hom_ext (Category.comp_id _))

-- A section would put the nondegenerate edge in the boundary.
example : ¬ ∃ r : I ⟶ (∂Δ[1] : SSet.{0}), r ≫ (boundary 1).ι = 𝟙 I := by
  rintro ⟨r, hr⟩
  let edge : I _⦋1⦌ := stdSimplex.objMk .id
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hr (Opposite.op ⦋1⦌)) edge
  change (r.app (Opposite.op ⦋1⦌) edge).val = edge at he
  apply stdSimplex.notMem_boundary 1
  change edge ∈ (boundary 1).obj (Opposite.op ⦋1⦌)
  rw [← he]
  exact (r.app (Opposite.op ⦋1⦌) edge).property

private abbrev edgeProjection : I ⨯ coherentIso.{0} ⟶ I := Limits.prod.fst

open LeanFormalizations.Quasicategories in
private theorem edgeProjectionCartesian : IsCartesianFibration edgeProjection := by
  have hJ : rightFibrations (terminal.from coherentIso.{0}) := by
    rintro _ _ _ ⟨_, _⟩
    exact coherentIso.rlp_terminal_from _ inferInstance
  have hp : rightFibrations edgeProjection :=
    rightFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' I coherentIso.{0}).flip hJ
  exact (isCartesianFibration_iff_shared _).2 (cartesianFibrations_of_rightFibrations _ hp)

-- In particular, precomposition lifts the marked last horn in dimension one.
example : HasLiftingProperty (lastHornInclusion 0)
    (markedMapOverPrecomp boundaryOverEdge
      (MarkedSSetOver.mk (natural edgeProjection edgeProjectionCartesian) edgeProjection)) := by
  have hcof : cofibrations boundaryOverEdge.left :=
    (cofibrations_iff _).2 (inferInstanceAs (Mono (boundary 1).ι))
  exact rlp_markedAnodyne_markedMapOverPrecomp boundaryOverEdge hcof
    (rlp_markedAnodyne_naturalHom edgeProjectionCartesian) _
    (markedAnodyne_lastHornInclusion 0)

end

end MarkedMappingSpacesTests
