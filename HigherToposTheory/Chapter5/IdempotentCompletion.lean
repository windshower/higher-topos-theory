module

public import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
public import HigherToposTheory.Chapter4.EffectiveIdempotents
public import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter5.Presheaves
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import HigherToposTheory.Chapter4.SpacesColimitExistence
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Existence of idempotent completions

[HTT Proposition 5.1.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=339)
(April 2017, printed p. 321). Use the full subcategory of the printed presheaf
quasicategory on retracts of Yoneda vertices. The original quasicategory lies
in the universe of the space values, and its Yoneda map is lifted degreewise
to the universe of the presheaf category.

The colimit criterion of Corollary 4.4.5.14 gives a strict splitting in
spaces because the walking idempotent is small in the universe of the values.
The trivial Kan restriction of Corollary 4.4.5.16 then splits simultaneous
families of idempotents in the printed presheaf category.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem small_idem : FunctorToTypes.Small.{u} (Idem : SSet.{u + 1}) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let arrows (s : ComposableArrows WalkingIdempotent.{u+1} n)
        (i j : Fin (n + 1)) (h : i ≤ j) : WalkingIdempotentEnd :=
      (s.map (homOfLE h) : ULift WalkingIdempotentEnd).down
    refine small_of_injective (f := arrows) ?_
    intro s t h
    refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro i j f
    apply heq_of_eq
    exact ULift.ext (congrFun (congrFun (congrFun h i) j) (leOfHom f))

/-- Small spaces are idempotent complete. The index `Idem` is small in the
value universe, even though the category of spaces occupies its successor. -/
theorem isIdempotentComplete_spaces : IsIdempotentComplete spaces.{u} := by
  intro F
  let := small_idem.{u}
  exact (idempotent_extends_iff_hasColimit F).2 (exists_colimitDiagram_spaces F)

/-- Coherent idempotents split in any functor quasicategory with idempotent
complete target. Uncurrying and swapping factors identifies a coherent
idempotent with a family to which the original trivial Kan restriction applies. -/
theorem IsIdempotentComplete.functorSimplicialSet {C : SSet.{u}} [C.Quasicategory]
    (hC : IsIdempotentComplete C) (K : SSet.{u}) : IsIdempotentComplete ((ihom K).obj C) := by
  intro F
  let p := (pre idemToIdemPlus.{u}).app C
  let f : K ⟶ (ihom (Idem : SSet.{u})).obj C := curry ((β_ Idem K).hom ≫ uncurry F)
  have hp : trivialKanFibrations p := (trivialKanFibrations_strongRetractionRestrictions C hC).2
  have : HasLiftingProperty (initial.to K) p :=
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ hp) _ inferInstance
  have sq : CommSq (initial.to ((ihom IdemPlus.{u}).obj C)) (initial.to K) p f :=
    ⟨initial.hom_ext _ _⟩
  let l := sq.lift
  have hl : l ≫ (pre idemToIdemPlus).app C = f := sq.fac_right
  have h : (idemToIdemPlus ▷ K) ≫ uncurry l = (β_ Idem K).hom ≫ uncurry F := by
    rw [← uncurry_pre_app, hl]
    exact uncurry_curry _
  refine ⟨curry ((β_ IdemPlus K).inv ≫ uncurry l), ?_⟩
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_inv_naturality_right_assoc,
    h, Iso.inv_hom_id_assoc]

/-- The printed presheaf category is idempotent complete. -/
theorem isIdempotentComplete_presheaves (C : SSet.{u}) : IsIdempotentComplete (presheaves C) :=
  isIdempotentComplete_spaces.functorSimplicialSet _

/-- A strong retraction gives a retract of its `X` vertex via the original
weak retraction diagram on `Ret`. -/
def StrongRetractionDiagram.retract {C : SSet.{u}} (R : StrongRetractionDiagram C) :
    Retract (HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)))
      (HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex WalkingRetract.X))) :=
  WeakRetractionDiagram.retractInHomotopyCategory (Ret.{u}.ι ≫ R)

/-- A full subcategory stable under retracts inherits idempotent completeness.
The ambient strong retraction lands in it at both vertices and hence in
every simplicial degree. -/
theorem IsIdempotentComplete.fullSubcategory {C : SSet.{u}} (hC : IsIdempotentComplete C)
    (P : ObjectProperty C.HomotopyCategory) [P.IsStableUnderRetracts] :
    IsIdempotentComplete (HigherToposTheory.fullSubcategory C P : SSet.{u}) := by
  intro F
  let i := (HigherToposTheory.fullSubcategory C P).ι
  obtain ⟨R, hR⟩ := hC (F ≫ i)
  let x : (Idem : SSet.{u}) _⦋0⦌ := nerveVertex (SingleObj.star _)
  have hx : R.app (op ⦋0⦌) (nerveVertex WalkingRetract.X) = (F ≫ i).app (op ⦋0⦌) x :=
    ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) x
  have hX : P (HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex WalkingRetract.X))) := by
    rw [hx]
    exact (mem_fullSubcategory_obj_zero P _).1 (F.app (op ⦋0⦌) x).property
  have hY := P.prop_of_retract R.retract hX
  have hRange : Subcomplex.range R ≤ HigherToposTheory.fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨a, rfl⟩ := nerveVertex_surjective v
    cases a
    · exact hX
    · exact hY
  refine ⟨Subcomplex.lift R hRange, (cancel_mono i).1 ?_⟩
  rw [Category.assoc, Subcomplex.lift_ι, hR]

/-- The objects of the printed presheaf category that are retracts of actual
Yoneda vertices. -/
@[expose]
def printedYonedaRetractObjects (C : SSet.{u}) : ObjectProperty (presheaves C).HomotopyCategory :=
  (ObjectProperty.ofObj (fun x ↦ HomotopyCategory.mk
    ((printedYonedaEmbedding C).app (op ⦋0⦌) x))).retractClosure

/-- The idempotent completion in the proof of HTT Proposition 5.1.4.2. -/
abbrev idempotentCompletion (C : SSet.{u}) : (presheaves C).Subcomplex :=
  fullSubcategory (presheaves C) (printedYonedaRetractObjects C)

instance idempotentCompletion.quasicategory (C : SSet.{u}) :
    (idempotentCompletion C : SSet.{u+1}).Quasicategory :=
  fullSubcategory_quasicategory _

/-- The corestriction of the literal printed Yoneda embedding. -/
def printedYonedaToIdempotentCompletion (C : SSet.{u}) :
    (SSet.uliftFunctor.{u+1,u}).obj C ⟶ (idempotentCompletion C : SSet.{u+1}) :=
  Subcomplex.lift (printedYonedaEmbedding C)
    (range_le_fullSubcategory_of_vertices (printedYonedaRetractObjects C) _ fun x ↦
      ⟨_, ObjectProperty.ofObj.mk x, ⟨Retract.refl _⟩⟩)

@[reassoc (attr := simp)]
theorem printedYonedaToIdempotentCompletion_ι (C : SSet.{u}) :
    printedYonedaToIdempotentCompletion C ≫ (idempotentCompletion C).ι =
      printedYonedaEmbedding C :=
  Subcomplex.lift_ι _ _

/-- The actual inclusion of the completion induces isomorphisms of right
mapping spaces, so full faithfulness of printed Yoneda passes to its corestriction. -/
theorem printedYonedaToIdempotentCompletion_isFullyFaithful (C : SSet.{u}) [C.Quasicategory] :
    SimplicialMap.IsFullyFaithful (printedYonedaToIdempotentCompletion C) := by
  let U := (SSet.uliftFunctor.{u+1,u}).obj C
  let : U.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let j := printedYonedaToIdempotentCompletion C
  let i := (idempotentCompletion C).ι
  have hj : SimplicialMap.IsFullyFaithful (j ≫ i) :=
    (printedYonedaToIdempotentCompletion_ι C).symm ▸ printedYonedaEmbedding_isFullyFaithful C
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    at hj ⊢
  intro x y
  let a := LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y
  let b := LeanFormalizations.Quasicategories.rightMappingSpaceMap i
    (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
  let : IsIso b := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (i.app (op ⦋0⦌) (j.app (op ⦋0⦌) x)) (i.app (op ⦋0⦌) (j.app (op ⦋0⦌) y))
  have h := hj x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan a).1
    (categoricalEquivalences.of_postcomp a b (categoricalEquivalences.of_isIso b)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan (a ≫ b)).2 h))

/-- Every vertex of the completion is a retract of an actual Yoneda image
vertex inside the completion. -/
theorem printedYonedaToIdempotentCompletion_retractDense (C : SSet.{u})
    (y : (idempotentCompletion C : SSet.{u+1}) _⦋0⦌) :
    ∃ x : ((SSet.uliftFunctor.{u+1,u}).obj C) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y)
        (HomotopyCategory.mk ((printedYonedaToIdempotentCompletion C).app (op ⦋0⦌) x))) := by
  obtain ⟨_, ⟨x⟩, ⟨r⟩⟩ := (mem_fullSubcategory_obj_zero (printedYonedaRetractObjects C) _).1 y.property
  let F := mapHomotopyCategory (idempotentCompletion C).ι
  let y' := HomotopyCategory.mk y
  let x' := HomotopyCategory.mk ((printedYonedaToIdempotentCompletion C).app (op ⦋0⦌) x)
  obtain ⟨hF⟩ := (isFullyFaithful_fullSubcategory_ι (printedYonedaRetractObjects C)).ordinary
  change Retract (F.obj y') (F.obj x') at r
  refine ⟨x, ⟨⟨hF.preimage r.i, hF.preimage r.r, ?_⟩⟩⟩
  apply hF.map_injective
  rw [Functor.map_comp, hF.map_preimage, hF.map_preimage, r.retract]
  exact (F.map_id y').symm

/-- The retract density of the corestriction is realized by a diagram on the
original walking weak retraction `Ret` inside the completion. -/
theorem printedYonedaToIdempotentCompletion_exists_weakRetraction (C : SSet.{u})
    (y : (idempotentCompletion C : SSet.{u+1}) _⦋0⦌) :
    ∃ x : ((SSet.uliftFunctor.{u+1,u}).obj C) _⦋0⦌,
      ∃ W : WeakRetractionDiagram (idempotentCompletion C : SSet.{u+1}),
        W.objY = y ∧ W.objX = (printedYonedaToIdempotentCompletion C).app (op ⦋0⦌) x := by
  obtain ⟨x, ⟨r⟩⟩ := printedYonedaToIdempotentCompletion_retractDense C y
  obtain ⟨W, hY, hX, _, _⟩ := exists_weakRetractionDiagram_of_retract r
  exact ⟨x, W, hY, hX⟩

/-- Every coherent idempotent in the actual completion splits there. -/
theorem isIdempotentComplete_idempotentCompletion (C : SSet.{u}) :
    IsIdempotentComplete (idempotentCompletion C : SSet.{u+1}) := by
  let : (printedYonedaRetractObjects C).IsStableUnderRetracts :=
    ⟨fun r ⟨z, hz, ⟨s⟩⟩ ↦ ⟨z, hz, ⟨r.trans s⟩⟩⟩
  exact (isIdempotentComplete_presheaves C).fullSubcategory _

/-- **HTT Definition 5.1.4.1.** A functor exhibits an idempotent completion
when it is fully faithful, the target is idempotent complete, and each
target vertex is a retract of an image vertex. -/
structure IsIdempotentCompletion {C D : SSet.{u}} (f : C ⟶ D) : Prop where
  isFullyFaithful : SimplicialMap.IsFullyFaithful f
  isIdempotentComplete : IsIdempotentComplete D
  retractDense : ∀ y : D _⦋0⦌, ∃ x : C _⦋0⦌, Nonempty
    (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (f.app (op ⦋0⦌) x)))

/-- **HTT Proposition 5.1.4.2.** The literal Yoneda corestriction into the
full subcategory of retracts of Yoneda vertices is an idempotent completion.
The relative universe `u` is arbitrary, and the source of the corestriction
is the degreewise lift of the given quasicategory. -/
theorem printedYonedaToIdempotentCompletion_isIdempotentCompletion (C : SSet.{u}) [C.Quasicategory] :
    IsIdempotentCompletion (printedYonedaToIdempotentCompletion C) :=
  ⟨printedYonedaToIdempotentCompletion_isFullyFaithful C,
    isIdempotentComplete_idempotentCompletion C,
    printedYonedaToIdempotentCompletion_retractDense C⟩

/-- In the presheaf universe, a degreewise lift of any quasicategory admits
an idempotent completion. -/
theorem exists_idempotentCompletion (C : SSet.{u}) [C.Quasicategory] :
    ∃ D : SSet.{u+1}, D.Quasicategory ∧
      ∃ f : (SSet.uliftFunctor.{u+1,u}).obj C ⟶ D, IsIdempotentCompletion f :=
  ⟨idempotentCompletion C, inferInstance, printedYonedaToIdempotentCompletion C,
    printedYonedaToIdempotentCompletion_isIdempotentCompletion C⟩

end

end HigherToposTheory
