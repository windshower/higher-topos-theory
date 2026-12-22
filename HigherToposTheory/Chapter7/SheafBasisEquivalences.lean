module

public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PosetConeCofinality

/-!
# Equivalences of sheaves are detected on a basis closed under intersections

Let `B` be a basis of the topology of `X` which is closed under binary intersections, and let `C` be
a quasicategory. We show that a morphism `F ⟶ G` of `C`-valued sheaves on `X` is an equivalence if
`F(V) ⟶ G(V)` is an equivalence for every `V` in `B`.

For general `C` and `X` the condition on intersections cannot be dropped. In [HTT Counterexample
6.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704), Lurie considers the sheaf of
`k`-modules on the Hilbert cube `Q` given by Borel–Moore homology. It vanishes on all open subsets
homeomorphic to `Q × [0, 1)`, and these form a basis of the topology, but its global sections are
not zero.

## Proof

Let `U` be an open subset. The members of `B` contained in `U` generate a covering sieve `S` of `U`,
so `F(U)` is the limit of `F` over `S`. For `V` in `S` the members `W` of `B` with `V ⊆ W ⊆ U` are
closed under intersections, so the nerve of the poset which they form is weakly contractible. By
Quillen's Theorem A the members of `B` contained in `U` are cofinal in `S`, and `F(U)` is the limit
of `F` over them. In other words, every sheaf is a pointwise right Kan extension of its restriction
to `B`. Restriction to `B` is fully faithful on such diagrams, and equivalences of diagrams on `B`
are detected pointwise.

## Main results

- `IsSheaf.isLimitDiagram_posetCone_basis`: `F(U)` is the limit over the members of `B` below `U`.
- `IsSheaf.isPointwiseRightKanExtension_basis`: sheaves are right Kan extensions from `B`.
- `isIso_homMk_of_forall_mem_basis`: equivalences are detected on `B`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.PointwiseKanExtension
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}} [C.Quasicategory] {B : Set (Opens X)}

/-- **Sections as limits over a basis.** Let `B` be a basis of `X` closed under binary
intersections and `F` a sheaf. Then `F(U)` is the limit of `F` over the members of `B` contained in
`U`, for every open subset `U`. -/
theorem IsSheaf.isLimitDiagram_posetCone_basis (hB : Opens.IsBasis B)
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) {F : nerve (Opens X)ᵒᵖ ⟶ C} (hF : IsSheaf F)
    (U : Opens X) : IsLimitDiagram (posetCone (· ∈ B) U ≫ F) := by
  let S : Set (Opens X) := {V | ∃ W ∈ B, V ≤ W ∧ W ≤ U}
  have hS : IsCoveringSieve U S := by
    refine ⟨fun V W hWV ⟨W', hW', h, h'⟩ ↦ ⟨W', hW', hWV.trans h, h'⟩,
      fun V ⟨W, _, h, h'⟩ ↦ h.trans h', fun x hx ↦ ?_⟩
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 hB hx
    exact Set.mem_iUnion₂.2 ⟨V, ⟨V, hV, le_rfl, hVU⟩, hxV⟩
  -- The members of `B` contained in `U`.
  exact (isLimitDiagram_posetCone_iff_of_subset F (Q₁ := (· ∈ S))
    (fun V hVU hV ↦ ⟨V, hV, le_rfl, hVU⟩)
    fun V _ ⟨W, hW, hVW, hWU⟩ ↦ ⟨⟨W, hWU, hW, hVW⟩, .inr fun W₁ h₁ W₂ h₂ ↦ ⟨W₁ ⊓ W₂,
      ⟨inf_le_left.trans h₁.1, hinf _ h₁.2.1 _ h₂.2.1, le_inf h₁.2.2 h₂.2.2⟩,
      inf_le_left, inf_le_right⟩⟩).2 (hF U S hS)

/-- **Sheaves are right Kan extensions from a basis.** If the basis `B` of `X` is closed under
binary intersections, then every sheaf is a pointwise right Kan extension of its restriction to `B`.
The converse direction, for a restriction which satisfies descent, is
`isSheaf_of_isPointwiseRightKanExtension`. -/
theorem IsSheaf.isPointwiseRightKanExtension_basis (hB : Opens.IsBasis B)
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) {F : nerve (Opens X)ᵒᵖ ⟶ C} (hF : IsSheaf F) :
    IsPointwiseRightKanExtension (posetObjProp (· ∈ B))
      ((fullSubcategory (nerve (Opens X)ᵒᵖ) (posetObjProp (· ∈ B))).ι ≫ F) F := by
  rw [isPointwiseRightKanExtension_iff]
  refine ⟨rfl, fun x ↦ ?_⟩
  obtain ⟨T, rfl⟩ := nerveVertex_surjective x
  change IsLimitDiagram (inducedRightCommaCone _ F (posetOpVertex T.unop))
  rw [isLimitDiagram_inducedRightCommaCone_iff_posetCone]
  exact hF.isLimitDiagram_posetCone_basis hB hinf T.unop

/-- **Equivalences of sheaves are detected on a basis.** Let `B` be a basis of `X` closed under
binary intersections, and let `f : F ⟶ G` be a morphism of sheaves with values in a quasicategory.
If `F(V) ⟶ G(V)` is an equivalence for every `V` in `B`, then `f` is an equivalence. -/
theorem isIso_homMk_of_forall_mem_basis (hB : Opens.IsBasis B)
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) {F G : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌}
    {f : Edge F G} (hf : ∀ V ∈ B, IsIso (homMk (sheafValueMap f V))) : IsIso (homMk f) := by
  let N := nerve (Opens X)ᵒᵖ
  let P := posetObjProp (fun V : Opens X ↦ V ∈ B)
  let : ((ihom N).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (fullSubcategory N P : SSet.{u})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hle : sheavesOfSpace X C ≤ pointwiseRightExtensions N P C := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    exact fun v ↦ IsSheaf.isPointwiseRightKanExtension_basis hB hinf (hx v)
  have hR : Subcomplex.homOfLE hle ≫ pointwiseRightRestriction N P C ≫
      (commaLimitDiagrams N P C).ι =
        (sheavesOfSpace X C).ι ≫ (pre (fullSubcategory N P).ι).app C := by
    rw [pointwiseRightRestriction_ι, ← Category.assoc, Subcomplex.homOfLE_ι]
  -- The restriction of `f` to `B` is a pointwise equivalence.
  let g := f.map (Subcomplex.homOfLE hle)
  let r := g.map (pointwiseRightRestriction N P C)
  have hr : IsIso (homMk (r.map (commaLimitDiagrams N P C).ι)) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2
      fun s ↦ ?_
    obtain ⟨T, hT⟩ := nerveVertex_surjective s.val
    have hs : T.unop ∈ B := by
      have hP := (mem_fullSubcategory_obj_zero P s.val).1 s.property
      rw [← hT] at hP
      exact hP
    have hev : (sheavesOfSpace X C).ι ≫ evalAtVertex (posetOpVertex T.unop) C =
        Subcomplex.homOfLE hle ≫ pointwiseRightRestriction N P C ≫
          (commaLimitDiagrams N P C).ι ≫ evalAtVertex s C := by
      rw [← Category.assoc (pointwiseRightRestriction N P C), ← Category.assoc, hR, Category.assoc,
        pre_app_comp_evalAtVertex]
      change _ = _ ≫ evalAtVertex s.val C
      rw [← hT]
    have h := hf T.unop hs
    unfold sheafValueMap at h
    rw [isIso_homMk_ofEq_iff] at h
    exact isIso_homMk_of_edge_eq
      (f.map ((sheavesOfSpace X C).ι ≫ evalAtVertex (posetOpVertex T.unop) C)) _
      (congrArg (fun φ : (sheavesOfSpace X C : SSet.{u}) ⟶ C ↦ φ.app (op ⦋1⦌) f.edge) hev) h
  have hr' : IsIso (homMk r) := by
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (commaLimitObjects N P C)).ordinary
    have : IsIso ((mapHomotopyCategory (commaLimitDiagrams N P C).ι).map (homMk r)) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact hr
    exact ff.isIso_of_isIso_map (homMk r)
  -- Restriction to `B` is conservative on right Kan extensions.
  have hg : IsIso (homMk g) := by
    obtain ⟨ff⟩ := fullyFaithful_homotopyCategory_of_trivialKanFibrations _
      (trivialKanFibrations_pointwiseRightRestriction N P C)
    have : IsIso ((mapHomotopyCategory (pointwiseRightRestriction N P C)).map (homMk g)) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact hr'
    exact ff.isIso_of_isIso_map (homMk g)
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X C)).ordinary
  have : IsIso ((mapHomotopyCategory (sheavesOfSpace X C).ι).map (homMk f)) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    have h := (mapHomotopyCategory (pointwiseRightExtensions N P C).ι).map_isIso (homMk g)
    rw [SSet.mapHomotopyCategory_map_homMk] at h
    exact h
  exact ff.isIso_of_isIso_map (homMk f)

end

end HigherToposTheory
