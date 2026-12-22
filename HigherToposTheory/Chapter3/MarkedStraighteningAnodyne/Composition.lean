module

public import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConeLifting
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.HornCoordinates
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Prisms
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
import all HigherToposTheory.Chapter3.MarkedCartesianFibrations
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedHornSliceGenerators
import all HigherToposTheory.Chapter3.MarkedPushoutProducts
import all HigherToposTheory.Chapter3.MarkedSimplicialSets
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
import all HigherToposTheory.Chapter3.MarkedTriangleRestrictions
import all Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

/-!
# Straightening of the composition marking generator

The joined triangle produces a square. The two triangle marking changes prove that marking its fourth side is a Cartesian trivial cofibration.
-/

public section

/-! ### Adding the fourth side of the square -/

section

open CategoryTheory MonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.MarkedSSet

universe u

/-- The two triangle marking extensions give the marking enlargement from the
three specified sides of the square to all edges. -/
private theorem markedAnodyne_squareTerminalSides_to_all :
    markedAnodyne.{u} (squareMarkedHom (P := squareTerminalSides) (Q := fun _ _ ↦ True)
      (fun _ _ _ ↦ trivial)) := by
  let p : squareMarked.{u} squareTerminalSides ⟶ squareMarked squareTerminalSidesDiagonal :=
    squareMarkedHom (fun _ _ h ↦ Or.inl h)
  let q : squareMarked.{u} squareTerminalSidesDiagonal ⟶ squareMarked (fun _ _ ↦ True) :=
    squareMarkedHom (fun _ _ _ ↦ trivial)
  have ep : markedAnodyne p :=
    markedAnodyne_squareMarkedHom markedAnodyne_markSubcomplexToSharp_horn_two_one
      squareLower _ (by decide) (by decide) (by decide)
  have eq : markedAnodyne q :=
    markedAnodyne_squareMarkedHom markedAnodyne_markSubcomplexToSharp_horn_two_two
      squareUpper _ (by decide) (by decide) (by decide)
  have e : p ≫ q = squareMarkedHom (P := squareTerminalSides) (Q := fun _ _ ↦ True)
      (fun _ _ _ ↦ trivial) := hom_ext (Category.comp_id _)
  rw [← e]
  exact markedAnodyne.comp_mem _ _ ep eq

private theorem squareTerminalSides_le_squareSides (a b : Fin 2 × Fin 2) :
    squareTerminalSides a b → squareSides a b := by
  rintro (h | ⟨h, h'⟩)
  · exact Or.inr h
  · exact Or.inl (h.trans h'.symm)

/-- Marking just the fourth side is a Cartesian trivial cofibration. The diagonal can
be marked in both source and target when testing Cartesian equivalence. -/
private theorem squareTerminalSides_to_squareSides_trivialCofibration :
    (absoluteCartesianEquivalences ⊓ cofibrations)
      (squareMarkedHom squareTerminalSides_le_squareSides :
        squareMarked.{u} squareTerminalSides ⟶ squareMarked squareSides) := by
  let f : squareMarked.{u} squareTerminalSides ⟶ squareMarked squareSides :=
    squareMarkedHom squareTerminalSides_le_squareSides
  let g : squareMarked.{u} squareSides ⟶ squareMarked (fun _ _ ↦ True) :=
    squareMarkedHom (fun _ _ _ ↦ trivial)
  have hfg : markedAnodyne (f ≫ g) := by
    have he : f ≫ g = squareMarkedHom (P := squareTerminalSides) (Q := fun _ _ ↦ True)
        (fun _ _ _ ↦ trivial) := hom_ext (Category.comp_id _)
    rw [he]
    exact markedAnodyne_squareTerminalSides_to_all
  have hg : markedAnodyne g :=
    markedAnodyne_squareMarkedHom markedAnodyne_markSubcomplexToSharp_horn_two_one
      squareLower _ (by decide) (by decide) (by decide)
  have hf := absoluteCartesianEquivalences.of_postcomp f g
    (absoluteCartesianEquivalences_of_markedAnodyne _ hg)
    (absoluteCartesianEquivalences_of_markedAnodyne _ hfg)
  exact ⟨hf, inferInstanceAs (Mono (𝟙 _))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem all_square_sides_marked_of_terminalSides
    {F G : MarkedSSet.{u}} (p : F ⟶ G) (hp : (absoluteCartesianEquivalences ⊓ cofibrations).rlp p)
    (a : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ F.obj)
    (ha : ∀ e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1],
      squareTerminalSides (squareVertex e 0) (squareVertex e 1) → e ≫ a ∈ F.marked)
    (hb : ∀ e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1],
      squareSides (squareVertex e 0) (squareVertex e 1) → e ≫ a ≫ p.hom ∈ G.marked) :
    ∀ e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1],
      squareSides (squareVertex e 0) (squareVertex e 1) → e ≫ a ∈ F.marked := by
  let A : squareMarked.{u} squareTerminalSides ⟶ F := ofEdgesLift _ _ a ha
  let B : squareMarked.{u} squareSides ⟶ G := ofEdgesLift _ _ (a ≫ p.hom) hb
  let i : squareMarked.{u} squareTerminalSides ⟶ squareMarked squareSides :=
    squareMarkedHom squareTerminalSides_le_squareSides
  have s : CommSq A i p B := ⟨hom_ext (Category.id_comp _).symm⟩
  have := hp i squareTerminalSides_to_squareSides_trivialCofibration
  have h : s.lift.hom = a := (Category.id_comp _).symm.trans (congrArg Hom.hom s.fac_left)
  intro e he
  rw [← h]
  exact s.lift.map_mem (Or.inl he)

end HigherToposTheory.MarkedSSet

end

/-! ### The square in the actual forward Hom -/

section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet

universe u

abbrev SquareOrdinal := ULift.{u} (Fin 4)

def joinedTriangleSquarePath (s : Fin 2 × Fin 2) : SimplicialThickening.Path (⊥ : SquareOrdinal.{u}) ⊤ where
  I := {k | k = ⊥ ∨ k = ⊤ ∨ (k = ULift.up 1 ∧ s.1 = 1) ∨ (k = ULift.up 2 ∧ s.2 = 1)}
  left := Or.inl rfl
  right := Or.inr (Or.inl rfl)
  left_le _ _ := bot_le
  le_right _ _ := le_top

private theorem joinedTriangleSquarePath_mono {s t : ULift.{u} (Fin 2 × Fin 2)} (h : s ≤ t) :
    (joinedTriangleSquarePath.{u} s.down).I ⊆ (joinedTriangleSquarePath.{u} t.down).I := by
  intro k hk
  rcases hk with h₀ | h₃ | ⟨h₁, hs⟩ | ⟨h₂, hs⟩
  · exact Or.inl h₀
  · exact Or.inr (Or.inl h₃)
  · exact Or.inr (Or.inr (Or.inl ⟨h₁, le_antisymm (Fin.le_last _) (hs ▸ h.1)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h₂, le_antisymm (Fin.le_last _) (hs ▸ h.2)⟩))

def joinedTriangleSquareFunctor :
    ULift.{u} (Fin 2 × Fin 2) ⥤ SimplicialThickening.Path (⊥ : SquareOrdinal.{u}) ⊤ where
  obj s := joinedTriangleSquarePath s.down
  map f := InducedCategory.homMk (homOfLE (joinedTriangleSquarePath_mono (leOfHom f)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

noncomputable def joinedTriangleSquare :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ nerve (SimplicialThickening.Path (⊥ : SquareOrdinal.{u}) ⊤) :=
  (prodStdSimplex.isoNerve 1 1).hom ≫ nerveMap joinedTriangleSquareFunctor

set_option backward.isDefEq.respectTransparency false in
private theorem joinedTriangleSquare_obj (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (t : Fin 2) :
    (SSet.yonedaEquiv (e ≫ joinedTriangleSquare)).obj t = joinedTriangleSquarePath (squareVertex e t) := by
  rw [joinedTriangleSquare, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  change joinedTriangleSquarePath (((prodStdSimplex.isoNerve 1 1).hom.app (op ⦋1⦌)
    (SSet.yonedaEquiv e)).obj t).down = _
  rw [prodStdSimplex.isoNerve_hom_app_obj]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem joinedTriangleSquare_triangle_edge (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
    (j : Fin 2)
    (h₀ : squareVertex e 0 = (0, 0))
    (h₁ : squareVertex e 1 = if j = 0 then (1, 0) else (0, 1)) :
    e ≫ joinedTriangleSquare = thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u}))
      (y := .mk (ULift.up (if j = 0 then 1 else 2))) (z := .mk ⊤) bot_le le_top := by
  let mid : SquareOrdinal.{u} := ULift.up (if j = 0 then (1 : Fin 4) else 2)
  apply SSet.yonedaEquiv.injective
  let T := SSet.yonedaEquiv (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u}))
      (y := .mk mid) (z := .mk ⊤) bot_le le_top)
  have hObj₀ : (T.obj 0).I = ({⊥, ⊤} : Set (SquareOrdinal.{u})) := by
    dsimp only [T, thickeningTriangleEdge]
    rw [Equiv.apply_symm_apply]
    rfl
  have hObj₁ : (T.obj 1).I = (({⊥, mid} : Set (SquareOrdinal.{u})) ∪ {mid, ⊤}) := by
    dsimp only [T, thickeningTriangleEdge]
    rw [Equiv.apply_symm_apply]
    rfl
  change _ = T
  refine ComposableArrows.ext (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun k ↦ ?_)) (by subsingleton)
  rw [joinedTriangleSquare_obj]
  fin_cases t
  · change k ∈ (joinedTriangleSquarePath.{u} (squareVertex e 0)).I ↔ k ∈ (T.obj 0).I
    rw [h₀, hObj₀]
    simp [joinedTriangleSquarePath]
  · change k ∈ (joinedTriangleSquarePath.{u} (squareVertex e 1)).I ↔ k ∈ (T.obj 1).I
    rw [h₁, hObj₁]
    fin_cases j <;> simp [joinedTriangleSquarePath, mid] <;> tauto

set_option backward.isDefEq.respectTransparency false in
private theorem joinedTriangleSquare_right (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
    (h₀ : squareVertex e 0 = (1, 0)) (h₁ : squareVertex e 1 = (1, 1)) :
    e ≫ joinedTriangleSquare =
      lift (SSet.const (ComposableArrows.mk₀
        (thickeningEndpointPath (⊥ : SquareOrdinal.{u}) (ULift.up 1) bot_le)))
        (finalTriangleEdge.{u} 1) ≫ eComp SSet.{u}
          (SimplicialThickening.mk (⊥ : SquareOrdinal.{u})) (.mk (ULift.up 1)) (.mk ⊤) := by
  let a : (Δ[1] : SSet.{u}) ⟶ nerve (SimplicialThickening.Path (⊥ : SquareOrdinal.{u}) (ULift.up 1)) :=
    SSet.const (ComposableArrows.mk₀ (thickeningEndpointPath (⊥ : SquareOrdinal.{u}) (ULift.up 1) bot_le))
  let t := thickeningTriangleEdge (x := .mk (ULift.up (1 : Fin 4) : SquareOrdinal.{u}))
    (y := .mk (ULift.up 2)) (z := .mk ⊤) (by decide) le_top
  let A := SSet.yonedaEquiv a
  let T := SSet.yonedaEquiv t
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp (lift a t)]
  change _ = (eComp SSet.{u} (SimplicialThickening.mk (⊥ : SquareOrdinal.{u}))
    (.mk (ULift.up 1)) (.mk ⊤)).app (op ⦋1⦌) (A, T)
  refine ComposableArrows.ext (fun k ↦ SimplicialThickening.Path.ext (Set.ext fun v ↦ ?_)) (by subsingleton)
  rw [joinedTriangleSquare_obj]
  change v ∈ (joinedTriangleSquarePath.{u} (squareVertex e k)).I ↔ v ∈ (A.obj k).I ∪ (T.obj k).I
  have ha (k : Fin 2) : (A.obj k).I = ({⊥, ULift.up 1} : Set (SquareOrdinal.{u})) := rfl
  have ht₀ : (T.obj 0).I = ({ULift.up 1, ⊤} : Set (SquareOrdinal.{u})) := by
    dsimp only [T, t, thickeningTriangleEdge]
    rw [Equiv.apply_symm_apply]
    rfl
  have ht₁ : (T.obj 1).I = (({ULift.up 1, ULift.up 2} : Set (SquareOrdinal.{u})) ∪ {ULift.up 2, ⊤}) := by
    dsimp only [T, t, thickeningTriangleEdge]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [ha]
  fin_cases k
  · change v ∈ (joinedTriangleSquarePath.{u} (squareVertex e 0)).I ↔ v ∈ _ ∪ (T.obj 0).I
    rw [h₀, ht₀]
    simp [joinedTriangleSquarePath]; tauto
  · change v ∈ (joinedTriangleSquarePath.{u} (squareVertex e 1)).I ↔ v ∈ _ ∪ (T.obj 1).I
    rw [h₁, ht₁]
    simp [joinedTriangleSquarePath]; tauto

set_option backward.isDefEq.respectTransparency false in
private theorem joinedTriangleSquare_top (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
    (h₀ : squareVertex e 0 = (0, 1)) (h₁ : squareVertex e 1 = (1, 1)) :
    e ≫ joinedTriangleSquare =
      lift (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u})) (y := .mk (ULift.up 1))
        (z := .mk (ULift.up 2)) bot_le (by decide))
        (SSet.const (ComposableArrows.mk₀
          (thickeningEndpointPath (ULift.up 2) (⊤ : SquareOrdinal.{u}) le_top))) ≫
        eComp SSet.{u} (SimplicialThickening.mk (⊥ : SquareOrdinal.{u})) (.mk (ULift.up 2)) (.mk ⊤) := by
  let t := thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u})) (y := .mk (ULift.up 1))
        (z := .mk (ULift.up 2)) bot_le (by decide)
  let a : (Δ[1] : SSet.{u}) ⟶ nerve (SimplicialThickening.Path (ULift.up 2) (⊤ : SquareOrdinal.{u})) :=
    SSet.const (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2) (⊤ : SquareOrdinal.{u}) le_top))
  let A := SSet.yonedaEquiv a
  let T := SSet.yonedaEquiv t
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp (lift t a)]
  change _ = (eComp SSet.{u} (SimplicialThickening.mk (⊥ : SquareOrdinal.{u}))
    (.mk (ULift.up 2)) (.mk ⊤)).app (op ⦋1⦌) (T, A)
  refine ComposableArrows.ext (fun k ↦ SimplicialThickening.Path.ext (Set.ext fun v ↦ ?_)) (by subsingleton)
  rw [joinedTriangleSquare_obj]
  change v ∈ (joinedTriangleSquarePath.{u} (squareVertex e k)).I ↔ v ∈ (T.obj k).I ∪ (A.obj k).I
  have ha (k : Fin 2) : (A.obj k).I = ({ULift.up 2, ⊤} : Set (SquareOrdinal.{u})) := rfl
  have ht₀ : (T.obj 0).I = ({⊥, ULift.up 2} : Set (SquareOrdinal.{u})) := by
    dsimp only [T, t, thickeningTriangleEdge]
    rw [Equiv.apply_symm_apply]
    rfl
  have ht₁ : (T.obj 1).I = (({⊥, ULift.up 1} : Set (SquareOrdinal.{u})) ∪ {ULift.up 1, ULift.up 2}) := by
    dsimp only [T, t, thickeningTriangleEdge]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [ha]
  fin_cases k
  · change v ∈ (joinedTriangleSquarePath.{u} (squareVertex e 0)).I ↔ v ∈ (T.obj 0).I ∪ _
    rw [h₀, ht₀]
    simp [joinedTriangleSquarePath]; tauto
  · change v ∈ (joinedTriangleSquarePath.{u} (squareVertex e 1)).I ↔ v ∈ (T.obj 1).I ∪ _
    rw [h₁, ht₁]
    simp [joinedTriangleSquarePath]; tauto

end HigherToposTheory

end

/-! ### Lifting across the change of marking -/

section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence

universe u

private theorem squareSides_cases :
    ∀ a b : Fin 2 × Fin 2, a ≤ b → squareSides a b →
      a = b ∨ (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (0, 1) ∧ b = (1, 1)) ∨
        (a = (1, 0) ∧ b = (1, 1)) ∨ (a = (0, 0) ∧ b = (0, 1)) := by
  decide

set_option backward.isDefEq.respectTransparency false in
private theorem joinedTriangleSquare_constant_of_vertices
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (h : squareVertex e 0 = squareVertex e 1) :
    ∃ x : (nerve (SimplicialThickening.Path (⊥ : SquareOrdinal.{u}) ⊤)) _⦋0⦌,
      e ≫ joinedTriangleSquare = SSet.const x := by
  let x := ComposableArrows.mk₀ (joinedTriangleSquarePath.{u} (squareVertex e 0))
  refine ⟨x, SSet.yonedaEquiv.injective ?_⟩
  refine ComposableArrows.ext (fun t ↦ ?_) (by subsingleton)
  rw [joinedTriangleSquare_obj]
  change joinedTriangleSquarePath (squareVertex e t) = joinedTriangleSquarePath (squareVertex e 0)
  fin_cases t
  · rfl
  · exact congrArg joinedTriangleSquarePath h.symm

abbrev joinedSquareShortEdge : (Δ[1] : SSet.{u}) ⟶ nerve
    (SimplicialThickening.Path (⊥ : SquareOrdinal.{u}) ⊤) :=
  thickeningTriangleEdge (x := .mk ⊥) (y := .mk (ULift.up 1)) (z := .mk ⊤) bot_le le_top

abbrev joinedSquareLongEdge : (Δ[1] : SSet.{u}) ⟶ nerve
    (SimplicialThickening.Path (⊥ : SquareOrdinal.{u}) ⊤) :=
  thickeningTriangleEdge (x := .mk ⊥) (y := .mk (ULift.up 2)) (z := .mk ⊤) bot_le le_top

set_option backward.isDefEq.respectTransparency false in
private theorem joinedTriangleSquare_marks_long
    {B : SmallSimplicialCategory.{u}} {F G : MarkedSimplicialPresheafDiagram B}
    (p : F ⟶ G) (hp : projectiveFibrations B p)
    (a : ordinals.{u}.obj ⦋3⦌ ⟶ asSCat F.diagram.presheaf) (v w z : B)
    (ax : a.obj ⟨⊥⟩ = old F.diagram.presheaf v)
    (a₁ : a.obj ⟨ULift.up 1⟩ = old F.diagram.presheaf w)
    (a₂ : a.obj ⟨ULift.up 2⟩ = old F.diagram.presheaf z)
    (ay : a.obj ⟨⊤⟩ = apex F.diagram.presheaf)
    (hshort : joinedSquareShortEdge.{u} ≫ homMap a ax ay ∈ F.marked v)
    (hfinal : finalTriangleEdge.{u} 1 ≫ homMap a a₁ ay ∈ F.marked w)
    (hlong : joinedSquareLongEdge.{u} ≫ homMap a ax ay ≫
      SimplicialPresheafDiagram.component p.hom v ∈ G.marked v) :
    joinedSquareLongEdge.{u} ≫ homMap a ax ay ∈ F.marked v := by
  let f := joinedTriangleSquare.{u} ≫ homMap a ax ay
  let P := component p v
  have he₁ (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
      (h : squareTerminalSides (squareVertex e 0) (squareVertex e 1)) : e ≫ f ∈ F.marked v := by
    change e ≫ (joinedTriangleSquare ≫ homMap a ax ay) ∈ F.marked v
    rw [← Category.assoc]
    rcases squareSides_cases _ _ (squareVertex_le e) (squareTerminalSides_le_squareSides _ _ h)
      with hEq | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · obtain ⟨x, hx⟩ := joinedTriangleSquare_constant_of_vertices e hEq
      rw [hx]
      exact (F.value v).const_comp_mem _ _
    · have hs := joinedTriangleSquare_triangle_edge e 0 h₀ h₁
      rw [hs]
      exact hshort
    · rw [joinedTriangleSquare_top e h₀ h₁]
      exact marked_homMap_comp_constant a ax a₂ ay _ _
    · rw [joinedTriangleSquare_right e h₀ h₁, translate_of_homMap_comp a ax a₁ ay]
      exact F.action_mem _ hfinal
    · exact False.elim (by rw [h₀, h₁] at h; exact (by decide : ¬ squareTerminalSides (0, 0) (0, 1)) h)
  have he₂ (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
      (h : squareSides (squareVertex e 0) (squareVertex e 1)) : e ≫ f ≫ P.hom ∈ G.marked v := by
    by_cases s : squareTerminalSides (squareVertex e 0) (squareVertex e 1)
    · rw [← Category.assoc]
      exact P.map_mem (he₁ e s)
    · rcases squareSides_cases _ _ (squareVertex_le e) h with hEq | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact False.elim (s (Or.inl (congrArg Prod.snd hEq)))
      · exact False.elim (s (by rw [h₀, h₁]; decide))
      · exact False.elim (s (by rw [h₀, h₁]; decide))
      · exact False.elim (s (by rw [h₀, h₁]; decide))
      · have hL := joinedTriangleSquare_triangle_edge e 1 h₀ h₁
        change e ≫ (joinedTriangleSquare ≫ homMap a ax ay) ≫
          SimplicialPresheafDiagram.component p.hom v ∈ _
        have heq : e ≫ (joinedTriangleSquare ≫ homMap a ax ay) =
            joinedSquareLongEdge ≫ homMap a ax ay :=
          (Category.assoc e joinedTriangleSquare (homMap a ax ay)).symm.trans
            (congrArg (· ≫ homMap a ax ay) hL)
        exact (congrArg (· ≫ SimplicialPresheafDiagram.component p.hom v) heq).symm ▸ hlong
  let E : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))
  have h₀ : squareVertex E 0 = (0, 0) := rfl
  have h₁ : squareVertex E 1 = (0, 1) := rfl
  have hL := joinedTriangleSquare_triangle_edge E 1 h₀ h₁
  have hM := all_square_sides_marked_of_terminalSides P (hp v) f he₁ he₂ E (by rw [h₀, h₁]; decide)
  change E ≫ (joinedTriangleSquare ≫ homMap a ax ay) ∈ F.marked v at hM
  rw [← Category.assoc, hL] at hM
  exact hM

end HigherToposTheory

end

/-! ### Evaluating the joined long edge -/

section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem identityOrdinal_edgeLabel {n : ℕ} (d : ⦋1⦌ ⟶ ⦋n + 1⦌) :
    straighteningEdgeLabel (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) (stdSimplex.map d) =
      baseOrdinalLabel (d.toOrderHom 0) := by
  change straighteningLabel (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n)
    (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.map d)) = _
  rw [show stdSimplex.δ (1 : Fin 2) = stdSimplex.map (SimplexCategory.δ 1) from rfl,
    ← stdSimplex.map_comp, SSet.yonedaEquiv_map]
  have h : SimplexCategory.δ (1 : Fin 2) ≫ d =
      SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (d.toOrderHom 0) := by
    ext k
    fin_cases k
    rfl
  rw [h]
  rfl

abbrev identityOrdinal_triangleEdge {n : ℕ} (d : ⦋1⦌ ⟶ ⦋n + 1⦌) :
    (Δ[1] : SSet.{u}) ⟶ nerve (SimplicialThickening.Path
      (ULift.up (d.toOrderHom 0).castSucc) (ULift.up (Fin.last (n + 2)))) :=
  thickeningTriangleEdge (x := joinedOrdinalVertexAt (d.toOrderHom 0))
    (y := joinedOrdinalVertexAt (d.toOrderHom 1)) (z := joinedOrdinalApexAt (n + 1))
    (show (d.toOrderHom 0).castSucc ≤ (d.toOrderHom 1).castSucc from d.toOrderHom.monotone (by decide))
    (Fin.le_last _)

set_option backward.isDefEq.respectTransparency false in
private theorem identityOrdinal_triangleEdge_eval {n : ℕ} (d : ⦋1⦌ ⟶ ⦋n + 1⦌)
    {F : MarkedSimplicialPresheafDiagram (IdentityHornBase.{u} n)}
    (b : ConeDiagramHom (hornBaseId n) (𝟙 (Δ[n + 1] : SSet.{u})) F) :
    identityOrdinal_triangleEdge.{u} d ≫ homMap (simplexConeMapToOrdinal b)
      (simplexConeMapToOrdinal_old b (d.toOrderHom 0)) (simplexConeMapToOrdinal_apex b) =
      (straighteningJoinedEdge (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) (stdSimplex.map d) ≫
        SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId n) (𝟙 _) F b)
          (straighteningEdgeLabel (𝟙 (Δ[n + 1] : SSet.{u})) (hornBaseId n) (stdSimplex.map d))) ≫
        eqToHom (congrArg F.diagram.presheaf.value (identityOrdinal_edgeLabel d)) := by
  let q := 𝟙 (Δ[n + 1] : SSet.{u})
  let φ := hornBaseId.{u} n
  let a := q
  have h := joinedSimplex_edge_as_pathTriangle q φ a d
  simp only [a, q] at h
  have hh : straighteningJoinedOrdinalSimplex q φ a ≫ b.val = simplexConeMapToOrdinal b :=
    congrArg (· ≫ b.val) (hornConeOrdinalIso_inv.{u} n).symm
  have he := homMap_comp hh (joinedOrdinalVertexAt_edgeSource q φ a d) (joinedOrdinalApexAt_obj q φ a)
    (congrArg (fun T : IdentityHornBase n ⟶ asSCat F.diagram.presheaf ↦
      T.obj (straighteningEdgeLabel q φ (stdSimplex.map d ≫ a))) b.property.1) b.property.2
    ((simplexConeMapToOrdinal_old b (d.toOrderHom 0)).trans
      (congrArg (old F.diagram.presheaf) (identityOrdinal_edgeLabel.{u} d).symm)) (simplexConeMapToOrdinal_apex b)
  have hc : homMap (simplexConeMapToOrdinal b)
      ((simplexConeMapToOrdinal_old b (d.toOrderHom 0)).trans
        (congrArg (old F.diagram.presheaf) (identityOrdinal_edgeLabel.{u} d).symm)) (simplexConeMapToOrdinal_apex b) ≫
      eqToHom (congrArg F.diagram.presheaf.value (identityOrdinal_edgeLabel.{u} d)) =
      homMap (simplexConeMapToOrdinal b)
      (simplexConeMapToOrdinal_old b (d.toOrderHom 0)) (simplexConeMapToOrdinal_apex b) := by
    simp only [homMap, Category.assoc, eqToHom_trans]
  rw [← hc, ← he, ← Category.assoc, ← Category.assoc]
  rw [coneDiagramRead_component]
  congr 2
  exact h.symm

end HigherToposTheory

end

/-! ### The composition marking generator -/

section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram SimplicialPresheaf.Correspondence

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem compositionCone_mark_long {F G : MarkedSimplicialPresheafDiagram (IdentityHornBase.{u} 1)}
    (p : F ⟶ G) (hp : projectiveFibrations _ p)
    (a : ConeDiagramHom (hornBaseId 1) (𝟙 (Δ[2] : SSet.{u})) F)
    (b : ConeDiagramHom (hornBaseId 1) (𝟙 (Δ[2] : SSet.{u})) G)
    (w : a.val ≫ map p.hom = b.val)
    (hshort : straighteningJoinedEdge (𝟙 (Δ[2] : SSet.{u})) (hornBaseId 1) (stdSimplex.δ (2 : Fin 3)) ≫
      SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId 1) _ F a) _ ∈ F.marked _)
    (hfinal : straighteningJoinedEdge (𝟙 (Δ[2] : SSet.{u})) (hornBaseId 1) (finalEdge 1) ≫
      SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId 1) _ F a) _ ∈ F.marked _)
    (hlong : straighteningJoinedEdge (𝟙 (Δ[2] : SSet.{u})) (hornBaseId 1) (stdSimplex.δ (1 : Fin 3)) ≫
      SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId 1) _ G b) _ ∈ G.marked _) :
    straighteningJoinedEdge (𝟙 (Δ[2] : SSet.{u})) (hornBaseId 1) (stdSimplex.δ (1 : Fin 3)) ≫
      SimplicialPresheafDiagram.component (coneDiagramRead (hornBaseId 1) _ F a) _ ∈ F.marked _ := by
  let a' := simplexConeMapToOrdinal a
  let b' := simplexConeMapToOrdinal b
  let v := baseOrdinalLabel.{u} (0 : Fin 3)
  let k := baseOrdinalLabel.{u} (1 : Fin 3)
  let m := baseOrdinalLabel.{u} (2 : Fin 3)
  have ax : a'.obj ⟨⊥⟩ = old F.diagram.presheaf v := simplexConeMapToOrdinal_old a 0
  have a₁ := simplexConeMapToOrdinal_old a 1
  have a₂ := simplexConeMapToOrdinal_old a 2
  have ay : a'.obj ⟨⊤⟩ = apex F.diagram.presheaf := simplexConeMapToOrdinal_apex a
  have bx : b'.obj ⟨⊥⟩ = old G.diagram.presheaf v := simplexConeMapToOrdinal_old b 0
  have by' : b'.obj ⟨⊤⟩ = apex G.diagram.presheaf := simplexConeMapToOrdinal_apex b
  have w' : a' ≫ map p.hom = b' := (Category.assoc _ _ _).trans
    (congrArg ((hornConeOrdinalIso 1).inv ≫ ·) w)
  have hw := homMap_comp w' ax ay rfl rfl bx by'
  change homMap a' ax ay ≫ (SimplicialPresheafDiagram.component p.hom v ≫ 𝟙 _) = homMap b' bx by' at hw
  rw [Category.comp_id] at hw
  have hs : joinedSquareShortEdge.{u} ≫ homMap a' ax ay ∈ F.marked v := by
    change identityOrdinal_triangleEdge.{u} (SimplexCategory.δ (2 : Fin 3)) ≫
      homMap a' (simplexConeMapToOrdinal_old a _) ay ∈ _
    rw [identityOrdinal_triangleEdge_eval]
    exact (diagram_marked_cast_iff F (identityOrdinal_edgeLabel (SimplexCategory.δ (2 : Fin 3))) _).2 hshort
  have ht : finalTriangleEdge.{u} 1 ≫ homMap a' a₁ ay ∈ F.marked k := by
    rw [finalTriangleEdge_eval a]
    exact (diagram_marked_cast_iff F (finalEdge_label 1) _).2 hfinal
  have hl : joinedSquareLongEdge.{u} ≫ homMap a' ax ay ≫
      SimplicialPresheafDiagram.component p.hom v ∈ G.marked v := by
    rw [hw]
    change identityOrdinal_triangleEdge.{u} (SimplexCategory.δ (1 : Fin 3)) ≫
      homMap b' (simplexConeMapToOrdinal_old b _) by' ∈ _
    rw [identityOrdinal_triangleEdge_eval]
    exact (diagram_marked_cast_iff G (identityOrdinal_edgeLabel (SimplexCategory.δ (1 : Fin 3))) _).2 hlong
  have hg := joinedTriangleSquare_marks_long p hp a' v k m ax a₁ a₂ ay hs ht hl
  change identityOrdinal_triangleEdge.{u} (SimplexCategory.δ (1 : Fin 3)) ≫
    homMap a' (simplexConeMapToOrdinal_old a _) ay ∈ _ at hg
  rw [identityOrdinal_triangleEdge_eval] at hg
  exact (diagram_marked_cast_iff F (identityOrdinal_edgeLabel (SimplexCategory.δ (1 : Fin 3))) _).1 hg

set_option backward.isDefEq.respectTransparency false in
theorem identityStraighteningProjectiveLift_composition_exact :
    identityStraighteningProjectiveLift.{u} (markSubcomplexToSharp Λ[2, 1]) := by
  let q := 𝟙 (Δ[2] : SSet.{u})
  let φ := hornBaseId.{u} 1
  let j := markSubcomplexToSharp.{u} Λ[2, 1]
  have hJ : identityStraighteningProjectiveLift.{u} j ↔
      projectiveTrivialCofibrations (IdentityHornBase.{u} 1)
        (coherentMarkedStraighteningMap φ j (p := q) (q := q) (Category.id_comp q)) := by
    with_unfolding_all rfl
  apply hJ.2
  apply markedStraighteningMap_lifts_of_cone_lifts
  intro F G p hp f g a b hfa hgb w
  have hj : coherentRelativeConeMap j.hom (Category.id_comp q) φ =
      𝟙 (coherentRelativeCone q φ) := coherentRelativeConeMap_id φ q
  have w' : a.val ≫ map p.hom = b.val := w.trans (by rw [hj, Category.id_comp])
  refine ⟨a, ?_, w', ?_⟩
  · rw [hj, Category.id_comp]
  · have hs (i : Fin 3) (hi : i ≠ 1) :
        straighteningJoinedEdge q φ (stdSimplex.δ i) ≫
          SimplicialPresheafDiagram.component (coneDiagramRead φ q F a) _ ∈ F.marked _ := by
      rw [hfa]
      have he : stdSimplex.δ i ∈ (markSubcomplex (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)).marked :=
        Or.inl ⟨horn.ι 1 i hi, horn.ι_ι 1 i hi⟩
      exact f.map_mem _ (straighteningJoinedEdge_mem (markSubcomplex Λ[2, 1]) q φ he)
    have hl : straighteningJoinedEdge q φ (stdSimplex.δ (1 : Fin 3)) ≫
        SimplicialPresheafDiagram.component (coneDiagramRead φ q G b) _ ∈ G.marked _ := by
      rw [hgb]
      exact g.map_mem _ (straighteningJoinedEdge_mem (sharp.obj (Δ[2] : SSet.{u})) q φ trivial)
    have h : finalEdge.{u} 1 = stdSimplex.δ (0 : Fin 3) := finalEdge_one_eq
    have hm := compositionCone_mark_long p hp a b w' (hs 2 (by decide)) (h.symm ▸ hs 0 (by decide)) hl
    intro e _
    rcases stdSimplex_two_edge_cases e with he | rfl | rfl | rfl
    · have hd : e ∈ (flat.obj (Δ[2] : SSet.{u})).marked := by
        simpa only [Category.comp_id] using comp_mem_of_apply_eq (flat.obj (Δ[2] : SSet.{u})) e he (𝟙 _)
      exact coneDiagramRead_flatEdge φ q a e hd
    · exact hs 0 (by decide)
    · exact hm
    · exact hs 2 (by decide)

end HigherToposTheory

end
