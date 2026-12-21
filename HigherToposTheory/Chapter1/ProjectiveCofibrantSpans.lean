module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter1.HomotopyPushout

/-!
# Projective cofibrancy of spans

[HTT Example A.2.8.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=852)
(April 9, 2017, printed p. 834). The apex and the two original legs characterize
cofibrancy in the projective model structure on the walking span.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheory

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

private noncomputable def spanInitial : IsInitial ((Functor.const WalkingSpan).obj (⊥_ C)) :=
  Functor.isInitialConst _ initialIsInitial

private theorem spanInitial_lifts {F G : WalkingSpan ⥤ C} {p : F ⟶ G}
    (h : ∀ j, Fibration (p.app j) ∧ WeakEquivalence (p.app j))
    {S : WalkingSpan ⥤ C} (hS : projectiveCofibrations WalkingSpan C (spanInitial.to S))
    {b : S ⟶ G} (sq : CommSq (spanInitial.to F) (spanInitial.to S) p b) : sq.HasLift := by
  have lifting := (projectiveCofibrations_iff _).mp hS p
    ((projectiveFibrations_iff _).mpr fun j ↦ (h j).1)
    ((diagramWeakEquivalences_iff _).mpr fun j ↦ (h j).2)
  exact lifting.sq_hasLift sq

private theorem cofibrant_apex_of_projective {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (h : projectiveCofibrations WalkingSpan C (spanInitial.to (span f g))) :
    IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro P Q p hp
  -- Evaluate the lifting problem at the apex by putting terminal objects at the leaves.
  let D := span (terminal.from P) (terminal.from P)
  let E := span (terminal.from Q) (terminal.from Q)
  let t : D ⟶ E := spanHomMk p (𝟙 _) (𝟙 _)
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  refine ⟨fun {a b} sq ↦ ?_⟩
  let d : span f g ⟶ E := spanHomMk b (terminal.from _) (terminal.from _)
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  let s : CommSq (spanInitial.to D) (spanInitial.to (span f g)) t d :=
    ⟨spanInitial.hom_ext _ _⟩
  have hs : s.HasLift := spanInitial_lifts (p := t) (by
    rintro (_ | _ | _)
    · exact (mem_trivialFibrations_iff _).mp hp
    · exact ⟨inferInstanceAs (Fibration (𝟙 (⊤_ C))),
        inferInstanceAs (WeakEquivalence (𝟙 (⊤_ C)))⟩
    · exact ⟨inferInstanceAs (Fibration (𝟙 (⊤_ C))),
        inferInstanceAs (WeakEquivalence (𝟙 (⊤_ C)))⟩) h s
  refine CommSq.HasLift.mk' { l := s.lift.app .zero, fac_left := ?_, fac_right := ?_ }
  · exact initialIsInitial.hom_ext _ _
  · exact NatTrans.congr_app s.fac_right .zero

private theorem cofibration_left_of_projective {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (h : projectiveCofibrations WalkingSpan C (spanInitial.to (span f g))) :
    Cofibration f := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro P Q p hp
  -- Put the tested fibration on the left and force its supplied top map at the apex.
  let D := span (𝟙 P) (terminal.from P)
  let E := span p (terminal.from P)
  let t : D ⟶ E := spanHomMk (𝟙 P) p (𝟙 _)
    (by simp [D, E]) (terminalIsTerminal.hom_ext _ _)
  refine ⟨fun {a b} sq ↦ ?_⟩
  let d : span f g ⟶ E := spanHomMk a b (terminal.from _) sq.w.symm
    (terminalIsTerminal.hom_ext _ _)
  let s : CommSq (spanInitial.to D) (spanInitial.to (span f g)) t d :=
    ⟨spanInitial.hom_ext _ _⟩
  have hs : s.HasLift := spanInitial_lifts (p := t) (by
    rintro (_ | _ | _)
    · exact ⟨inferInstanceAs (Fibration (𝟙 P)), inferInstanceAs (WeakEquivalence (𝟙 P))⟩
    · exact (mem_trivialFibrations_iff _).mp hp
    · exact ⟨inferInstanceAs (Fibration (𝟙 (⊤_ C))),
        inferInstanceAs (WeakEquivalence (𝟙 (⊤_ C)))⟩) h s
  have hzero : s.lift.app .zero = a := by
    have h := NatTrans.congr_app s.fac_right .zero
    change s.lift.app .zero ≫ 𝟙 P = a at h
    exact (Category.comp_id _).symm.trans h
  refine CommSq.HasLift.mk' { l := s.lift.app .left, fac_left := ?_, fac_right := ?_ }
  · simpa [D, hzero] using s.lift.naturality WalkingSpan.Hom.fst
  · exact NatTrans.congr_app s.fac_right .left

private theorem cofibration_right_of_projective {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (h : projectiveCofibrations WalkingSpan C (spanInitial.to (span f g))) :
    Cofibration g := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro P Q p hp
  let D := span (terminal.from P) (𝟙 P)
  let E := span (terminal.from P) p
  let t : D ⟶ E := spanHomMk (𝟙 P) (𝟙 _) p
    (terminalIsTerminal.hom_ext _ _) (by simp [D, E])
  refine ⟨fun {a b} sq ↦ ?_⟩
  let d : span f g ⟶ E := spanHomMk a (terminal.from _) b
    (terminalIsTerminal.hom_ext _ _) sq.w.symm
  let s : CommSq (spanInitial.to D) (spanInitial.to (span f g)) t d :=
    ⟨spanInitial.hom_ext _ _⟩
  have hs : s.HasLift := spanInitial_lifts (p := t) (by
    rintro (_ | _ | _)
    · exact ⟨inferInstanceAs (Fibration (𝟙 P)), inferInstanceAs (WeakEquivalence (𝟙 P))⟩
    · exact ⟨inferInstanceAs (Fibration (𝟙 (⊤_ C))),
        inferInstanceAs (WeakEquivalence (𝟙 (⊤_ C)))⟩
    · exact (mem_trivialFibrations_iff _).mp hp) h s
  have hzero : s.lift.app .zero = a := by
    have h := NatTrans.congr_app s.fac_right .zero
    change s.lift.app .zero ≫ 𝟙 P = a at h
    exact (Category.comp_id _).symm.trans h
  refine CommSq.HasLift.mk' { l := s.lift.app .right, fac_left := ?_, fac_right := ?_ }
  · simpa [D, hzero] using s.lift.naturality WalkingSpan.Hom.snd
  · exact NatTrans.congr_app s.fac_right .right

private theorem projective_spanInitial_of_conditions {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hX : IsCofibrant X) (hf : Cofibration f) (hg : Cofibration g) :
    projectiveCofibrations WalkingSpan C (spanInitial.to (span f g)) := by
  apply (projectiveCofibrations_iff _).mpr
  intro F G p hp hw
  have hFib := (projectiveFibrations_iff _).mp hp
  have hWeak := (diagramWeakEquivalences_iff _).mp hw
  refine ⟨fun {a b} _ ↦ ?_⟩
  -- The chosen apex lift gives the top map for each original leg’s lifting square.
  have s₀ : CommSq (a.app .zero) (initial.to X) (p.app .zero) (b.app .zero) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have s₁ : CommSq (s₀.lift ≫ F.map WalkingSpan.Hom.fst) f (p.app .left) (b.app .left) :=
    ⟨by
      rw [Category.assoc, p.naturality, ← Category.assoc, s₀.fac_right]
      exact (b.naturality WalkingSpan.Hom.fst).symm⟩
  have s₂ : CommSq (s₀.lift ≫ F.map WalkingSpan.Hom.snd) g (p.app .right) (b.app .right) :=
    ⟨by
      rw [Category.assoc, p.naturality, ← Category.assoc, s₀.fac_right]
      exact (b.naturality WalkingSpan.Hom.snd).symm⟩
  let l : span f g ⟶ F := spanHomMk s₀.lift s₁.lift s₂.lift s₁.fac_left s₂.fac_left
  refine CommSq.HasLift.mk' { l := l, fac_left := spanInitial.hom_ext _ _, fac_right := ?_ }
  ext (_ | _ | _)
  · exact s₀.fac_right
  · exact s₁.fac_right
  · exact s₂.fac_right

/-- For the original span, the projective cofibrancy class tests precisely the
cofibrancy of the apex and the cofibrations of the supplied legs (HTT A.2.8.12). -/
theorem projectiveCofibrations_initial_to_span_iff {X Y Z : C}
    (f : X ⟶ Y) (g : X ⟶ Z) :
    projectiveCofibrations WalkingSpan C (initial.to (span f g)) ↔
      IsCofibrant X ∧ Cofibration f ∧ Cofibration g := by
  have : (projectiveCofibrations WalkingSpan C).RespectsIso := by
    unfold projectiveCofibrations
    infer_instance
  let e : Arrow.mk (initial.to (span f g)) ≅ Arrow.mk (spanInitial.to (span f g)) :=
    Arrow.isoMk (IsInitial.uniqueUpToIso initialIsInitial spanInitial) (Iso.refl _)
  rw [(projectiveCofibrations WalkingSpan C).arrow_mk_iso_iff e]
  exact ⟨fun h ↦ ⟨cofibrant_apex_of_projective h, cofibration_left_of_projective h,
    cofibration_right_of_projective h⟩, fun ⟨hX, hf, hg⟩ ↦
    projective_spanInitial_of_conditions hX hf hg⟩

/-- The criterion in the projective diagram model structure itself. -/
theorem isProjectivelyCofibrant_span_iff [ModelCategory (WalkingSpan ⥤ C)]
    (hProjective : cofibrations (WalkingSpan ⥤ C) = projectiveCofibrations WalkingSpan C)
    {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    IsCofibrant (span f g) ↔ IsCofibrant X ∧ Cofibration f ∧ Cofibration g := by
  rw [isCofibrant_iff, cofibration_iff, hProjective]
  exact projectiveCofibrations_initial_to_span_iff f g

/-- The projective resolution test by colimits recovers the original homotopy
pushout square test in §A.2.4, with the same comparison into the supplied apex. -/
theorem isHomotopyPushout_iff_projectiveColimit [ModelCategory (WalkingSpan ⥤ C)]
    (hProjective : cofibrations (WalkingSpan ⥤ C) = projectiveCofibrations WalkingSpan C)
    {X Y Z M : C} {f : X ⟶ Y} {g : X ⟶ Z} {inl : Y ⟶ M} {inr : Z ⟶ M}
    (sq : CommSq f g inl inr) :
    IsHomotopyPushout sq ↔
      ∀ (S : WalkingSpan ⥤ C) (e : S ⟶ span f g), IsCofibrant S →
        diagramWeakEquivalences WalkingSpan C e →
        WeakEquivalence (colimit.desc S ((Cocone.precompose e).obj
          (PushoutCocone.mk inl inr sq.w))) := by
  constructor
  · intro h S e hS he
    let iso := diagramIsoSpan S
    have hSpan : IsCofibrant (span (S.map WalkingSpan.Hom.fst) (S.map WalkingSpan.Hom.snd)) :=
      isCofibrant_of_cofibration iso.hom
    obtain ⟨h₀, h₁, h₂⟩ := (isProjectivelyCofibrant_span_iff hProjective _ _).mp hSpan
    have hw := (diagramWeakEquivalences_iff _).mp he
    let R : CofibrantSpanResolution f g :=
      { apex := S.obj .zero
        left := S.obj .left
        right := S.obj .right
        i := S.map WalkingSpan.Hom.fst
        j := S.map WalkingSpan.Hom.snd
        π := e.app .zero
        π₀ := e.app .left
        π₁ := e.app .right
        i_π₀ := e.naturality WalkingSpan.Hom.fst
        j_π₁ := e.naturality WalkingSpan.Hom.snd
        cofibrant_apex := h₀
        cofibration_i := h₁
        cofibration_j := h₂
        weakEquivalence_π := hw _
        weakEquivalence_π₀ := hw _
        weakEquivalence_π₁ := hw _ }
    have hcomp : colimit.desc S ((Cocone.precompose e).obj (PushoutCocone.mk inl inr sq.w)) =
        colim.map iso.hom ≫ R.comparison sq := by
      apply colimit.hom_ext
      rintro (_ | _ | _)
      · simp [iso]
        change e.app .zero ≫ f ≫ inl = colimit.ι (span R.i R.j) .zero ≫ R.comparison sq
        rw [← colimit.w _ WalkingSpan.Hom.fst, Category.assoc]
        change e.app .zero ≫ f ≫ inl = R.i ≫ pushout.inl R.i R.j ≫ R.comparison sq
        rw [CofibrantSpanResolution.inl_comparison]
        exact (e.naturality_assoc WalkingSpan.Hom.fst inl).symm
      · simp [iso]
        exact (R.inl_comparison sq).symm
      · simp [iso]
        exact (R.inr_comparison sq).symm
    rw [hcomp]
    exact (weakEquivalence_precomp_iff _ _).mpr ((isHomotopyPushout_iff sq R).mp h)
  · intro h
    let R := CofibrantSpanResolution.ofSpan f g
    apply (isHomotopyPushout_iff sq R).mpr
    let e : span R.i R.j ⟶ span f g := spanHomMk R.π R.π₀ R.π₁ R.i_π₀ R.j_π₁
    have hCof := (isProjectivelyCofibrant_span_iff hProjective _ _).mpr
      ⟨R.cofibrant_apex, R.cofibration_i, R.cofibration_j⟩
    have hWeak : diagramWeakEquivalences WalkingSpan C e :=
      (diagramWeakEquivalences_iff _).mpr (by
        rintro (_ | _ | _)
        · exact R.weakEquivalence_π
        · exact R.weakEquivalence_π₀
        · exact R.weakEquivalence_π₁)
    have hcomp : colimit.desc (span R.i R.j) ((Cocone.precompose e).obj
        (PushoutCocone.mk inl inr sq.w)) = R.comparison sq := by
      apply pushout.hom_ext
      · simp [e, pushout.inl]
      · simp [e, pushout.inr]
    exact hcomp ▸ h (span R.i R.j) e hCof hWeak

end HigherToposTheory
