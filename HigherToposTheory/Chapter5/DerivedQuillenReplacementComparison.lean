module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# The ordinary derived adjunction on the original replacement objects

For the comparison in [HTT Remark 5.2.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=372),
the left transition uses the chosen
fibrant resolution of the left Quillen value, and the right transition uses the
chosen cofibrant resolution of the right Quillen value. After localization
these choices give natural isomorphisms with the restrictions of the total
derived functors. The component formulas use the same replacement arrows as
`SplitUniverseQuillen.ObjectPresentation.exists_originalCylinders`.
-/

public section

open CategoryTheory HomotopicalAlgebra

namespace HigherToposTheory.IsQuillenAdjunction

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [ModelCategory C] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G} (q : IsQuillenAdjunction adj)

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)
local notation "iR" => FibrantObject.HoCat.iResolutionObj
local notation "pQ" => CofibrantObject.HoCat.pResolutionObj
local notation "R" => FibrantObject.HoCat.resolutionObj
local notation "P" => CofibrantObject.HoCat.resolutionObj

/-- The isomorphism in the model category localization represented by a weak equivalence. -/
@[expose] def localizedWeakEquivalenceIso {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] :
    (Q[C]).obj X ≅ (Q[C]).obj Y :=
  letI := Localization.inverts (Q[C]) (weakEquivalences C) f (mem_weakEquivalences f)
  asIso ((Q[C]).map f)

/-- The original left value after fibrant replacement and localization.
Its maps are conjugated by the images of the chosen trivial cofibrations. -/
@[expose] def localizedLeftReplacement (F : C ⥤ D) : CofibrantObject C ⥤ (weakEquivalences D).Localization where
  obj X := (Q[D]).obj (R (F.obj X.obj))
  map {X Y} f := (localizedWeakEquivalenceIso (iR (F.obj X.obj))).inv ≫
    (Q[D]).map (F.map f.hom) ≫ (localizedWeakEquivalenceIso (iR (F.obj Y.obj))).hom
  map_id X := by simp
  map_comp f g := by simp

/-- The original right value after cofibrant replacement and localization.
Its maps are conjugated by the images of the chosen trivial fibrations. -/
@[expose] def localizedRightReplacement (G : D ⥤ C) : FibrantObject D ⥤ (weakEquivalences C).Localization where
  obj Y := (Q[C]).obj (P (G.obj Y.obj))
  map {X Y} f := (localizedWeakEquivalenceIso (pQ (G.obj X.obj))).hom ≫
    (Q[C]).map (G.map f.hom) ≫ (localizedWeakEquivalenceIso (pQ (G.obj Y.obj))).inv
  map_id X := by simp
  map_comp f g := by simp

/-- A lift through the original fibrant resolutions gives precisely the localized left map. -/
theorem localizedLeftReplacement_map {X Y : CofibrantObject C} (f : X ⟶ Y)
    (g : R (F.obj X.obj) ⟶ R (F.obj Y.obj))
    (h : iR (F.obj X.obj) ≫ g = F.map f.hom ≫ iR (F.obj Y.obj)) :
    (localizedLeftReplacement F).map f = (Q[D]).map g := by
  change (localizedWeakEquivalenceIso (iR (F.obj X.obj))).inv ≫
    (Q[D]).map (F.map f.hom) ≫ (Q[D]).map (iR (F.obj Y.obj)) = _
  rw [← Functor.map_comp, ← h, Functor.map_comp]
  exact (localizedWeakEquivalenceIso (iR (F.obj X.obj))).inv_hom_id_assoc _

/-- A lift through the original cofibrant resolutions gives precisely the localized right map. -/
theorem localizedRightReplacement_map {X Y : FibrantObject D} (f : X ⟶ Y)
    (g : P (G.obj X.obj) ⟶ P (G.obj Y.obj))
    (h : g ≫ pQ (G.obj Y.obj) = pQ (G.obj X.obj) ≫ G.map f.hom) :
    (localizedRightReplacement G).map f = (Q[C]).map g := by
  change (Q[C]).map (pQ (G.obj X.obj)) ≫ (Q[C]).map (G.map f.hom) ≫
    (localizedWeakEquivalenceIso (pQ (G.obj Y.obj))).inv = _
  rw [← Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp, Category.assoc]
  rw [show (Q[C]).map (pQ (G.obj Y.obj)) ≫ (localizedWeakEquivalenceIso (pQ (G.obj Y.obj))).inv = 𝟙 _
    from (localizedWeakEquivalenceIso (pQ (G.obj Y.obj))).hom_inv_id, Category.comp_id]

/-- The left derived comparison followed by the original fibrant replacement. -/
def leftReplacementIso :
    (CofibrantObject.localizerMorphism C).functor ⋙ (Q[C]) ⋙ q.leftDerived ≅
      localizedLeftReplacement F :=
  NatIso.ofComponents
    (fun X ↦ (letI : IsCofibrant X.obj := X.property; asIso (q.leftComparison.app X.obj)) ≪≫
      localizedWeakEquivalenceIso (iR (F.obj X.obj)))
    (by
      intro X Y f
      change q.leftDerived.map ((Q[C]).map f.hom) ≫
          q.leftComparison.app Y.obj ≫ (localizedWeakEquivalenceIso (iR (F.obj Y.obj))).hom =
        (q.leftComparison.app X.obj ≫ (localizedWeakEquivalenceIso (iR (F.obj X.obj))).hom) ≫
          ((localizedWeakEquivalenceIso (iR (F.obj X.obj))).inv ≫
            (Q[D]).map (F.map f.hom) ≫ (localizedWeakEquivalenceIso (iR (F.obj Y.obj))).hom)
      have hn := q.leftComparison.naturality f.hom
      change q.leftDerived.map ((Q[C]).map f.hom) ≫ q.leftComparison.app Y.obj =
        q.leftComparison.app X.obj ≫ (Q[D]).map (F.map f.hom) at hn
      rw [← Category.assoc (q.leftDerived.map _), hn]
      simp [Category.assoc])

/-- The inverse of the original cofibrant replacement followed by the right derived comparison. -/
def rightReplacementIso :
    (FibrantObject.localizerMorphism D).functor ⋙ (Q[D]) ⋙ q.rightDerived ≅
      localizedRightReplacement G :=
  (NatIso.ofComponents (F := localizedRightReplacement G)
    (G := (FibrantObject.localizerMorphism D).functor ⋙ (Q[D]) ⋙ q.rightDerived)
    (fun Y ↦ localizedWeakEquivalenceIso (pQ (G.obj Y.obj)) ≪≫
      (letI : IsFibrant Y.obj := Y.property; asIso (q.rightComparison.app Y.obj)))
    (by
      intro X Y f
      change ((localizedWeakEquivalenceIso (pQ (G.obj X.obj))).hom ≫
          (Q[C]).map (G.map f.hom) ≫ (localizedWeakEquivalenceIso (pQ (G.obj Y.obj))).inv) ≫
          ((localizedWeakEquivalenceIso (pQ (G.obj Y.obj))).hom ≫ q.rightComparison.app Y.obj) =
        ((localizedWeakEquivalenceIso (pQ (G.obj X.obj))).hom ≫ q.rightComparison.app X.obj) ≫
          q.rightDerived.map ((Q[D]).map f.hom)
      have hn := q.rightComparison.naturality f.hom
      change (Q[C]).map (G.map f.hom) ≫ q.rightComparison.app Y.obj =
        q.rightComparison.app X.obj ≫ q.rightDerived.map ((Q[D]).map f.hom) at hn
      simp [Category.assoc, hn])).symm

@[simp]
theorem leftReplacementIso_hom_app (X : CofibrantObject C) :
    (q.leftReplacementIso.hom.app X) =
      q.leftComparison.app X.obj ≫ (Q[D]).map (iR (F.obj X.obj)) := by
  rfl

@[simp]
theorem rightReplacementIso_inv_app (Y : FibrantObject D) :
    (q.rightReplacementIso.inv.app Y) =
      (Q[C]).map (pQ (G.obj Y.obj)) ≫ q.rightComparison.app Y.obj := by
  rfl

/-- The derived adjunction sends the localized left replacement arrow to the
localized mate of that same arrow followed by the right derived comparison. -/
theorem replacement_unit_app (X : CofibrantObject C) :
    q.derivedAdjunction.unit.app ((Q[C]).obj X.obj) ≫
        q.rightDerived.map (q.leftReplacementIso.hom.app X) =
      (Q[C]).map (adj.unit.app X.obj ≫ G.map (iR (F.obj X.obj))) ≫
        q.rightComparison.app (R (F.obj X.obj)) := by
  simpa only [leftReplacementIso_hom_app, Adjunction.homEquiv_unit] using
    q.derived_homEquiv (iR (F.obj X.obj))

/-- The inverse derived Hom bijection sends the localized right replacement
arrow to its localized mate precomposed with the left derived comparison. -/
theorem replacement_counit_app (Y : FibrantObject D) :
    q.leftDerived.map (q.rightReplacementIso.inv.app Y) ≫
        q.derivedAdjunction.counit.app ((Q[D]).obj Y.obj) =
      q.leftComparison.app (P (G.obj Y.obj)) ≫
        (Q[D]).map (F.map (pQ (G.obj Y.obj)) ≫ adj.counit.app Y.obj) := by
  let f := pQ (G.obj Y.obj)
  have hf := q.derived_homEquiv ((adj.homEquiv _ _).symm f)
  rw [Equiv.apply_symm_apply] at hf
  have hm := congrArg
    (q.derivedAdjunction.homEquiv ((Q[C]).obj (P (G.obj Y.obj))) ((Q[D]).obj Y.obj)).symm hf
  simpa only [Equiv.symm_apply_apply, f, rightReplacementIso_inv_app, Adjunction.homEquiv_counit]
    using hm.symm

/-- In the original replacement objects, the unit is the mate of the left
replacement followed by the inverse image of the right replacement. -/
theorem transportedReplacementUnit (X : CofibrantObject C) :
    let Y := FibrantObject.mk (R (F.obj X.obj))
    q.derivedAdjunction.unit.app ((Q[C]).obj X.obj) ≫
        q.rightDerived.map (q.leftReplacementIso.hom.app X) ≫
        q.rightReplacementIso.hom.app Y =
      (Q[C]).map (adj.unit.app X.obj ≫ G.map (iR (F.obj X.obj))) ≫
        (localizedWeakEquivalenceIso (pQ (G.obj Y.obj))).inv := by
  dsimp only
  let Y := FibrantObject.mk (R (F.obj X.obj))
  apply (cancel_mono (q.rightReplacementIso.inv.app Y)).1
  dsimp only [Y]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  rw [← Category.assoc (q.derivedAdjunction.unit.app _), q.replacement_unit_app,
    q.rightReplacementIso_inv_app]
  change ((Q[C]).map _ ≫ q.rightComparison.app Y.obj) ≫ 𝟙 _ = (Q[C]).map _ ≫
    (localizedWeakEquivalenceIso (pQ (G.obj Y.obj))).inv ≫
    (localizedWeakEquivalenceIso (pQ (G.obj Y.obj))).hom ≫ q.rightComparison.app _
  rw [Category.comp_id, Iso.inv_hom_id_assoc]

/-- In the original replacement objects, the counit is the inverse image of
the left replacement followed by the mate of the right replacement. -/
theorem transportedReplacementCounit (Y : FibrantObject D) :
    let X := CofibrantObject.mk (P (G.obj Y.obj))
    q.leftReplacementIso.inv.app X ≫
        q.leftDerived.map (q.rightReplacementIso.inv.app Y) ≫
        q.derivedAdjunction.counit.app ((Q[D]).obj Y.obj) =
      (localizedWeakEquivalenceIso (iR (F.obj X.obj))).inv ≫
        (Q[D]).map (F.map (pQ (G.obj Y.obj)) ≫ adj.counit.app Y.obj) := by
  dsimp only
  let X := CofibrantObject.mk (P (G.obj Y.obj))
  apply (cancel_epi (q.leftReplacementIso.hom.app X)).1
  rw [Iso.hom_inv_id_app_assoc, q.replacement_counit_app, q.leftReplacementIso_hom_app]
  rw [Category.assoc]
  change q.leftComparison.app _ ≫ (Q[D]).map _ = q.leftComparison.app _ ≫
    (localizedWeakEquivalenceIso (iR (F.obj X.obj))).hom ≫
    (localizedWeakEquivalenceIso (iR (F.obj X.obj))).inv ≫ (Q[D]).map _
  rw [Iso.hom_inv_id_assoc]

end

end HigherToposTheory.IsQuillenAdjunction
