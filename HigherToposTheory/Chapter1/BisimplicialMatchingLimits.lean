module

public import HigherToposTheory.Chapter1.ReedyMatchingOpposite
public import HigherToposTheory.Chapter1.ReedySimplexCategory
public import LeanFormalizations.CompleteSegalSpaces.Reedy

/-!
# The literal matching limit of a bisimplicial set

For HTT Example A.2.9.21, compare the actual proper left coslice with the
horizontal boundary weight. The comparison preserves the matching map and
both projections of the relative pullback.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.BisimplicialReedy

open LeanFormalizations.CompleteSegalSpaces (horizontalColumn horizontalWeightedLimitMap)

abbrev R := simplexReedyCategory.op

/-- An index of the proper matching coslice in horizontal degree `n`. -/
abbrev FaceIndex (n : ℕ) := R.MatchingIndex (op ⦋n⦌)

private abbrev faceArrow {n : ℕ} (a : FaceIndex n) : a.obj.right.unop ⟶ ⦋n⦌ :=
  a.obj.hom.unop

private theorem faceArrow_mono {n : ℕ} (a : FaceIndex n) : Mono (faceArrow a) :=
  SimplexCategory.mono_iff_injective.2 ((simplexReedyCategory_right_iff _).1 a.property.1)

private theorem mem_boundary_of_proper_mono {n : ℕ} {k : SimplexCategory}
    (f : k ⟶ ⦋n⦌) [Mono f] (hn : k ≠ ⦋n⦌) :
    SSet.stdSimplex.objEquiv.{u}.symm f ∈ (SSet.boundary.{u} n).obj (op k) := by
  intro h
  have : Epi f := SimplexCategory.epi_iff_surjective.2 h
  exact hn (SimplexCategory.ext (le_antisymm (SimplexCategory.len_le_of_mono f)
    (SimplexCategory.len_le_of_epi f)))

/-- The actual proper-face simplex in the original boundary. -/
def boundaryFace {n : ℕ} (a : FaceIndex n) : (∂Δ[n] : SSet.{u}).obj a.obj.right := by
  let := faceArrow_mono a
  exact ⟨SSet.stdSimplex.objEquiv.symm (faceArrow a),
    mem_boundary_of_proper_mono (faceArrow a) (fun h ↦ a.property.2 (congrArg op h))⟩

private theorem boundaryFace_natural {n : ℕ} {a b : FaceIndex n} (g : a ⟶ b) :
    (∂Δ[n] : SSet.{u}).map g.hom.right (boundaryFace a) = boundaryFace b := by
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  exact congrArg Quiver.Hom.unop (Under.w g.hom)

/-- The original restriction of a map out of the boundary to a proper face. -/
def boundaryEval {n : ℕ} {Y : SSet.{u}} (s : (∂Δ[n] : SSet.{u}) ⟶ Y) (a : FaceIndex n) :
    Y.obj a.obj.right :=
  s.app _ (boundaryFace a)

private theorem boundaryEval_natural {n : ℕ} {Y : SSet.{u}} (s : (∂Δ[n] : SSet.{u}) ⟶ Y)
    {a b : FaceIndex n} (g : a ⟶ b) :
    Y.map g.hom.right (boundaryEval s a) = boundaryEval s b := by
  have h := congrArg (fun f ↦ f (boundaryFace a)) (s.naturality g.hom.right)
  simpa only [comp_apply, boundaryFace_natural, boundaryEval] using h.symm

private abbrev simplexFactorData {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (x : (∂Δ[n] : SSet.{u}).obj k) :=
  simplexReedyCategory.left.MapFactorizationData simplexReedyCategory.right
    (SSet.stdSimplex.objEquiv x.val)

private noncomputable def simplexFactorization {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (x : (∂Δ[n] : SSet.{u}).obj k) : simplexFactorData x :=
  (simplexReedyCategory.factorizationSystem.hasFactorization.nonempty_mapFactorizationData _).some

private theorem simplexFactor_proper {n : ℕ} {k : SimplexCategoryᵒᵖ}
    {x : (∂Δ[n] : SSet.{u}).obj k} (d : simplexFactorData x) : d.Z ≠ ⦋n⦌ := by
  intro h
  have : Mono d.p := SimplexCategory.mono_iff_injective.2
    ((simplexReedyCategory_right_iff _).1 d.hp)
  have hp : IsIso d.p := (SimplexCategory.isIso_iff_of_mono d.p).2 (congrArg SimplexCategory.len h)
  have : Epi d.i := SimplexCategory.epi_iff_surjective.2 ((simplexReedyCategory_left_iff _).1 d.hi)
  have he : Epi (SSet.stdSimplex.objEquiv x.val) := d.fac ▸ inferInstanceAs (Epi (d.i ≫ d.p))
  exact x.property (SimplexCategory.epi_iff_surjective.1 he)

private def factorFace {n : ℕ} {k : SimplexCategoryᵒᵖ} {x : (∂Δ[n] : SSet.{u}).obj k}
    (d : simplexFactorData x) : FaceIndex n :=
  ⟨Under.mk d.p.op, d.hp, fun h ↦ simplexFactor_proper d (congrArg unop h)⟩

private theorem boundaryFace_factor {n : ℕ} {k : SimplexCategoryᵒᵖ} {x : (∂Δ[n] : SSet.{u}).obj k}
    (a : FaceIndex n) (e : k.unop ⟶ a.obj.right.unop) (h : e ≫ faceArrow a = SSet.stdSimplex.objEquiv x.val) :
    (∂Δ[n] : SSet.{u}).map e.op (boundaryFace a) = x := by
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  exact h

private theorem boundaryEval_ext {n : ℕ} {Y : SSet.{u}} {s t : (∂Δ[n] : SSet.{u}) ⟶ Y}
    (h : ∀ a : FaceIndex n, boundaryEval s a = boundaryEval t a) : s = t := by
  ext k x
  let d := simplexFactorization x
  let a := factorFace d
  have hx : (∂Δ[n] : SSet.{u}).map d.i.op (boundaryFace a) = x :=
    boundaryFace_factor a d.i d.fac
  change s.app k x = t.app k x
  erw [← hx, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg (Y.map d.i.op) (h a)

private abbrev FaceFamily (n : ℕ) (Y : SSet.{u}) := ∀ a : FaceIndex n, Y.obj a.obj.right

private abbrev Compatible {n : ℕ} {Y : SSet.{u}} (s : FaceFamily n Y) : Prop :=
  ∀ ⦃a b : FaceIndex n⦄ (f : a ⟶ b), Y.map f.hom.right (s a) = s b

private noncomputable def glueValue {n : ℕ} {Y : SSet.{u}} (s : FaceFamily n Y)
    {k : SimplexCategoryᵒᵖ} (x : (∂Δ[n] : SSet.{u}).obj k) : Y.obj k :=
  let d := simplexFactorization x
  Y.map d.i.op (s (factorFace d))

-- An arbitrary proper-face factorization gives the same value as the chosen
-- epi–mono factorization, by the unique orthogonal triangle between them.
private theorem glueValue_factor {n : ℕ} {Y : SSet.{u}} {s : FaceFamily n Y}
    (hs : Compatible s) {k : SimplexCategoryᵒᵖ} {x : (∂Δ[n] : SSet.{u}).obj k}
    (a : FaceIndex n) (e : k.unop ⟶ a.obj.right.unop)
    (h : e ≫ faceArrow a = SSet.stdSimplex.objEquiv x.val) :
    glueValue s x = Y.map e.op (s a) := by
  let d := simplexFactorization x
  have sq : CommSq e d.i (faceArrow a) d.p := ⟨h.trans d.fac.symm⟩
  obtain ⟨g, hg, _⟩ := hasUniqueLiftingProperty_iff.1
    ((simplexReedyCategory.factorizationSystem.left_iff _).1 d.hi _ a.property.1) sq
  let f : a ⟶ factorFace d := ObjectProperty.homMk (Under.homMk g.op
    (congrArg Quiver.Hom.op hg.2))
  have hf : Y.map g.op (s a) = s (factorFace d) := hs f
  change Y.map d.i.op (s (factorFace d)) = _
  erw [← hf, ← comp_apply, ← Functor.map_comp, ← op_comp, hg.1]

private noncomputable def glueBoundary {n : ℕ} {Y : SSet.{u}} {s : FaceFamily n Y}
    (hs : Compatible s) : (∂Δ[n] : SSet.{u}) ⟶ Y where
  app _ := ↾fun x ↦ glueValue s x
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    intro x
    let d := simplexFactorization x
    have h : (f.unop ≫ d.i) ≫ faceArrow (factorFace d) =
        SSet.stdSimplex.objEquiv ((∂Δ[n] : SSet.{u}).map f x).val := by
      change (f.unop ≫ d.i) ≫ d.p = _
      rw [Category.assoc, d.fac]
      rfl
    change glueValue s ((∂Δ[n] : SSet.{u}).map f x) = Y.map f (glueValue s x)
    rw [glueValue_factor hs (factorFace d) (f.unop ≫ d.i) h]
    change Y.map (f.unop ≫ d.i).op (s (factorFace d)) =
      Y.map f (Y.map d.i.op (s (factorFace d)))
    erw [op_comp, Functor.map_comp, comp_apply]

private theorem glueBoundary_eval {n : ℕ} {Y : SSet.{u}} {s : FaceFamily n Y}
    (hs : Compatible s) (a : FaceIndex n) : boundaryEval (glueBoundary hs) a = s a := by
  change glueValue s (boundaryFace a) = _
  erw [glueValue_factor hs a (𝟙 _) (by simp [boundaryFace]), op_id]
  exact congrArg (fun f ↦ f (s a)) (Y.map_id a.obj.right)

/-- The literal matching diagram at the proper outgoing left maps of `op [n]`. -/
abbrev literalMatchingDiagram (X : SimplicialObject SSet.{u}) (n : ℕ) :=
  R.matchingDiagram X (op ⦋n⦌)

/-- Evaluation on the actual boundary face is a simplicial map. -/
def boundaryProjection (X : SimplicialObject SSet.{u}) {n : ℕ} (a : FaceIndex n) :
    LeanFormalizations.CompleteSegalSpaces.matchingObject X n ⟶ X.obj a.obj.right where
  app _ := ↾fun x ↦ boundaryEval x a
  naturality _ _ _ := rfl

private def boundaryMatchingCone (X : SimplicialObject SSet.{u}) (n : ℕ) :
    Cone (literalMatchingDiagram X n) where
  pt := LeanFormalizations.CompleteSegalSpaces.matchingObject X n
  π :=
    { app := fun a ↦ boundaryProjection X a
      naturality := fun a b f ↦ by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro x
        exact (boundaryEval_natural x f).symm }

private abbrev coneFaceFamily {X : SimplicialObject SSet.{u}} {n : ℕ}
    (t : Cone (literalMatchingDiagram X n)) {d : SimplexCategoryᵒᵖ} (y : t.pt.obj d) :
    FaceFamily n (horizontalColumn X d) := fun a ↦ (t.π.app a).app d y

private theorem coneFaceFamily_compatible {X : SimplicialObject SSet.{u}} {n : ℕ}
    (t : Cone (literalMatchingDiagram X n)) {d : SimplexCategoryᵒᵖ} (y : t.pt.obj d) :
    Compatible (coneFaceFamily t y) := by
  intro a b f
  exact congrArg (fun g ↦ g.app d y) (t.w f)

private noncomputable def coneToBoundary {X : SimplicialObject SSet.{u}} {n : ℕ}
    (t : Cone (literalMatchingDiagram X n)) :
    t.pt ⟶ LeanFormalizations.CompleteSegalSpaces.matchingObject X n where
  app _ := ↾fun y ↦ glueBoundary (coneFaceFamily_compatible t y)
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro y
    apply boundaryEval_ext
    intro a
    change boundaryEval (glueBoundary (coneFaceFamily_compatible t (t.pt.map f y))) a =
      (X.obj a.obj.right).map f (boundaryEval (glueBoundary (coneFaceFamily_compatible t y)) a)
    rw [glueBoundary_eval, glueBoundary_eval]
    exact NatTrans.naturality_apply (t.π.app a) f y

private noncomputable def boundaryMatchingConeIsLimit (X : SimplicialObject SSet.{u}) (n : ℕ) :
    IsLimit (boundaryMatchingCone X n) where
  lift := coneToBoundary
  fac t a := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro y
    exact glueBoundary_eval (coneFaceFamily_compatible t y) a
  uniq t m w := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro y
    apply boundaryEval_ext
    intro a
    change boundaryEval (m.app d y) a = boundaryEval (glueBoundary (coneFaceFamily_compatible t y)) a
    rw [glueBoundary_eval]
    exact congrArg (fun f ↦ f.app d y) (w a)

/-- The actual proper-face limit is the boundary-weighted simplicial set,
with the projections given by restrictions to the original proper faces. -/
noncomputable def literalMatchingIso (X : SimplicialObject SSet.{u}) (n : ℕ) :
    R.matchingObject X (op ⦋n⦌) ≅ LeanFormalizations.CompleteSegalSpaces.matchingObject X n :=
  limit.isoLimitCone ⟨_, boundaryMatchingConeIsLimit X n⟩

/-- Each literal proper-face projection is preserved by the comparison. -/
@[reassoc (attr := simp)]
theorem literalMatchingIso_hom_projection (X : SimplicialObject SSet.{u}) {n : ℕ}
    (a : FaceIndex n) :
    (literalMatchingIso X n).hom ≫ boundaryProjection X a = limit.π (literalMatchingDiagram X n) a :=
  limit.isoLimitCone_hom_π ⟨_, boundaryMatchingConeIsLimit X n⟩ a

variable {X Y : SimplicialObject SSet.{u}}

private theorem weightedMatchingMap_projection (X : SimplicialObject SSet.{u}) {n : ℕ}
    (a : FaceIndex n) : LeanFormalizations.CompleteSegalSpaces.matchingMap X n ≫ boundaryProjection X a =
      X.map a.obj.hom := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- Under the comparison, the original matching map restricts the universal
simplex along the actual boundary inclusion. -/
@[reassoc (attr := simp)]
theorem literalMatchingMap_comp_iso (X : SimplicialObject SSet.{u}) (n : ℕ) :
    R.matchingMap X (op ⦋n⦌) ≫ (literalMatchingIso X n).hom =
      LeanFormalizations.CompleteSegalSpaces.matchingMap X n := by
  apply (boundaryMatchingConeIsLimit X n).hom_ext
  intro a
  change (R.matchingMap X (op ⦋n⦌) ≫ (literalMatchingIso X n).hom) ≫ boundaryProjection X a = _
  erw [Category.assoc, literalMatchingIso_hom_projection, R.matchingMap_π, weightedMatchingMap_projection]

/-- The original action on the matching limit of a map of diagrams. -/
noncomputable def literalMatchingMapOf (f : X ⟶ Y) (n : ℕ) :
    R.matchingObject X (op ⦋n⦌) ⟶ R.matchingObject Y (op ⦋n⦌) :=
  limMap (Functor.whiskerLeft (R.matchingIndexToBase (op ⦋n⦌)) f)

@[reassoc (attr := simp)]
theorem literalMatchingMapOf_π (f : X ⟶ Y) {n : ℕ} (a : FaceIndex n) :
    literalMatchingMapOf f n ≫ limit.π (literalMatchingDiagram Y n) a =
      limit.π (literalMatchingDiagram X n) a ≫ f.app a.obj.right :=
  limMap_π _ _

private theorem boundaryMatchingMap_projection (f : X ⟶ Y) {n : ℕ} (a : FaceIndex n) :
    horizontalWeightedLimitMap f ∂Δ[n] ≫ boundaryProjection Y a =
      boundaryProjection X a ≫ f.app a.obj.right := rfl

/-- The comparison is natural for the actual map on matching limits. -/
@[reassoc]
theorem literalMatchingIso_natural (f : X ⟶ Y) (n : ℕ) :
    literalMatchingMapOf f n ≫ (literalMatchingIso Y n).hom =
      (literalMatchingIso X n).hom ≫ horizontalWeightedLimitMap f ∂Δ[n] := by
  apply (boundaryMatchingConeIsLimit Y n).hom_ext
  intro a
  change _ ≫ boundaryProjection Y a = _ ≫ boundaryProjection Y a
  erw [Category.assoc, literalMatchingIso_hom_projection, literalMatchingMapOf_π,
    Category.assoc, boundaryMatchingMap_projection, literalMatchingIso_hom_projection_assoc]
  rfl

private theorem literalMatchingSquare (f : X ⟶ Y) (n : ℕ) :
    R.matchingMap X (op ⦋n⦌) ≫ literalMatchingMapOf f n =
      f.app (op ⦋n⦌) ≫ R.matchingMap Y (op ⦋n⦌) := by
  apply limit.hom_ext
  intro a
  erw [Category.assoc, literalMatchingMapOf_π,
    ← Category.assoc (R.matchingMap X (op ⦋n⦌)), R.matchingMap_π,
    Category.assoc, R.matchingMap_π]
  exact f.naturality a.obj.hom

/-- The original relative matching pullback over the literal matching limit. -/
noncomputable abbrev literalRelativeMatchingObject (f : X ⟶ Y) (n : ℕ) :=
  pullback (literalMatchingMapOf f n) (R.matchingMap Y (op ⦋n⦌))

/-- The actual map into the relative matching pullback. -/
noncomputable def literalRelativeMatchingMap (f : X ⟶ Y) (n : ℕ) :
    X.obj (op ⦋n⦌) ⟶ literalRelativeMatchingObject f n :=
  pullback.lift (R.matchingMap X (op ⦋n⦌)) (f.app (op ⦋n⦌)) (literalMatchingSquare f n)

/-- The first projection is the original proper-face matching map. -/
@[reassoc (attr := simp)]
theorem literalRelativeMatchingMap_fst (f : X ⟶ Y) (n : ℕ) :
    literalRelativeMatchingMap f n ≫ pullback.fst
      (literalMatchingMapOf f n) (R.matchingMap Y (op ⦋n⦌)) = R.matchingMap X (op ⦋n⦌) :=
  pullback.lift_fst _ _ _

/-- The second projection is the original degree component. -/
@[reassoc (attr := simp)]
theorem literalRelativeMatchingMap_snd (f : X ⟶ Y) (n : ℕ) :
    literalRelativeMatchingMap f n ≫ pullback.snd
      (literalMatchingMapOf f n) (R.matchingMap Y (op ⦋n⦌)) = f.app (op ⦋n⦌) :=
  pullback.lift_snd _ _ _

/-- The comparison of the two actual relative matching pullbacks. -/
noncomputable def literalRelativeMatchingIso (f : X ⟶ Y) (n : ℕ) :
    literalRelativeMatchingObject f n ≅ LeanFormalizations.CompleteSegalSpaces.relativeMatchingObject f n :=
  asIso (pullback.map _ _ _ _ (literalMatchingIso X n).hom (𝟙 _) (literalMatchingIso Y n).hom
    (literalMatchingIso_natural f n) (by rw [literalMatchingMap_comp_iso, Category.id_comp]))

/-- On the first projection the comparison is the actual matching-limit map. -/
@[reassoc (attr := simp)]
theorem literalRelativeMatchingIso_fst (f : X ⟶ Y) (n : ℕ) :
    (literalRelativeMatchingIso f n).hom ≫ pullback.fst
      (horizontalWeightedLimitMap f ∂Δ[n]) (LeanFormalizations.CompleteSegalSpaces.matchingMap Y n) =
      pullback.fst (literalMatchingMapOf f n) (R.matchingMap Y (op ⦋n⦌)) ≫
        (literalMatchingIso X n).hom :=
  pullback.lift_fst _ _ _

/-- On the second projection the comparison is the identity on the given target level. -/
@[reassoc (attr := simp)]
theorem literalRelativeMatchingIso_snd (f : X ⟶ Y) (n : ℕ) :
    (literalRelativeMatchingIso f n).hom ≫ pullback.snd
      (horizontalWeightedLimitMap f ∂Δ[n]) (LeanFormalizations.CompleteSegalSpaces.matchingMap Y n) =
      pullback.snd (literalMatchingMapOf f n) (R.matchingMap Y (op ⦋n⦌)) := by
  erw [literalRelativeMatchingIso, pullback.lift_snd, Category.comp_id]

/-- The original relative matching map corresponds to the boundary-weight
map, retaining both the actual source restrictions and the target component. -/
@[reassoc]
theorem literalRelativeMatchingMap_comp_iso (f : X ⟶ Y) (n : ℕ) :
    literalRelativeMatchingMap f n ≫ (literalRelativeMatchingIso f n).hom =
      LeanFormalizations.CompleteSegalSpaces.relativeMatchingMap f n := by
  apply pullback.hom_ext
  · erw [Category.assoc, literalRelativeMatchingIso_fst, ← Category.assoc,
      literalRelativeMatchingMap_fst, literalMatchingMap_comp_iso]
    exact (pullback.lift_fst _ _ _).symm
  · erw [Category.assoc, literalRelativeMatchingIso_snd, literalRelativeMatchingMap_snd]
    exact (pullback.lift_snd _ _ _).symm

end HigherToposTheory.BisimplicialReedy
