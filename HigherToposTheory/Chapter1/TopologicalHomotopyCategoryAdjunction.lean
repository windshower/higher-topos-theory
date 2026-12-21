module

public import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
public import HigherToposTheory.Chapter1.GeometricHomotopyPoints
public import Mathlib.CategoryTheory.Adjunction.Basic
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalCategories

/-!
# Path components, discrete spaces and topological categories

[HTT Remark 1.2.3.2, printed p. 29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=47)
(April 9, 2017) warns that the simplicial adjunction between homotopy categories and
discrete enrichments (`simplicialComponentAdjunction`) has no exact topological
counterpart. The reason given is that path components `π₀ : CG → Set` form a left
adjoint only on locally path-connected spaces. Here CG is the Book's category
`CompactlyGeneratedWeakHausdorff` of HTT §1.1.1.

We make each part precise.

* `locallyPathConnectedComponentsAdjunction`: on locally path-connected CG spaces,
  path components are left adjoint to the discrete-space functor.
* `not_isLeftAdjoint_cgComponents`: on all of CG, path components (the Book's
  `cgComponents`) have no right adjoint at all.
* `not_isRightAdjoint_cgDiscreteFunctor`: the discrete-space functor `Set → CG` has
  no left adjoint. The witness is the Cantor space of sequences in a two-point
  discrete space, with the product topology. It is compact and infinite, so it is
  not discrete. Informally, it is the CG product of countably many two-point
  discrete spaces, which a right adjoint would have to preserve; the proofs do not
  use this identification.
* `not_isRightAdjoint_discreteTopologicalFunctor`: the full and faithful inclusion
  `TopologicalCategory.discreteTopologicalFunctor` of ordinary categories into
  topological categories with discrete mapping spaces has no left adjoint, so in
  particular the topological homotopy category is not one. The witness is a
  one-object topological category whose endomorphisms form the Cantor space.

We do not read the remark as characterizing the locally path-connected spaces:
the adjunction also holds on spaces whose path components are open, such as
path-connected spaces that are not locally path-connected.

Both no-left-adjoint proofs use only naturality of a hom bijection in the target
variable. A family of maps into the discrete factors is transposed, combined in
the product of sets or categories, and transposed back. The resulting continuous
map is the identity of the Cantor space onto its discrete copy, which is
impossible.
-/

public section

open CategoryTheory
open scoped Topology

universe u v

namespace HigherToposTheory

noncomputable section

open TopologicalCategory (discreteSpace)

/-- Sets and functions, regarded as discrete CG spaces and continuous maps. -/
@[expose] def cgDiscreteFunctor : Type u ⥤ CompactlyGeneratedWeakHausdorff.{u} where
  obj := discreteSpace
  map f := cgHom ⟨f, continuous_of_discreteTopology⟩

/-- Sequences in a two-point discrete space, with the product topology: the Cantor space. -/
private abbrev Cantor : Type u := ULift.{u} ℕ → ULift.{u} (Fin 2)

/-- The product topology on `Cantor` is not discrete: the space is compact and infinite. -/
private theorem not_discreteTopology_cantor : ¬ DiscreteTopology Cantor.{u} := by
  intro h
  have := finite_of_compact_of_discrete (X := Cantor.{u})
  exact not_finite Cantor.{u}

/-- `Cantor` as a CG space. -/
private abbrev cantorCG : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of Cantor.{u}, isWeakHausdorff_of_t2 Cantor.{u}⟩

/-- A coordinate projection, as a continuous map into the discrete space. -/
private def coordinate (i : ULift.{u} ℕ) :
    C(Cantor.{u}, (discreteSpace (ULift.{u} (Fin 2))).obj) :=
  ⟨fun s ↦ s i, continuous_discrete_rng.2 fun b ↦
    (isOpen_discrete ({b} : Set (ULift.{u} (Fin 2)))).preimage (continuous_apply i)⟩

/-- If the identity of `Cantor` is continuous into the discrete topology, the
product topology is discrete. -/
private theorem not_continuous_id_discrete :
    ¬ Continuous (X := Cantor.{u}) (Y := (discreteSpace Cantor.{u}).obj) id := by
  intro h
  apply not_discreteTopology_cantor.{u}
  exact ⟨le_antisymm (continuous_id_iff_le.1 h) bot_le⟩

/-- The discrete-space functor from sets to CG has no left adjoint. Informally, a right
adjoint preserves products, while the CG product of countably many two-point discrete
spaces is the Cantor space, which is compact and infinite and so not discrete. The
proof transposes the coordinate projections of the Cantor space to the left, pairs
them, and transposes back. The result is the identity of the Cantor space as a
continuous map into the discrete topology. -/
theorem not_isRightAdjoint_cgDiscreteFunctor : ¬ cgDiscreteFunctor.{u}.IsRightAdjoint := by
  rintro ⟨L, ⟨adj⟩⟩
  let p (i : ULift.{u} ℕ) : cantorCG.{u} ⟶ cgDiscreteFunctor.obj (ULift.{u} (Fin 2)) :=
    cgHom (coordinate i)
  let φ : L.obj cantorCG.{u} ⟶ Cantor.{u} := ↾fun z i ↦ (adj.homEquiv _ _).symm (p i) z
  let q := adj.homEquiv _ _ φ
  have hq (i : ULift.{u} ℕ) :
      q ≫ cgDiscreteFunctor.map (↾fun s : Cantor.{u} ↦ s i) = p i := by
    have hφ : φ ≫ (↾fun s : Cantor.{u} ↦ s i) = (adj.homEquiv _ _).symm (p i) := rfl
    rw [← adj.homEquiv_naturality_right, hφ, Equiv.apply_symm_apply]
  apply not_continuous_id_discrete.{u}
  have hfun : ∀ s : Cantor.{u}, ConcreteCategory.hom q.hom s = s := fun s ↦
    funext fun i ↦ congrArg (fun f : cantorCG.{u} ⟶ cgDiscreteFunctor.obj (ULift.{u} (Fin 2)) ↦
      ConcreteCategory.hom f.hom s) (hq i)
  have hc := (ConcreteCategory.hom q.hom).continuous
  rw [show ⇑(ConcreteCategory.hom q.hom) = id from funext hfun] at hc
  exact hc

/-- A continuous map into a discrete space is constant along each path. -/
private theorem eq_of_path {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] (f : C(X, Y)) {x y : X} (p : Path x y) : f x = f y := by
  have h := (f.continuous.comp p.continuous).isConst_of_preconnectedSpace 0 1
  simpa only [Function.comp_apply, Path.source, Path.target] using h

/-- A path in `Cantor` is constant, as the space is totally disconnected. -/
private theorem eq_of_path_cantor {x y : Cantor.{u}} (p : Path x y) : x = y := by
  have h := (isPreconnected_range p.continuous).subsingleton
    (Set.mem_range_self 0) (Set.mem_range_self 1)
  rwa [Path.source, Path.target] at h

/-- Taking path components of CG spaces is not a left adjoint. Through a right
adjoint `R`, every function from the path components of the Cantor space to a
two-point set would give a continuous map into the T1 space `R` of that set, so every
subset of the Cantor space would be closed. -/
theorem not_isLeftAdjoint_cgComponents : ¬ cgComponents.{u}.IsLeftAdjoint := by
  rintro ⟨R, ⟨adj⟩⟩
  let A := ULift.{u} Bool
  let e (a : A) : (R.obj A).obj :=
    ConcreteCategory.hom (adj.homEquiv cgPoint A (↾fun _ ↦ a)).hom PUnit.unit
  have he : Function.Injective e := by
    intro a b h
    have hm : adj.homEquiv cgPoint A (↾fun _ ↦ a) = adj.homEquiv cgPoint A (↾fun _ ↦ b) := by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro t
      exact h
    exact congrArg (fun f : cgComponents.obj cgPoint ⟶ A ↦ f (ZerothHomotopy.mk PUnit.unit))
      ((adj.homEquiv cgPoint A).injective hm)
  apply not_discreteTopology_cantor.{u}
  refine discreteTopology_iff_isOpen_singleton.2 fun z₀ ↦ isClosed_compl_iff.1 ?_
  classical
  let S : Set Cantor.{u} := {z₀}ᶜ
  let χ : cgComponents.obj cantorCG.{u} ⟶ A :=
    ↾ZerothHomotopy.lift (fun z ↦ ULift.up (decide (z ∈ S))) (fun _ _ p ↦ by
      rw [eq_of_path_cantor p])
  let g := adj.homEquiv _ _ χ
  have hg (z : Cantor.{u}) : ConcreteCategory.hom g.hom z = e (ULift.up (decide (z ∈ S))) := by
    let pt : cgPoint ⟶ cantorCG.{u} := cgPointMap z
    have h := adj.homEquiv_naturality_left pt χ
    have hχ : cgComponents.map pt ≫ χ = ↾fun _ ↦ ULift.up (decide (z ∈ S)) := by
      apply ConcreteCategory.hom_ext
      intro c
      obtain ⟨t, rfl⟩ := ZerothHomotopy.mk_surjective c
      rfl
    rw [hχ] at h
    exact congrArg (fun f : cgPoint ⟶ R.obj A ↦ ConcreteCategory.hom f.hom PUnit.unit) h.symm
  have hS : S = ConcreteCategory.hom g.hom ⁻¹' {e (ULift.up true)} := by
    ext z
    rw [Set.mem_preimage, Set.mem_singleton_iff, hg, he.eq_iff]
    constructor
    · intro hz
      simp only [hz, decide_true]
    · intro hz
      simpa using congrArg ULift.down hz
  rw [show ({z₀}ᶜ : Set Cantor.{u}) = S from rfl, hS]
  exact ((R.obj A).property.isClosed_singleton _).preimage (ConcreteCategory.hom g.hom).continuous

/-- The locally path-connected CG spaces. -/
abbrev locallyPathConnectedCG : ObjectProperty CompactlyGeneratedWeakHausdorff.{u} :=
  fun X ↦ LocallyPathConnectedSpace X.obj

/-- Discrete spaces, as locally path-connected CG spaces. -/
@[expose] def locallyPathConnectedDiscreteFunctor :
    Type u ⥤ locallyPathConnectedCG.{u}.FullSubcategory :=
  ObjectProperty.lift _ cgDiscreteFunctor
    (fun A ↦ show LocallyPathConnectedSpace (discreteSpace A).obj from inferInstance)

/-- Path components of locally path-connected CG spaces. -/
abbrev locallyPathConnectedComponentsFunctor :
    locallyPathConnectedCG.{u}.FullSubcategory ⥤ Type u :=
  locallyPathConnectedCG.ι ⋙ cgComponents

/-- On a locally path-connected space, a function on path components gives a
continuous map into the discrete space. -/
private def componentsMap (X : locallyPathConnectedCG.{u}.FullSubcategory) {A : Type u}
    (g : ZerothHomotopy X.obj.obj → A) : C(X.obj.obj, (discreteSpace A).obj) :=
  haveI : LocallyPathConnectedSpace X.obj.obj := X.property
  ⟨fun x ↦ g (ZerothHomotopy.mk x),
    (continuous_of_discreteTopology (f := fun c : ZerothHomotopy X.obj.obj ↦
      (show (discreteSpace A).obj from g c))).comp ZerothHomotopy.isQuotientMap_mk.continuous⟩

/-- On locally path-connected CG spaces, path components are left adjoint to the
discrete-space functor. -/
def locallyPathConnectedComponentsAdjunction :
    locallyPathConnectedComponentsFunctor.{u} ⊣ locallyPathConnectedDiscreteFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X A :=
        { toFun g := ObjectProperty.homMk (cgHom (componentsMap X g))
          invFun f := ↾ZerothHomotopy.lift (cgContinuousMap f.hom)
            (fun _ _ p ↦ eq_of_path (Y := (discreteSpace A).obj) (cgContinuousMap f.hom) p)
          left_inv g := by
            apply ConcreteCategory.hom_ext
            intro c
            obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
            rfl
          right_inv f := rfl }
      homEquiv_naturality_left_symm := by
        intro X' X A f g
        apply ConcreteCategory.hom_ext
        intro c
        obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
        rfl
      homEquiv_naturality_right := by
        intro X A A' f g
        rfl }

/-- The continuous map adjoint to a function on path components sends each point to
the value on its component. -/
theorem locallyPathConnectedComponentsAdjunction_homEquiv_apply
    (X : locallyPathConnectedCG.{u}.FullSubcategory) (A : Type u)
    (g : locallyPathConnectedComponentsFunctor.obj X ⟶ A) (x : X.obj.obj) :
    ConcreteCategory.hom (locallyPathConnectedComponentsAdjunction.homEquiv X A g).hom.hom x =
      g (ZerothHomotopy.mk x) := by
  rw [locallyPathConnectedComponentsAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

namespace TopologicalCategory

/-- An ordinary functor as an enriched functor of discrete topological categories. -/
@[expose] def discreteTopologicalMap {C D : Cat.{u, v}} (F : C ⟶ D) :
    discreteTopologicalCategory C ⟶ discreteTopologicalCategory D where
  obj := F.toFunctor.obj
  map x y := cgHom ⟨fun f : (show C from x) ⟶ (show C from y) ↦ F.toFunctor.map f,
    (continuous_of_discreteTopology : Continuous
      (fun f : TopCat.discrete.obj ((show C from x) ⟶ (show C from y)) ↦
        (show TopCat.discrete.obj (F.toFunctor.obj x ⟶ F.toFunctor.obj y) from
          F.toFunctor.map f)))⟩
  map_id x := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact F.toFunctor.map_id x
  map_comp x y z := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    exact F.toFunctor.map_comp f g

/-- Ordinary categories and functors, regarded as topological categories with
discrete mapping spaces. -/
@[expose] def discreteTopologicalFunctor : Cat.{u, v} ⥤ TopologicalCategory.{u, v} where
  obj C := discreteTopologicalCategory C
  map := discreteTopologicalMap
  map_id C := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl)
  map_comp F G := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl)

/-- The ordinary functor recovered from an enriched functor of discrete topological
categories by reading it on points. -/
private def pointFunctor {C D : Cat.{u, v}}
    (E : discreteTopologicalFunctor.obj C ⟶ discreteTopologicalFunctor.obj D) : C ⥤ D where
  obj := E.obj
  map {x y} f := cgContinuousMap (E.map x y) f
  map_id x := congr(cgContinuousMap $(E.map_id x) PUnit.unit)
  map_comp {x y z} f g := congr(cgContinuousMap $(E.map_comp x y z) (f, g))

instance : discreteTopologicalFunctor.{u, v}.Faithful where
  map_injective {C D} F G h := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.hext (fun x ↦ congrArg (fun E ↦ E.obj x) h) (fun x y f ↦ ?_)
    exact congr_arg_heq
      (fun E : discreteTopologicalFunctor.obj C ⟶ discreteTopologicalFunctor.obj D ↦
        cgContinuousMap (E.map x y) f) h

instance : discreteTopologicalFunctor.{u, v}.Full where
  map_surjective {C D} E := by
    refine ⟨(pointFunctor E).toCatHom, EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)⟩
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl

end TopologicalCategory

open TopologicalCategory (discreteTopologicalFunctor)

/-- One object, with the elements of a monoid as arrows. -/
private def MonoidCat (_ : Type u) : Type v := PUnit.{v + 1}

private instance (N : Type u) [Monoid N] : Category.{u} (MonoidCat.{u, v} N) where
  Hom _ _ := N
  id _ := 1
  comp f g := f * g
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

/-- `Cantor` with its coordinatewise monoid structure, as a topological category
with one object. -/
private def cantorMonoid : TopologicalCategory.{u, v} where
  Obj := PUnit.{v + 1}
  enrichment :=
    { Hom _ _ := cantorCG.{u}
      id _ := cgHom (ContinuousMap.const _ 1)
      comp _ _ _ := cgHom ⟨fun p : Cantor.{u} × Cantor.{u} ↦ p.1 * p.2,
        continuous_le_dom (compactGeneration_refines _) continuous_mul⟩
      id_comp _ _ := by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact one_mul f
      comp_id _ _ := by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact mul_one f
      assoc _ _ _ _ := by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact mul_assoc f.1 f.2.1 f.2.2 }

/-- A coordinate projection of `cantorMonoid` into a discrete two-element monoid. -/
private def coordinateFunctor (i : ULift.{u} ℕ) :
    cantorMonoid.{u, v} ⟶
      discreteTopologicalFunctor.obj (Cat.of (MonoidCat.{u, v} (ULift.{u} (Fin 2)))) where
  obj _ := PUnit.unit
  map _ _ := cgHom (coordinate i)
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl

/-- The coordinate projection of a one-object category on the coordinatewise monoid. -/
private def coordinateProjection (i : ULift.{u} ℕ) :
    Cat.of (MonoidCat.{u, v} Cantor.{u}) ⟶ Cat.of (MonoidCat.{u, v} (ULift.{u} (Fin 2))) :=
  Functor.toCatHom
    { obj _ := PUnit.unit
      map {_ _} s := (s : Cantor.{u}) i
      map_id _ := rfl
      map_comp _ _ := rfl }

/-- The full and faithful inclusion of ordinary categories as topological categories
with discrete mapping spaces has no left adjoint; in particular the topological
homotopy category is not left adjoint to it. The test object has one object and the
Cantor space, with coordinatewise multiplication, as endomorphisms. Its coordinate
projections to a two-element monoid are transposed to the left, paired in the
product monoid, and transposed back. On endomorphisms this gives the identity of
the Cantor space as a continuous map into the discrete topology. -/
theorem not_isRightAdjoint_discreteTopologicalFunctor :
    ¬ discreteTopologicalFunctor.{u, v}.IsRightAdjoint := by
  rintro ⟨L, ⟨adj⟩⟩
  let f (i : ULift.{u} ℕ) := (adj.homEquiv _ _).symm (coordinateFunctor.{u, v} i)
  let Φ : (L.obj cantorMonoid.{u, v}) ⥤ MonoidCat.{u, v} Cantor.{u} :=
    { obj _ := PUnit.unit
      map {x y} g := fun i ↦ (show ULift.{u} (Fin 2) from (f i).toFunctor.map g)
      map_id x := funext fun i ↦ (f i).toFunctor.map_id x
      map_comp g h := funext fun i ↦ (f i).toFunctor.map_comp g h }
  have hΦ (i : ULift.{u} ℕ) : Φ.toCatHom ≫ coordinateProjection i = f i := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  let q := adj.homEquiv _ _ Φ.toCatHom
  have hq (i : ULift.{u} ℕ) :
      q ≫ discreteTopologicalFunctor.map (coordinateProjection i) = coordinateFunctor i := by
    rw [← adj.homEquiv_naturality_right, hΦ, Equiv.apply_symm_apply]
  apply not_continuous_id_discrete.{u}
  have hfun (s : Cantor.{u}) : cgContinuousMap (q.map PUnit.unit PUnit.unit) s = s :=
    funext fun i ↦ congrArg (fun E : cantorMonoid.{u, v} ⟶ _ ↦
      (show ULift.{u} (Fin 2) from cgContinuousMap (E.map PUnit.unit PUnit.unit) s)) (hq i)
  have hc := (cgContinuousMap (q.map PUnit.unit PUnit.unit)).continuous
  rw [show ⇑(cgContinuousMap (q.map PUnit.unit PUnit.unit)) = id from funext hfun] at hc
  exact hc

end

end HigherToposTheory
