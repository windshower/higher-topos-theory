module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGeneratorSizes

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel.FilteredRepresentatives HigherToposTheory.EnrichedModel.FilteredEnrichedColimits

namespace HigherToposTheory.EnrichedModel

noncomputable section
universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {J : Type w} [SmallCategory J] [IsFiltered J]
  {F G : J ⥤ EnrichedCat.{w,u,w} V} (η : F ⟶ G)
  [HasColimitsOfSize.{w,w} V]

section Tail

variable {j : J} (a b : F.obj j)

omit [IsFiltered J] [HasColimitsOfSize.{w,w} V] in
theorem tailEndpoint (k : Under j) (x : F.obj j) :
    (η.app k.right).obj ((F.map k.hom).obj x) = (G.map k.hom).obj ((η.app j).obj x) :=
  congrArg (fun h : F.obj j ⟶ G.obj k.right ↦ h.obj x) (η.naturality k.hom)

set_option backward.isDefEq.respectTransparency false in
def pairTailComparison :
    pairTail F (a := a) (b := b) rfl rfl ⟶
      pairTail G (a := (η.app j).obj a) (b := (η.app j).obj b) rfl rfl where
  app k := mapHom (η.app k.right) (tailEndpoint η k a) (tailEndpoint η k b)
  naturality k l f := by
    let xf (x : F.obj j) : (F.map f.right).obj ((F.map k.hom).obj x) = (F.map l.hom).obj x :=
      congrArg (fun h : F.obj j ⟶ F.obj l.right ↦ h.obj x)
        ((F.map_comp _ _).symm.trans (congrArg F.map (Under.w f)))
    let xg (x : G.obj j) : (G.map f.right).obj ((G.map k.hom).obj x) = (G.map l.hom).obj x :=
      congrArg (fun h : G.obj j ⟶ G.obj l.right ↦ h.obj x)
        ((G.map_comp _ _).symm.trans (congrArg G.map (Under.w f)))
    erw [pairTail_map F rfl rfl f (xf a) (xf b),
      pairTail_map G rfl rfl f (xg ((η.app j).obj a)) (xg ((η.app j).obj b))]
    have eh (x : F.obj j) : (η.app k.right ≫ G.map f.right).obj ((F.map k.hom).obj x) =
        (G.map l.hom).obj ((η.app j).obj x) :=
      (congrArg (G.map f.right).obj (tailEndpoint η k x)).trans (xg ((η.app j).obj x))
    exact mapHom_comp (η.naturality f.right) (xf a) (xf b)
      (tailEndpoint η l a) (tailEndpoint η l b) (eh a) (eh b) |>.trans
      ((mapHom_comp rfl (tailEndpoint η k a) (tailEndpoint η k b)
        (xg ((η.app j).obj a)) (xg ((η.app j).obj b)) (eh a) (eh b)).symm)

end Tail

variable [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

def filteredComparison : enrichedColimit F ⟶ enrichedColimit G :=
  (enrichedIsColimit F).desc ((Cocone.precompose η).obj (enrichedCocone G))

theorem filteredComparison_fac (j : J) :
    stageLeg F j ≫ filteredComparison η = η.app j ≫ stageLeg G j :=
  (enrichedIsColimit F).fac _ j

theorem filteredComparison_obj (j : J) (a : F.obj j) :
    (filteredComparison η).obj (objι F j a) = objι G j ((η.app j).obj a) :=
  congrArg (fun h : F.obj j ⟶ enrichedColimit G ↦ h.obj a) (filteredComparison_fac η j)

set_option backward.isDefEq.respectTransparency false in
theorem filteredComparison_hom_comm {j : J} (a b : F.obj j) (k : Under j) :
    (pairTailCocone F (a := a) (b := b) rfl rfl).ι.app k ≫
      mapHom (filteredComparison η) (filteredComparison_obj η j a) (filteredComparison_obj η j b) =
    (pairTailComparison η a b).app k ≫
      (pairTailCocone G (a := (η.app j).obj a) (b := (η.app j).obj b) rfl rfl).ι.app k := by
  let e (x : F.obj j) := leg_map (objDiagram F) k.hom x
  let d (x : F.obj j) := leg_map (objDiagram G) k.hom ((η.app j).obj x)
  let A := stageLeg F k.right
  let B := stageLeg G k.right
  have hA (a b : F.obj j) :
      (pairTailCocone F (a := a) (b := b) rfl rfl).ι.app k = mapHom A (e a) (e b) :=
    (pairTailLeg F rfl rfl k).trans (homι_transport F rfl rfl (e a) (e b)).symm
  have hB :
      (pairTailCocone G (a := (η.app j).obj a) (b := (η.app j).obj b) rfl rfl).ι.app k =
         mapHom B (d a) (d b) :=
    (pairTailLeg G rfl rfl k).trans (homι_transport G rfl rfl (d a) (d b)).symm
  rw [hA, hB]
  exact mapHom_comp (filteredComparison_fac η k.right) (e a) (e b)
    (filteredComparison_obj η j a) (filteredComparison_obj η j b)
    ((congrArg B.obj (tailEndpoint η k a)).trans (d a))
    ((congrArg B.obj (tailEndpoint η k b)).trans (d b)) |>.trans
    (mapHom_comp rfl (tailEndpoint η k a) (tailEndpoint η k b) (d a) (d b) _ _).symm

variable [ModelCategory V]

section AlongLocalization

variable [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]

set_option backward.isDefEq.respectTransparency false in
theorem filteredComparison_hom_weakEquivalence
    (hη : ∀ j a b, WeakEquivalence ((η.app j).map a b))
    (x y : enrichedColimit F) : WeakEquivalence ((filteredComparison η).map x y) := by
  obtain ⟨j, v, hv⟩ := exists_tuple (objDiagram F) (pair x y)
  let a := v ⟨false⟩
  let b := v ⟨true⟩
  have ha : objι F j a = x := hv ⟨false⟩
  have hb : objι F j b = y := hv ⟨true⟩
  change WeakEquivalence ((filteredComparison η).map (show FilteredEnrichedColimits.Obj F from x)
    (show FilteredEnrichedColimits.Obj F from y))
  cases ha
  cases hb
  rw [weakEquivalence_iff]
  have h : weakEquivalences V
      (mapHom (filteredComparison η) (filteredComparison_obj η j a) (filteredComparison_obj η j b)) := by
    refine IsStableUnderColimitsOfShape.condition _ _ _ _
      (isColimitPairTail F rfl rfl) (isColimitPairTail G rfl rfl) (pairTailComparison η a b)
      (fun k ↦ ?_) _ (filteredComparison_hom_comm η a b)
    change weakEquivalences V (_ ≫ castHom _ _)
    have : IsIso (castHom (tailEndpoint η k a) (tailEndpoint η k b)) := by
      unfold castHom
      infer_instance
    exact RespectsIso.postcomp _ _ _ ((weakEquivalence_iff _).mp (hη k.right _ _))
  have hi : IsIso (castHom (filteredComparison_obj η j a) (filteredComparison_obj η j b)) := by
    unfold castHom
    infer_instance
  exact (cancel_right_of_respectsIso (weakEquivalences V) _ _).mp h

variable {H : Type*} [Category* H] [MonoidalCategory H]
  (L : V ⥤ H) [L.LaxMonoidal]

/-- The underlying functor after changing enrichment using the original Hom maps. -/
abbrev forgetAlong {C D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) :=
  EnrichedFunctor.forget (C := TransportEnrichment L C)
    (D := TransportEnrichment L D) (transport L f)

/-- Test the original enriched Hom maps and essential surjectivity in the
ordinary category obtained by the given change of enrichment. -/
def enrichedWeakEquivalencesAlong : MorphismProperty (EnrichedCat.{w,u,w} V) :=
  fun _ _ f ↦ (∀ x y, WeakEquivalence (f.map x y)) ∧ (forgetAlong L f).EssSurj

omit [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}] in
theorem enrichedWeakEquivalencesAlong_of_surjective {C D : EnrichedCat.{w,u,w} V}
    (f : C ⟶ D) (hobj : Function.Surjective f.obj)
    (hmap : ∀ x y, WeakEquivalence (f.map x y)) :
    enrichedWeakEquivalencesAlong L f := by
  refine ⟨hmap, ⟨fun y ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hobj (show (D : Type w) from y)
  exact ⟨ForgetEnrichment.of H (C := TransportEnrichment L C) x, ⟨eqToIso hx⟩⟩

omit [ModelCategory V] [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}] in
set_option backward.isDefEq.respectTransparency false in
theorem filteredComparison_essSurjAlong (hη : ∀ j, (forgetAlong L (η.app j)).EssSurj) :
    (forgetAlong L (filteredComparison η)).EssSurj where
  mem_essImage y := by
    obtain ⟨j, b, e⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (objDiagram G))
      (show FilteredEnrichedColimits.Obj G from y)
    obtain ⟨a, ⟨i⟩⟩ := (hη j).mem_essImage b
    refine ⟨objι F j a, ⟨?_⟩⟩
    exact eqToIso (filteredComparison_obj η j a) ≪≫
      (forgetAlong L (stageLeg G j)).mapIso i ≪≫ eqToIso e

/-- Both conditions of HTT A.3.2.1 pass to the induced functor of the actual
filtered colimits. Transition functors may identify objects. -/
theorem filteredComparison_weakEquivalenceAlong (hη : ∀ j, enrichedWeakEquivalencesAlong L (η.app j)) :
    enrichedWeakEquivalencesAlong L (filteredComparison η) :=
  ⟨filteredComparison_hom_weakEquivalence η (fun j ↦ (hη j).1),
    filteredComparison_essSurjAlong η L (fun j ↦ (hη j).2)⟩

omit [IsFiltered J] [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}] in
set_option backward.isDefEq.respectTransparency false in
theorem enrichedWeakEquivalencesAlong_containsIsomorphisms :
    isomorphisms (EnrichedCat.{w,u,w} V) ≤ enrichedWeakEquivalencesAlong L := by
  intro C D f hf
  have : IsIso f := hf
  let g := inv f
  have ei : f ≫ g = 𝟙 C := IsIso.hom_inv_id _
  have ej : g ≫ f = 𝟙 D := IsIso.inv_hom_id _
  have e (x : C) : g.obj (f.obj x) = x :=
    congrArg (fun h : C ⟶ C ↦ h.obj x) ei
  refine enrichedWeakEquivalencesAlong_of_surjective L f (fun y ↦ ⟨g.obj y,
    congrArg (fun h : D ⟶ D ↦ h.obj y) ej⟩) fun a b ↦ ?_
  have : IsIso (f.map a b) := by
    refine ⟨mapHom g (e a) (e b), ?_, ?_⟩
    · have hh := mapHom_comp ei (a := a) (b := b) rfl rfl (e a) (e b) rfl rfl
      rw [mapHom_rfl, mapHom_rfl] at hh
      exact hh
    · have hh := mapHom_comp ej (e a) (e b) rfl rfl rfl rfl
      rw [mapHom_rfl, mapHom_rfl] at hh
      exact hh
  infer_instance

omit [IsFiltered J] [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}] in
instance enrichedWeakEquivalencesAlong_stableUnderComposition :
    (enrichedWeakEquivalencesAlong L).IsStableUnderComposition where
  comp_mem f g hf hg := by
    refine ⟨fun a b ↦ ?_, ⟨fun z ↦ ?_⟩⟩
    · have := hf.1 a b
      have := hg.1 (f.obj a) (f.obj b)
      change WeakEquivalence (f.map a b ≫ g.map (f.obj a) (f.obj b))
      infer_instance
    · obtain ⟨y, ⟨e⟩⟩ := hg.2.mem_essImage z
      obtain ⟨x, ⟨i⟩⟩ := hf.2.mem_essImage y
      exact ⟨x, ⟨(forgetAlong L g).mapIso i ≪≫ e⟩⟩

omit [IsFiltered J] [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}] in
instance enrichedWeakEquivalencesAlong_respectsIso : (enrichedWeakEquivalencesAlong L).RespectsIso :=
  respectsIso_of_isStableUnderComposition (enrichedWeakEquivalencesAlong_containsIsomorphisms L)

set_option backward.isDefEq.respectTransparency false in
/-- Stability applies to any colimit cocones and their given comparison morphism. -/
theorem enrichedWeakEquivalencesAlong_colimitComparison (hη : ∀ j, enrichedWeakEquivalencesAlong L (η.app j))
    {S : Cocone F} {T : Cocone G} (hS : IsColimit S) (hT : IsColimit T)
    (f : S.pt ⟶ T.pt) (hf : ∀ j, S.ι.app j ≫ f = η.app j ≫ T.ι.app j) :
    enrichedWeakEquivalencesAlong L f := by
  let i := (enrichedIsColimit F).coconePointUniqueUpToIso hS
  let e := (enrichedIsColimit G).coconePointUniqueUpToIso hT
  have hi : IsIso i.hom := i.isIso_hom
  have he : IsIso e.hom := e.isIso_hom
  have h : i.hom ≫ f = filteredComparison η ≫ e.hom := by
    apply (enrichedIsColimit F).hom_ext
    intro j
    have hi' : stageLeg F j ≫ i.hom = S.ι.app j :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (enrichedIsColimit F) hS j
    have he' : stageLeg G j ≫ e.hom = T.ι.app j :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (enrichedIsColimit G) hT j
    change stageLeg F j ≫ (i.hom ≫ f) = stageLeg F j ≫ (filteredComparison η ≫ e.hom)
    rw [← Category.assoc, hi', hf, ← Category.assoc, filteredComparison_fac,
      Category.assoc, he']
  exact (cancel_left_of_respectsIso (enrichedWeakEquivalencesAlong L) _ _).mp
    (h.symm ▸ RespectsIso.postcomp _ _ _ (filteredComparison_weakEquivalenceAlong η L hη))

instance enrichedWeakEquivalencesAlong_stableUnderFilteredColimits :
    (enrichedWeakEquivalencesAlong L).IsStableUnderFilteredColimits.{w,w} where
  isStableUnderColimitsOfShape _ _ _ :=
    ⟨fun _ _ _ _ hS hT η hη f hf ↦ enrichedWeakEquivalencesAlong_colimitComparison η L hη hS hT f hf⟩

end AlongLocalization

variable [(weakEquivalences V).IsMonoidal]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]

abbrev forgetHo {C D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) :=
  forgetAlong (homotopyBase V) f

omit [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}] in
theorem filteredComparison_essSurj (hη : ∀ j, (forgetHo (η.app j)).EssSurj) :
    (forgetHo (filteredComparison η)).EssSurj :=
  filteredComparison_essSurjAlong η (homotopyBase V) hη

theorem filteredComparison_weakEquivalence (hη : ∀ j, enrichedWeakEquivalences V (η.app j)) :
    enrichedWeakEquivalences V (filteredComparison η) :=
  filteredComparison_weakEquivalenceAlong η (homotopyBase V) hη

omit [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}] in
theorem enrichedWeakEquivalences_containsIsomorphisms :
    isomorphisms (EnrichedCat.{w,u,w} V) ≤ enrichedWeakEquivalences V :=
  enrichedWeakEquivalencesAlong_containsIsomorphisms (homotopyBase V)

instance enrichedWeakEquivalences_stableUnderComposition :
    (enrichedWeakEquivalences.{w,w,u} V).IsStableUnderComposition :=
  enrichedWeakEquivalencesAlong_stableUnderComposition (homotopyBase V)

instance enrichedWeakEquivalences_respectsIso : (enrichedWeakEquivalences.{w,w,u} V).RespectsIso :=
  enrichedWeakEquivalencesAlong_respectsIso (homotopyBase V)

theorem enrichedWeakEquivalences_colimitComparison (hη : ∀ j, enrichedWeakEquivalences V (η.app j))
    {S : Cocone F} {T : Cocone G} (hS : IsColimit S) (hT : IsColimit T)
    (f : S.pt ⟶ T.pt) (hf : ∀ j, S.ι.app j ≫ f = η.app j ≫ T.ι.app j) :
    enrichedWeakEquivalences V f :=
  enrichedWeakEquivalencesAlong_colimitComparison η (homotopyBase V) hη hS hT f hf

instance enrichedWeakEquivalences_stableUnderFilteredColimits :
    (enrichedWeakEquivalences.{w,w,u} V).IsStableUnderFilteredColimits.{w,w} :=
  enrichedWeakEquivalencesAlong_stableUnderFilteredColimits (homotopyBase V)

end

end HigherToposTheory.EnrichedModel
