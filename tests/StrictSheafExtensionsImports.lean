module

import HigherToposTheory.Chapter7.StrictSheafExtensions

/-!
A `module` import of `HigherToposTheory.Chapter7.StrictSheafExtensions` exposes the simplicial sets
of fillers, the presheaf of local fillers and the extension theorems.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial MonoidalCategory

universe u

example : List Lean.Name :=
  [``exists_local_extension, ``exists_coveringNerve_hom, ``fillerFamilyEquiv,
    ``exists_fillerSpace_extension, ``rlp_monomorphisms_terminalFrom_fillerSpace,
    ``isLocallyConnective_localFillers, ``localFillersFamily_boundary,
    ``exists_extension_of_weakEquivalence, ``IsLocalAtCoveringSieve.exists_extension,
    ``exists_extension_of_isLocallyConnective, ``exists_extension_of_hasLocalBoundaryFillers,
    ``rlp_monomorphisms_terminalFrom_of_hasLocalBoundaryFillers, ``hasLocalBoundaryFillers_top_iff,
    ``rlp_monomorphisms_terminalFrom_of_isLocallyConnective]

-- The space of composites of a pair of edges is a space of fillers.
example {C : SSet.{u}} (p : (horn.{u} 2 1).toSSet ⟶ C) :
    compositionFillerSpace p = fillerSpace (horn.{u} 2 1) p := rfl

-- Local fillers of a triangle boundary: the value at `V ≤ U` is the space of fillers over `V`.
example {X : Type u} [TopologicalSpace X] (G : (Opens X)ᵒᵖ ⥤ SSet.{u}) {U V : Opens X} (h : V ≤ U)
    (g : (∂Δ[2] : SSet.{u}) ⟶ G.obj (op U)) :
    (localFillers G g).obj (op ⟨V, h⟩) =
      fillerSpace (SSet.boundary.{u} 2) (g ≫ G.map (homOfLE h).op) := localFillers_obj G g _

-- A square in the sections over `U` can be filled if its boundary is given.
example {X : Type u} [TopologicalSpace X] {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}
    (hG : ∀ V, (G.obj V).KanComplex) (hs : IsSimplicialPresheafSheaf (openCoverCoverage id) G)
    (hloc : ∀ n, IsLocallyConnective id G n) {U : Opens X} [NormalSpace U] [ParacompactSpace U]
    (hU : HasCoveringDimLE U 1)
    (g : ((SSet.boundary.{u} 1).unionProd (SSet.boundary.{u} 1) : SSet.{u}) ⟶ G.obj (op U)) :
    ∃ h : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ G.obj (op U), Subcomplex.ι _ ≫ h = g :=
  exists_extension_of_isLocallyConnective hG hs hloc hU _ g
