module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.EnrichedProductReflection

example : List Lean.Name := [
  ``Family.singleton,
  ``Family.singletonNonempty,
  ``Family.inclusion,
  ``Products.product,
  ``Products.productNonempty,
  ``Diagram.EPlus,
  ``Diagram.EPlusFunctor,
  ``Diagram.LPlusFunctor,
  ``Diagram.LPlus,
  ``Diagram.L,
  ``Diagram.alpha,
  ``Diagram.beta,
  ``Diagram.unit,
  ``Diagram.unit_app,
  ``Diagram.alpha_from_kan_unit,
  ``Diagram.unitNat,
  ``Diagram.unitNat_app,
  ``Diagram.mappingPrecomp,
  ``Diagram.mappingPrecomp_evaluate,
  ``Diagram.Param.ofDegreewise,
  ``Diagram.LPlusProductIso,
  ``Diagram.mappingReflectionIso,
  ``Diagram.productReflection]


universe u

-- Reflection uses the original mapping object of the Book's enrichment.
example {C : SmallSimplicialCategory.{u}} (F G : SimplicialPresheafDiagram C) :
    Diagram.mapping F G = SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf := rfl
