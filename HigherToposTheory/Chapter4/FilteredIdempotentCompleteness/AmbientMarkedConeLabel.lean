module

public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory
  MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {B : SmallSimplicialCategory.{u+1}}
variable (F : MarkedSimplicialPresheafDiagram B)
variable (a : B → ambientOppositeQuasicategories.{u})
variable (e : ∀ x, F.value x ≅ ambientMarkedValue (a x))

def markedLabelHom (x y : B) :
    (x ⟶[SSet.{u+1}] y) ⟶ (a x ⟶[SSet.{u+1}] a y) :=
  (MarkedSSet.sharpMapEquiv _ _ _).symm
    (MarkedSSet.sharp.obj (x ⟶[SSet.{u+1}] y) ◁ (e y).inv ≫ F.action x y ≫ (e x).hom)

set_option backward.isDefEq.respectTransparency false in
private theorem markedLabelHom_eval (x y : B) :
    markedLabelHom F a e x y ▷ (ambientMarkedValue (a y)).obj ≫ eval (a x) (a y) =
      (x ⟶[SSet.{u+1}] y) ◁ (e y).inv.hom ≫ F.diagram.presheaf.action x y ≫ (e x).hom.hom := by
  rw [eval_eq, braiding_naturality_left_assoc, ← uncurry_natural_left]
  let g := MarkedSSet.sharp.obj (x ⟶[SSet.{u+1}] y) ◁ (e y).inv ≫ F.action x y ≫ (e x).hom
  have h : markedLabelHom F a e x y ≫ J (a x) (a y) =
      curry ((β_ (ambientMarkedValue (a y)).obj (x ⟶[SSet.{u+1}] y)).hom ≫ g.hom) := rfl
  rw [h, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
    Category.id_comp]
  rfl

open SimplicialPresheafDiagram in
set_option backward.isDefEq.respectTransparency false in
/-- A marked presheaf with chosen representatives in the ambient small
naturally marked quasicategories yields its coherent label. The label
evaluates by the given presheaf action. -/
@[expose] def ambientLabelOfMarkedPresheaf :
    B ⟶ ambientOppositeQuasicategories.{u} where
  obj := a
  map := markedLabelHom F a e
  map_id x := by
    apply eval_faithful
    rw [comp_whiskerRight, Category.assoc, markedLabelHom_eval]
    apply (cancel_epi (λ_ (ambientMarkedValue (a x)).obj).inv).1
    rw [eval_id]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    change (e x).hom.hom.app n (act F.diagram.presheaf (lid x n) ((e x).inv.hom.app n v)) = v
    rw [act_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg MarkedSSet.Hom.hom (e x).inv_hom_id) n) v
  map_comp x y z := by
    apply eval_faithful
    apply (cancel_epi (α_ (x ⟶[SSet.{u+1}] y) (y ⟶[SSet.{u+1}] z) (ambientMarkedValue (a z)).obj).inv).1
    simp only [comp_whiskerRight, Category.assoc, markedLabelHom_eval]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g, v⟩
    let f' := (markedLabelHom F a e x y).app n f
    let g' := (markedLabelHom F a e y z).app n g
    let input : ((a x ⟶[SSet.{u+1}] a y) ⊗ ((a y ⟶[SSet.{u+1}] a z) ⊗
      (ambientMarkedValue (a z)).obj)).obj n := (f', (g', v))
    have h₀ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (eval_comp (a x) (a y) (a z)) n) input
    have hf (w : (ambientMarkedValue (a y)).obj.obj n) := ConcreteCategory.congr_hom
      (NatTrans.congr_app (markedLabelHom_eval F a e x y) n)
        (show ((x ⟶[SSet.{u+1}] y) ⊗ (ambientMarkedValue (a y)).obj).obj n from (f, w))
    have hg := ConcreteCategory.congr_hom
      (NatTrans.congr_app (markedLabelHom_eval F a e y z) n)
        (show ((y ⟶[SSet.{u+1}] z) ⊗ (ambientMarkedValue (a z)).obj).obj n from (g, v))
    have hi (w : (F.value y).obj.obj n) :
        (e y).inv.hom.app n ((e y).hom.hom.app n w) = w :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg MarkedSSet.Hom.hom (e y).hom_inv_id) n) w
    change (e x).hom.hom.app n (act F.diagram.presheaf (SimplicialPresheafDiagram.comp f g)
      ((e z).inv.hom.app n v)) =
      (eval (a x) (a z)).app n
        ((eComp SSet.{u+1} (a x) (a y) (a z)).app n (f', g'), v)
    change (eval (a x) (a z)).app n
        ((eComp SSet.{u+1} (a x) (a y) (a z)).app n (f', g'), v) =
      (eval (a x) (a y)).app n (f', (eval (a y) (a z)).app n (g', v)) at h₀
    rw [h₀]
    change (eval (a y) (a z)).app n (g', v) = (e y).hom.hom.app n
      (act F.diagram.presheaf g ((e z).inv.hom.app n v)) at hg
    rw [hg]
    have hf' := hf ((e y).hom.hom.app n (act F.diagram.presheaf g ((e z).inv.hom.app n v)))
    change (eval (a x) (a y)).app n
         (f', (e y).hom.hom.app n (act F.diagram.presheaf g ((e z).inv.hom.app n v))) =
      (e x).hom.hom.app n (act F.diagram.presheaf f ((e y).inv.hom.app n
        ((e y).hom.hom.app n (act F.diagram.presheaf g ((e z).inv.hom.app n v))))) at hf'
    rw [hf', hi, act_comp]

/-- The recovered ambient label transposes to the specified marked
action after the supplied identifications of the values. -/
theorem ambientLabelOfMarkedPresheaf_action (x y : B) :
    MarkedSSet.sharpMapEquiv _ _ _ ((ambientLabelOfMarkedPresheaf F a e).map x y) =
      MarkedSSet.sharp.obj (x ⟶[SSet.{u+1}] y) ◁ (e y).inv ≫ F.action x y ≫ (e x).hom :=
  Equiv.apply_symm_apply _ _

end

end HigherToposTheory
