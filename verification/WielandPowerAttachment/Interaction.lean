import HigherToposTheory.Chapter7.WielandAttachmentCW
import HigherToposTheory.Chapter7.WielandAttachmentCollar
import HigherToposTheory.Chapter7.WielandPowerAttachment
import LeanFormalizations.Topology.TwoSphereSimplyConnected
import Mathlib.Analysis.Convex.Contractible

open HigherToposTheory HigherToposTheory.SphereAttachment Topology Metric Set

example (k : ℕ) :
    SimplyConnectedSpace (WielandPowerAttachment.space k) ∧
      ∃ c : CWComplex (univ : Set (WielandPowerAttachment.space k)),
        (letI := c; CWComplex.Finite (univ : Set (WielandPowerAttachment.space k))) ∧
          ∀ n, Nonempty (c.cell n) ↔ n = 0 ∨ n = 2 ∨ n = 3 := by
  let d := SpherePower.powerMap WielandPowerAttachment.pole k
  refine ⟨?_, SphereAttachmentCW.structureOn d, SphereAttachmentCW.finite_structureOn d,
    SphereAttachmentCW.cell_nonempty_iff d⟩
  change SimplyConnectedSpace (SphereAttachment.space d)
  let : SimplyConnectedSpace Sphere := TwoSphere.simplyConnectedSpace_sphere
  let : ContractibleSpace Interior := (convex_ball (0 : Ambient) 1).contractibleSpace ⟨0, by simp⟩
  apply SimplyConnectedSpace.of_isOpen_union (isOpen_collar d) (isOpen_openCell_range d)
    (collar_union_openCell d) (collarEquiv d).simplyConnectedSpace _ (isPathConnected_overlap d)
  exact (isOpenEmbedding_openCell d).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
