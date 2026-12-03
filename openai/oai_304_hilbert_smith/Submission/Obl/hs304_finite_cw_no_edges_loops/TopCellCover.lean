import Submission.Obl.hs304_finite_cw_no_edges_loops.AttachmentCover
import Submission.Obl.hs304_finite_cw_no_edges_loops.CellChart
import Submission.Obl.hs304_finite_cw_no_edges_loops.CellDeletion

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

noncomputable section

open Set Metric
open scoped ContinuousMap

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable (C : Set Y) [Topology.CWComplex C]

/-- The open-cell cover for adding a maximal cell of dimension at least two. -/
theorem topCell_cover (a : Σ n, Topology.CWComplex.cell C n)
    (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1) (ha : 2 ≤ a.1) :
    ∃ U V : Set C, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      (SimplyConnectedSpace ↥(C \ Topology.CWComplex.openCell (C := C) a.1 a.2) →
        SimplyConnectedSpace U) ∧
      ContractibleSpace V ∧ PathConnectedSpace (U ∩ V : Set C) := by
  let D := deleteTopCell C a htop
  let A : Set C := Subtype.val ⁻¹' (D : Set Y)
  let Φ := cellChart C a.1 a.2
  let ψ : C → (Fin a.1 → ℝ) :=
    fun z => (Topology.CWComplex.map (C := C) a.1 a.2).symm (z : Y)
  have hA : IsClosed A := D.closed.preimage continuous_subtype_val
  have hboundary : Φ '' sphere 0 1 ⊆ A := by
    intro z hz
    rw [cellChart_image_sphere] at hz
    exact topCell_frontier_subset_delete C a htop hz
  have hdisj : Disjoint (Φ '' ball 0 1) A := by
    rw [cellChart_image_ball]
    exact disjoint_left.mpr (fun z hz hA => hA.2 hz)
  have hcover : A ∪ Φ '' closedBall 0 1 = univ := by
    ext z
    constructor
    · intro _; trivial
    · intro _
      have hz : (z : Y) ∈ (D : Set Y) ∪ Topology.CWComplex.closedCell (C := C) a.1 a.2 := by
        rw [delete_union_closedCell]
        exact z.2
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr ((cellChart_image_closedBall C a.1 a.2) ▸ hz)
  have hdim : 1 < Module.rank ℝ (Fin a.1 → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast (Nat.lt_of_succ_le ha)
  obtain ⟨U, V, hU, hV, hUV, ⟨eU⟩, hVc, hInt⟩ :=
    attachment_cover Φ ψ A hdim Φ.continuous.continuousOn
      (cellChart_continuousOn_symm C a.1 a.2) (cellChart_leftInverse C a.1 a.2)
      hA (cellChart_injOn C a.1 a.2) hboundary hdisj hcover
  let eA : A ≃ₜ (D : Set Y) :=
    { toFun z := ⟨z.1.1, z.2⟩
      invFun z := ⟨⟨z.1, D.subset_complex z.2⟩, z.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨U, V, hU, hV, hUV, ?_, hVc, hInt⟩
  intro hD
  haveI : SimplyConnectedSpace (D : Set Y) := hD
  exact (eU.trans eA.toHomotopyEquiv).simplyConnectedSpace

end

end Submission.Obl.hs304_finite_cw_no_edges_loops
