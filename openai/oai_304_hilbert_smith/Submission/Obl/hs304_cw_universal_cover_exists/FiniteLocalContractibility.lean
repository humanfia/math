import Submission.Obl.hs304_cw_universal_cover_exists.AttachmentNeighborhood
import Submission.Obl.hs304_finite_cw_no_edges_loops.CellChart

/-! # Local contractibility of finite Hausdorff classical CW complexes -/

open Set Topology Metric

namespace Submission.Obl.hs304_cw_universal_cover_exists

open Submission.Obl.hs304_finite_cw_no_edges_loops

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- The induction step obtained by deleting one cell of maximal dimension. -/
theorem cw_locallyContractible_topCell_step (C : Set Y) [Topology.CWComplex C]
    (a : Σ n, Topology.CWComplex.cell C n)
    (htop : ∀ b : Σ n, Topology.CWComplex.cell C n, b.1 ≤ a.1)
    (hLC : LocallyContractibleSpace (deleteTopCell C a htop : Set Y)) :
    LocallyContractibleSpace C := by
  let D := deleteTopCell C a htop
  let A : Set C := Subtype.val ⁻¹' (D : Set Y)
  let Φ := cellChart C a.1 a.2
  let ψ : C → (Fin a.1 → ℝ) :=
    fun z => (Topology.CWComplex.map (C := C) a.1 a.2).symm z.val
  have hA : IsClosed A := D.closed.preimage continuous_subtype_val
  have hAsub : (D : Set Y) ⊆ range (Subtype.val : C → Y) := by
    simpa using D.subset_complex
  have hLCA : LocallyContractibleSpace A :=
    locallyContractible_of_homeomorph
      (IsEmbedding.subtypeVal.homeomorphOfSubsetRange hAsub).symm hLC
  have hboundary : Φ '' sphere 0 1 ⊆ A := by
    intro z hz
    rw [cellChart_image_sphere] at hz
    exact topCell_frontier_subset_delete C a htop hz
  have hdisj : Disjoint (Φ '' ball 0 1) A := by
    rw [cellChart_image_ball]
    exact disjoint_left.mpr (fun z hz hza => hza.2 hz)
  have hcover : A ∪ Φ '' closedBall 0 1 = univ := by
    apply eq_univ_of_forall
    intro z
    have hz : z.val ∈ (D : Set Y) ∪
        Topology.CWComplex.closedCell (C := C) a.1 a.2 := by
      rw [delete_union_closedCell]
      exact z.property
    rcases hz with ha | hc
    · exact Or.inl ha
    · exact Or.inr ((cellChart_image_closedBall C a.1 a.2) ▸ hc)
  exact locallyContractible_of_attachment Φ ψ A Φ.continuous.continuousOn hA
    (cellChart_injOn C a.1 a.2) hboundary hdisj hcover
    (cellChart_continuousOn_symm C a.1 a.2) (cellChart_leftInverse C a.1 a.2) hLCA

/-- Finite Hausdorff classical CW complexes are locally contractible. -/
theorem finite_cw_locallyContractible (C : Set Y) [Topology.CWComplex C]
    [Topology.CWComplex.Finite C] : LocallyContractibleSpace C := by
  classical
  suffices ∀ (N : ℕ) (D : Set Y) [Topology.CWComplex D] [Topology.CWComplex.Finite D],
      Nat.card (Σ n, Topology.CWComplex.cell D n) = N → LocallyContractibleSpace D from
    this _ C rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro D instCW instFin hcard
    have := Topology.CWComplex.finite_cells_of_finite (C := D)
    by_cases hcells : Nonempty (Σ n, Topology.CWComplex.cell D n)
    · let : Nonempty (Σ n, Topology.CWComplex.cell D n) := hcells
      obtain ⟨a, htop⟩ := Finite.exists_max
        (fun a : Σ n, Topology.CWComplex.cell D n => a.1)
      apply cw_locallyContractible_topCell_step D a htop
      exact ih (Nat.card (Σ n, Topology.CWComplex.cell (deleteTopCell D a htop : Set Y) n))
        (by simpa only [hcard] using deleteTopCell_card_lt D a htop)
        (deleteTopCell D a htop : Set Y) rfl
    · intro x
      have hx : x.val ∈ ⋃ (n : ℕ) (j : Topology.CWComplex.cell D n),
          Topology.CWComplex.openCell (C := D) n j :=
        (Set.ext_iff.mp (Topology.CWComplex.iUnion_openCell_eq_complex (C := D)) x.val).mpr
          x.property
      obtain ⟨n, j, -⟩ := mem_iUnion.mp hx |>.imp fun _ h => mem_iUnion.mp h
      exact False.elim (hcells ⟨⟨n, j⟩⟩)

end Submission.Obl.hs304_cw_universal_cover_exists
