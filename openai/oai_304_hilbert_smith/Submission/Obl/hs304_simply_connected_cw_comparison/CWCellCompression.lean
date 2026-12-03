import Submission.Obl.hs304_simply_connected_cw_comparison.CellCompression
import Submission.Obl.hs304_finite_cw_no_edges_loops.CellChart
import Submission.Obl.hs304_finite_cw_no_edges_loops.AttachmentCover

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Metric Set Topology
open Submission.Obl.hs304_finite_cw_no_edges_loops

namespace Submission.Obl.hs304_simply_connected_cw_comparison

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

theorem topCell_openEmbedding (C : Set Y) [CWComplex C]
    (a : Σ n, RelCWComplex.cell C n)
    (htop : ∀ b : Σ n, RelCWComplex.cell C n, b.1 ≤ a.1) :
    IsOpenEmbedding (fun v : ball (0 : Fin a.1 → ℝ) 1 ↦ cellChart C a.1 a.2 v.val) := by
  let E := deleteTopCell C a htop
  let A : Set C := Subtype.val ⁻¹' (E : Set Y)
  let Φ := cellChart C a.1 a.2
  let ψ : C → (Fin a.1 → ℝ) :=
    fun z ↦ (Topology.CWComplex.map (C := C) a.1 a.2).symm z.val
  have he : IsEmbedding (fun v : ball (0 : Fin a.1 → ℝ) 1 ↦ Φ v.val) :=
    IsEmbedding.subtypeVal.comp
      (chartHomeomorph Φ ψ (ball 0 1) Φ.continuous.continuousOn
        (cellChart_continuousOn_symm C a.1 a.2) (cellChart_leftInverse C a.1 a.2)).isEmbedding
  have hR : range (fun v : ball (0 : Fin a.1 → ℝ) 1 ↦ Φ v.val) =
      Subtype.val ⁻¹' CWComplex.openCell (C := C) a.1 a.2 := by
    rw [← cellChart_image_ball C a.1 a.2]
    ext z
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v.val, v.property, hv⟩
    · rintro ⟨v, hv, hvz⟩
      exact ⟨⟨v, hv⟩, hvz⟩
  have hRA : range (fun v : ball (0 : Fin a.1 → ℝ) 1 ↦ Φ v.val) = Aᶜ := by
    rw [hR]
    ext z
    change z.val ∈ CWComplex.openCell (C := C) a.1 a.2 ↔
      ¬(z.val ∈ C ∧ z.val ∉ CWComplex.openCell (C := C) a.1 a.2)
    simp only [z.property, true_and, not_not]
  refine ⟨he, ?_⟩
  rw [hRA]
  exact (E.closed.preimage continuous_subtype_val).isOpen_compl

/-- Delete a maximal cell from a finite-dimensional disk map, fixing every
point which was already in the remaining subcomplex. -/
theorem topCell_compression (k : ℕ) (C : Set Y) [CWComplex C]
    (a : Σ n, RelCWComplex.cell C n)
    (htop : ∀ b : Σ n, RelCWComplex.cell C n, b.1 ≤ a.1)
    (happrox : ∀ f : C(closedBall (0 : Fin k → ℝ) 1, Fin a.1 → ℝ),
      ∃ h : C(closedBall (0 : Fin k → ℝ) 1, Fin a.1 → ℝ),
        (∀ x, dist (h x) (f x) < 1 / 8) ∧ ∀ x, h x ≠ 0)
    (g : C(closedBall (0 : Fin k → ℝ) 1, C)) :
    ∃ g' : C(closedBall (0 : Fin k → ℝ) 1, C),
      (∀ x, (g' x).val ∈ (deleteTopCell C a htop : Set Y)) ∧
      Nonempty (g.HomotopyRel g'
        {x | (g x).val ∈ (deleteTopCell C a htop : Set Y)}) := by
  let E := deleteTopCell C a htop
  let A : Set C := Subtype.val ⁻¹' (E : Set Y)
  let Φ := cellChart C a.1 a.2
  have hA : IsClosed A := E.closed.preimage continuous_subtype_val
  have hb : Φ '' sphere 0 1 ⊆ A := by
    intro z hz
    rw [cellChart_image_sphere] at hz
    exact topCell_frontier_subset_delete C a htop hz
  have hd : Disjoint (Φ '' ball 0 1) A := by
    rw [cellChart_image_ball]
    exact disjoint_left.mpr (fun z hz hzA ↦ hzA.2 hz)
  have hc (x : closedBall (0 : Fin k → ℝ) 1) : g x ∈ A ∪ Φ '' closedBall 0 1 := by
    have hz : (g x).val ∈ (E : Set Y) ∪ CWComplex.closedCell (C := C) a.1 a.2 := by
      rw [delete_union_closedCell]
      exact (g x).property
    rcases hz with hz | hz
    · exact Or.inl hz
    · right
      rw [cellChart_image_closedBall]
      exact hz
  exact cell_attachment_compression k a.1 Φ A hA (topCell_openEmbedding C a htop)
    hb hd happrox g hc

theorem subcomplex_mem_skeletonLT_iff (C : Set Y) [CWComplex C]
    (E : CWComplex.Subcomplex C) (k : ℕ) {x : Y} (hx : x ∈ (E : Set Y)) :
    x ∈ (CWComplex.skeletonLT (E : Set Y) k : Set Y) ↔
      x ∈ (CWComplex.skeletonLT C k : Set Y) := by
  simp only [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    exact ⟨m, hm, j.val, hj⟩
  · rintro ⟨m, hm, j, hj⟩
    have hmem : j ∈ E.I m := by
      by_contra hnot
      exact (E.disjoint_openCell_subcomplex_of_not_mem hnot).notMem_of_mem_left hj hx
    exact ⟨m, hm, ⟨j, hmem⟩, hj⟩

end Submission.Obl.hs304_simply_connected_cw_comparison
