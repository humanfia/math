import Submission.Obl.k4_profile_adapted_degree_reduction.DeepCellLocalization
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CurrentCellSupport
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeOriginalFrames

/-!
# Localization in the accepted original coarse cells (x1100)

`exists_frame_cell_chart_source_mass` stated with the accepted o290 cells
`originalCoarseCellEvent p parent D code K`, in the original plank frame of the chart's parent
(`exists_original_cell_source_mass`). The frame coordinates are literally
`(originalPlankFrame p parent).obsBase (basePoint z)`, and the velocity bound of the cell holds
almost everywhere on the source, so the cell events lose no mass.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

noncomputable section

theorem frameCoord_originalPlankFrame {W : ℕ} (p : OriginalPath W) (parent : Fin p.C)
    (z : Ev) (i : Fin 3) :
    frameCoord (originalClockStart p parent) (originalClockLength p parent)
        (p.center parent) (p.velocity parent) ((4 * p.κ) • p.frame parent) z i =
      (originalPlankFrame p parent).obsBase (basePoint z) i := by
  fin_cases i <;> rfl

/-- **The heavy chart source fills one accepted original coarse cell.** -/
theorem exists_original_cell_source_mass {W : ℕ} (p : OriginalPath W) (parent : Fin p.C)
    (μ : Measure Ev) (S : Set Ev) (hdet : ((4 * p.κ) • p.frame parent).det ≠ 0)
    {c₂ u₂ : P2} {Q₂ : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q₂.det ≠ 0)
    {R ε K : ℝ} (hR : 0 ≤ R) (D : ℕ) (hD : 0 < D) (hεD : 1 / (D : ℝ) ≤ ε)
    (hεM : ∀ k : Fin 2, (|(chartFrameM Q₂ ((4 * p.κ) • p.frame parent)) k 0| +
      |(chartFrameM Q₂ ((4 * p.κ) • p.frame parent)) k 1| +
      |chartFrameW (originalClockLength p parent) Q₂ (p.velocity parent) u₂ k|) / D ≤ ε)
    (hS : ∀ z ∈ S, z.1 ∈ p.assigned parent ∧
      z.2 ∈ Icc (originalClockStart p parent)
        (originalClockStart p parent + originalClockLength p parent) ∧
      ‖Matrix.toEuclideanLin Q₂⁻¹ (y z.1 z.2 - c₂ - z.2 • u₂)‖ ≤ R)
    (hvel : ∀ᵐ z ∂μ, z ∈ S → ‖planarVelocity z.1‖ ≤ K)
    (hSpos : μ S ≠ 0) :
    ∃ code : Fin 3 → ℤ,
      μ S * ENNReal.ofReal (|((4 * p.κ) • p.frame parent).det| / (|Q₂.det| * (D : ℝ) ^ 3)) ≤
        ENNReal.ofReal ((1 + 2 * ε) * (2 * R + 2 * ε) ^ 2) *
          μ (S ∩ originalCoarseCellEvent p parent D code K) := by
  have hq : 0 < originalClockLength p parent := originalClockLength_pos p parent
  obtain ⟨code, hcode⟩ := exists_frame_cell_chart_source_mass μ S id hq hdet hQ hR
    (by exact_mod_cast hD) hεD hεM (fun z hz => (hS z hz).2) hSpos
  refine ⟨code, hcode.trans (mul_le_mul' le_rfl ?_)⟩
  -- the frame cell and the accepted coarse cell agree on the source, up to the velocity null set
  have hnull : μ {z | z ∈ S ∧ ¬ ‖planarVelocity z.1‖ ≤ K} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hvel] with z hz
    intro h
    exact h.2 (hz h.1)
  calc μ (S ∩ (fun z => frameCoord (originalClockStart p parent) (originalClockLength p parent)
        (p.center parent) (p.velocity parent) ((4 * p.κ) • p.frame parent) (id z)) ⁻¹'
          gridCell (D : ℝ) code)
      ≤ μ ((S ∩ originalCoarseCellEvent p parent D code K) ∪
          {z | z ∈ S ∧ ¬ ‖planarVelocity z.1‖ ≤ K}) := by
        apply measure_mono
        intro z hz
        by_cases hv : ‖planarVelocity z.1‖ ≤ K
        · left
          refine ⟨hz.1, (hS z hz.1).1, hv, fun i => ?_⟩
          have h : ⌊(D : ℝ) * frameCoord (originalClockStart p parent)
              (originalClockLength p parent) (p.center parent) (p.velocity parent)
              ((4 * p.κ) • p.frame parent) z i⌋ = code i := hz.2 i
          rwa [frameCoord_originalPlankFrame] at h
        · right
          exact ⟨hz.1, hv⟩
    _ ≤ μ (S ∩ originalCoarseCellEvent p parent D code K) +
          μ {z | z ∈ S ∧ ¬ ‖planarVelocity z.1‖ ≤ K} := measure_union_le _ _
    _ = μ (S ∩ originalCoarseCellEvent p parent D code K) := by rw [hnull, add_zero]

end

end Submission.Obl.k4_profile_adapted_degree_reduction
