import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassCatalog

/-! The actual refined marks cover counted incidences and lie in their literal cores. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

noncomputable section

set_option maxHeartbeats 1000000

theorem refined_native_coordinates (c y u : Base) {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) :
    nativeCoreCoordinates (c + (4 * r) • y) (r * t) u =
      t⁻¹ • (nativeCoreCoordinates c r u - y) := by
  apply PiLp.ext
  intro k
  simp only [nativeCoreCoordinates, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
    smul_eq_mul]
  field_simp
  <;> ring

theorem refinedMark_core_mem {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {N L α : ℝ}
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : Fin W → ℝ)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (b : OriginalPair (a := a) (Nk := N) (L := L) (α := α)) (i : RefinedMark r t)
    (z : Incidence) (hz : z ∈ refinedMarks hframe hκ B r t b i) :
    quarterNativePoint p b.1 (hframe b.1) hκ (refinedCoreCenter r t i) (r * t) z ∈
      closedBall (0 : Base) 1 := by
  have hnear := norm_sub_gridCenter_le ht
    (quarterNativePoint p b.1 (hframe b.1) hκ (gridCenter r i.1.1.val) r z)
  rw [hz.2] at hnear
  rw [mem_closedBall, dist_zero_right]
  change ‖nativeCoreCoordinates (refinedCoreCenter r t i) (r * t)
    (unitBasePoint p b.1 (hframe b.1) hκ z)‖ ≤ 1
  rw [refinedCoreCenter, refined_native_coordinates _ _ _ hr.ne' ht.ne',
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  change t⁻¹ * ‖quarterNativePoint p b.1 (hframe b.1) hκ
    (gridCenter r i.1.1.val) r z - gridCenter t i.2.val‖ ≤ 1
  calc _ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hnear (by positivity)
       _ = 1 := inv_mul_cancel₀ ht.ne'

theorem exists_refinedMark_mem {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {N L α : ℝ}
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : Fin W → ℝ)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (b : OriginalPair (a := a) (Nk := N) (L := L) (α := α))
    (z : Incidence) (hz : ‖unitBasePoint p b.1 (hframe b.1) hκ z‖ ≤ 2) :
    ∃ i : RefinedMark r t, z ∈ refinedMarks hframe hκ B r t b i := by
  obtain ⟨i,hi⟩ := mem_coreSignMarks_self hframe hκ B hr b z hz
  have hnear := norm_sub_gridCenter_le hr (unitBasePoint p b.1 (hframe b.1) hκ z)
  rw [hi.1] at hnear
  have hquarter : ‖quarterNativePoint p b.1 (hframe b.1) hκ
      (gridCenter r i.1.val) r z‖ ≤ 1 / 4 := nativeCoreCoordinates_norm _ _ hr hnear
  let j := gridLabel t (quarterNativePoint p b.1 (hframe b.1) hκ (gridCenter r i.1.val) r z)
  have hj : j ∈ gridBox t (1 / 4) := gridLabel_mem_gridBox ht hquarter
  exact ⟨(i,⟨j,hj⟩),hi,rfl⟩

theorem exists_counted_refinedMark {d : ProblemData} {k m Mp Dp : ℕ}
    {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {α : ℝ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (z : Incidence) (hz : z ∈ p.counted b.1) :
    ∃ i : RefinedMark r t, z ∈ refinedMarks (fun b => (hp.chart b).1)
      (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r t b i := by
  have hnorm : ‖unitBasePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) z‖ ≤ 2 :=
    norm_toLp_unit_le_two _ (original_counted_unit_base_mem hp b.1 z hz)
  exact exists_refinedMark_mem (fun b => (hp.chart b).1)
    (zero_lt_one.trans_le hp.one_le_slack) (d.B k) hr ht b z hnorm

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
