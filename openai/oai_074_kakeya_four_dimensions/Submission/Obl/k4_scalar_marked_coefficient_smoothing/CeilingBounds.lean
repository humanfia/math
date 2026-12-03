import Submission.Obl.k4_scalar_marked_coefficient_smoothing.Interface

namespace Submission.Obl.k4_scalar_marked_coefficient_smoothing

/-- The pure observation neighborhood has at most a fixed quadratic number of cells. -/
theorem pure_neighbor_count_le {K : ℝ} (hK : 1 ≤ K) :
    ((3 * ((2 * (⌈K⌉₊ + 5) + 1) * (2 * (3 * ⌈K⌉₊ + 9) + 1)) : ℕ) : ℝ) ≤
      1395 * K ^ 2 := by
  have hceil : (⌈K⌉₊ : ℝ) ≤ K + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hfirst : 2 * ((⌈K⌉₊ : ℝ) + 5) + 1 ≤ 15 * K := by linarith
  have hsecond : 2 * (3 * (⌈K⌉₊ : ℝ) + 9) + 1 ≤ 31 * K := by linarith
  have hprod := mul_le_mul hfirst hsecond (by positivity)
    (by linarith : 0 ≤ 15 * K)
  push_cast
  nlinarith

/-- Adding the coarse noisy slope bin costs only five extra neighbors. -/
theorem angular_neighbor_count_le {K : ℝ} (hK : 1 ≤ K) :
    ((3 * ((2 * (⌈K⌉₊ + 5) + 1) *
      ((2 * (3 * ⌈K⌉₊ + 9) + 1) * (2 * 2 + 1))) : ℕ) : ℝ) ≤ 6975 * K ^ 2 := by
  have h := pure_neighbor_count_le hK
  push_cast at h ⊢
  nlinarith

/-- The mesh factors cancel to a fixed polynomial loss in the original coefficient bound. -/
theorem density_mesh_loss_le {K L σ J D : ℝ} (hK : 1 ≤ K) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hJ : J * σ ≤ 2) (hD : 0 ≤ D) (hDupper : D ≤ 6975 * K ^ 2) :
    σ⁻¹ * (J * L * D * (K * σ ^ 2)) ≤ 13950 * L * K ^ 3 := by
  have hcancel : σ⁻¹ * (J * L * D * (K * σ ^ 2)) = (J * σ) * L * D * K := by
    field_simp
    <;> ring
  rw [hcancel]
  calc
    _ ≤ 2 * L * D * K := by gcongr
    _ ≤ 2 * L * (6975 * K ^ 2) * K := by gcongr
    _ = _ := by ring

end Submission.Obl.k4_scalar_marked_coefficient_smoothing
