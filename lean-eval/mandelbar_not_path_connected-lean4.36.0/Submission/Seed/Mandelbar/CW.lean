import Submission.Port.RealIrreducible
import Submission.Seed.Mandelbar.Basic

/-!
# Child C2: `cW ∈ Mandelbar` (disk arithmetic)

For every parameter `c` with `‖c - cW‖ ≤ 1/10000`, the fifth iterate `f_c^5` maps the closed
disk `closedBall 0 (1/100)` into itself (into radius `0.006219`). Hence the critical orbit of
`f_c` is bounded along multiples of `5`, and so bounded: `closedBall cW (1/10000) ⊆ Mandelbar`.
In particular `cW` is an interior point of the tricorn (it lies in the period-5 hyperbolic
component `W`: `f_{cW}^5` contracts a disk around the critical point).

Certificate (rounded centres `a_j` on a `10⁻⁶` grid, see `num/cert_delta.py` in the seed
scratch directory): `‖z - a_j‖ ≤ ρ_j`, `‖a_j‖ ≤ B_j`, `‖f_{cW}(a_j) - a_{j+1}‖ ≤ e_j` give
`‖f_c(z) - a_{j+1}‖ ≤ ρ_j (2 B_j + ρ_j) + e_j + δ`.
-/

open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Seed.Mandelbar

theorem norm_le_of_sq_le {z : ℂ} {B : ℝ} (hB : 0 ≤ B) (h : z.re ^ 2 + z.im ^ 2 ≤ B ^ 2) :
    ‖z‖ ≤ B := by
  have h1 : ‖z‖ ^ 2 ≤ B ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  nlinarith [norm_nonneg z]

/-- One step of disk arithmetic for `f_c(z) = z̄² + c`, with a perturbed parameter. -/
theorem disk_step {c c₀ z a a' : ℂ} {ρ B e δ ρ' : ℝ} (hc : ‖c - c₀‖ ≤ δ)
    (hz : ‖z - a‖ ≤ ρ) (ha : ‖a‖ ≤ B) (he : ‖Tantibar c₀ a - a'‖ ≤ e)
    (hρ : ρ * (2 * B + ρ) + e + δ ≤ ρ') :
    ‖Tantibar c z - a'‖ ≤ ρ' := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  have h1 : ‖z + a‖ ≤ ρ + 2 * B := by
    calc ‖z + a‖ = ‖(z - a) + 2 * a‖ := by congr 1; ring
      _ ≤ ‖z - a‖ + ‖(2 : ℂ) * a‖ := norm_add_le _ _
      _ = ‖z - a‖ + 2 * ‖a‖ := by rw [norm_mul]; norm_num
      _ ≤ ρ + 2 * B := by linarith
  have h2 : ‖Tantibar c z - Tantibar c a‖ ≤ ρ * (2 * B + ρ) := by
    rw [norm_tantibar_sub]
    calc ‖z - a‖ * ‖z + a‖ ≤ ρ * (ρ + 2 * B) := mul_le_mul hz h1 (norm_nonneg _) hρ0
      _ = ρ * (2 * B + ρ) := by ring
  have h3 : Tantibar c a - Tantibar c₀ a = c - c₀ := by
    simp only [Tantibar]; ring
  calc ‖Tantibar c z - a'‖
        = ‖(Tantibar c z - Tantibar c a) + (Tantibar c₀ a - a') + (c - c₀)‖ := by
          congr 1; rw [← h3]; ring
    _ ≤ ‖Tantibar c z - Tantibar c a‖ + ‖Tantibar c₀ a - a'‖ + ‖c - c₀‖ := norm_add₃_le
    _ ≤ ρ * (2 * B + ρ) + e + δ := by gcongr
    _ ≤ ρ' := hρ

/-- Rational side condition `‖f_{cW}(a) - a'‖ ≤ e` in coordinates. -/
theorem norm_tantibar_cW_sub_le {a a' : ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : (a.re ^ 2 - a.im ^ 2 + (-5883 / 5000) - a'.re) ^ 2 +
      (-(2 * a.re * a.im) + 447 / 2500 - a'.im) ^ 2 ≤ e ^ 2) :
    ‖Tantibar cW a - a'‖ ≤ e := by
  apply norm_le_of_sq_le he
  simpa only [Complex.sub_re, Complex.sub_im, tantibar_re, tantibar_im, cW_re, cW_im] using h

/-- For `‖c - cW‖ ≤ 1/10000`, `f_c^5` maps `closedBall 0 (1/100)` into itself. -/
theorem norm_iterate_five_le {c z : ℂ} (hc : ‖c - cW‖ ≤ 1 / 10000) (hz : ‖z‖ ≤ 1 / 100) :
    ‖(Tantibar c)^[5] z‖ ≤ 1 / 100 := by
  have e5 : (Tantibar c)^[5] z =
      Tantibar c (Tantibar c (Tantibar c (Tantibar c (Tantibar c z)))) := rfl
  rw [e5]
  have h0 : ‖z - 0‖ ≤ 1 / 100 := by simpa using hz
  have h1 : ‖Tantibar c z - ⟨-5883 / 5000, 447 / 2500⟩‖ ≤ 1 / 5000 :=
    disk_step (B := 0) (e := 0) hc h0 (by simp)
      (norm_tantibar_cW_sub_le le_rfl (by norm_num)) (by norm_num)
  have h2 : ‖Tantibar c (Tantibar c z) - ⟨87909 / 500000, 9368 / 15625⟩‖ ≤ 289 / 500000 :=
    disk_step (B := 297527 / 250000) (e := 1 / 1000000) hc h1
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  have h3 : ‖Tantibar c (Tantibar c (Tantibar c z)) -
      ⟨-1505151 / 1000000, -4003 / 125000⟩‖ ≤ 103 / 125000 :=
    disk_step (B := 781 / 1250) (e := 1 / 1000000) hc h2
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  have h4 : ‖Tantibar c (Tantibar c (Tantibar c (Tantibar c z))) -
      ⟨543927 / 500000, 41199 / 500000⟩‖ ≤ 2583 / 1000000 :=
    disk_step (B := 376373 / 250000) (e := 1 / 1000000) hc h3
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  have h5 : ‖Tantibar c (Tantibar c (Tantibar c (Tantibar c (Tantibar c z)))) - 0‖ ≤
      6219 / 1000000 :=
    disk_step (B := 1090971 / 1000000) (e := 119 / 250000) hc h4
      (norm_le_of_sq_le (by norm_num) (by norm_num))
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  rw [sub_zero] at h5
  exact h5.trans (by norm_num)

theorem orbit_five_mul_le {c : ℂ} (hc : ‖c - cW‖ ≤ 1 / 10000) (m : ℕ) :
    ‖orbit c (5 * m)‖ ≤ 1 / 100 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have : orbit c (5 * (m + 1)) = (Tantibar c)^[5] (orbit c (5 * m)) := by
        simp only [orbit]
        rw [show 5 * (m + 1) = 5 + 5 * m by ring, Function.iterate_add_apply]
      rw [this]
      exact norm_iterate_five_le hc ih

/-- A closed parameter disk around `cW` lies in the tricorn (`cW` is an interior point). -/
theorem closedBall_cW_subset_mandelbar : Metric.closedBall cW (1 / 10000) ⊆ Mandelbar := by
  intro c hc
  rw [Metric.mem_closedBall, dist_eq_norm] at hc
  exact mem_mandelbar_of_orbit_mul_le (p := 5) (by norm_num)
    fun m => (orbit_five_mul_le hc m).trans (by norm_num)

theorem cW_mem_interior_mandelbar : cW ∈ interior Mandelbar :=
  mem_interior.2 ⟨Metric.ball cW (1 / 10000),
    Metric.ball_subset_closedBall.trans closedBall_cW_subset_mandelbar,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩

/-- **Child C2.** -/
theorem cW_mem_mandelbar : cW ∈ Mandelbar :=
  closedBall_cW_subset_mandelbar (Metric.mem_closedBall_self (by norm_num))

/-- **Child C2, as the split states it**: `cW_mem_mandelbar` with `cW` written out
(`cW_eq_mk`), since a frozen type cannot name `cW`. The child's closer. -/
theorem cW_mk_mem_mandelbar :
    Complex.mk (-5883 / 5000) (447 / 2500) ∈ LeanEval.ComplexAnalysis.Mandelbar :=
  cW_mem_mandelbar

end Submission.Seed.Mandelbar
