import Mathlib

open Set

namespace Submission.Obl.SphereFlow__PIC2__shifted_cone_step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma large_shift_margin [FiniteDimensional ℝ E] (f : E → E)
    (hf : LocallyLipschitz f)
    (hhom : ∀ (r : ℝ) (x : E), f (r • x) = r ^ 2 • f x)
    (e : E) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ h : ℝ, 0 < h → ∀ z : E, M * h ≤ ‖z‖ →
      ‖f (z - (2 * h) • e) - f z‖ < c * ‖z‖ ^ 2 := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) (1 + 2 * ‖e‖)) hf.locallyLipschitzOn
  let M : ℝ := (2 * K * ‖e‖ + 1) / c + 1
  have hM : 1 < M := by
    have hp : 0 < (2 * K * ‖e‖ + 1) / c := by positivity
    dsimp [M]
    linarith
  have hMc : 2 * K * ‖e‖ < c * M := by
    dsimp [M]
    field_simp
    nlinarith
  refine ⟨M, lt_trans zero_lt_one hM, ?_⟩
  intro h hh z hz
  have hhr : h < ‖z‖ := lt_of_lt_of_le (by nlinarith) hz
  have hr : 0 < ‖z‖ := hh.trans hhr
  have hr0 : ‖z‖ ≠ 0 := ne_of_gt hr
  have hi : 0 < ‖z‖⁻¹ := inv_pos.mpr hr
  let u := ‖z‖⁻¹ • z
  let w := ‖z‖⁻¹ • (z - (2 * h) • e)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, inv_mul_cancel₀ hr0]
  have hw : ‖w‖ ≤ 1 + 2 * ‖e‖ := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi]
    calc
      ‖z‖⁻¹ * ‖z - (2 * h) • e‖ ≤ ‖z‖⁻¹ * (‖z‖ + ‖(2 * h) • e‖) := by
        gcongr
        exact norm_sub_le _ _
      _ = 1 + 2 * (h / ‖z‖) * ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * h)]
        field_simp
      _ ≤ 1 + 2 * 1 * ‖e‖ := by
        gcongr
        exact (div_le_one hr).mpr hhr.le
      _ = 1 + 2 * ‖e‖ := by ring
  have huk : u ∈ Metric.closedBall (0 : E) (1 + 2 * ‖e‖) := by
    rw [Metric.mem_closedBall, dist_zero_right, hu]
    linarith [norm_nonneg e]
  have hwk : w ∈ Metric.closedBall (0 : E) (1 + 2 * ‖e‖) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  have hwu : w - u = -(‖z‖⁻¹ * (2 * h)) • e := by
    dsimp [u, w]
    rw [smul_sub, smul_smul, sub_sub_cancel_left, neg_smul]
  have hscale (x : E) : ‖z‖ • (‖z‖⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]
  calc
    ‖f (z - (2 * h) • e) - f z‖ = ‖z‖ ^ 2 * ‖f w - f u‖ := by
      calc
        _ = ‖(‖z‖ ^ 2 : ℝ) • (f w - f u)‖ := by
          congr 1
          rw [smul_sub, ← hhom, ← hhom]
          simp only [u, w, hscale]
        _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ‖z‖ ^ 2 * ((K : ℝ) * ‖w - u‖) := by
      gcongr
      exact hK.norm_sub_le hwk huk
    _ = (2 * K * ‖e‖) * h * ‖z‖ := by
      rw [hwu, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (mul_pos hi (mul_pos (by norm_num) hh))]
      field_simp
    _ < c * ‖z‖ ^ 2 := by
      have haux : (2 * K * ‖e‖) * h < c * ‖z‖ :=
        (mul_lt_mul_of_pos_right hMc hh).trans_le (by nlinarith)
      nlinarith [mul_lt_mul_of_pos_right haux hr]

lemma scalar_cutoff (L : E →L[ℝ] ℝ) (e : E) {M : ℝ} (hM : 0 < M) :
    ∃ N : ℝ, 1 < N ∧ ∀ h : ℝ, 0 < h → ∀ x : E,
      N * h ≤ L x → M * h ≤ ‖x + (2 * h) • e‖ := by
  let N := ‖L‖ * M + 2 * |L e| + 2
  refine ⟨N, ?_, ?_⟩
  · dsimp [N]
    have hp : 0 ≤ ‖L‖ * M := mul_nonneg (norm_nonneg _) hM.le
    linarith [abs_nonneg (L e)]
  · intro h hh x hx
    by_contra hn
    have hn' : ‖x + (2 * h) • e‖ < M * h := lt_of_not_ge hn
    have hbound := L.le_opNorm (x + (2 * h) • e)
    rw [map_add, map_smul, smul_eq_mul, Real.norm_eq_abs] at hbound
    have he := le_abs_self (L e)
    have he' := neg_abs_le (L e)
    have hb : L x ≤ ‖L‖ * ‖x + (2 * h) • e‖ + 2 * h * |L e| := by
      have hab := le_abs_self (L x + (2 * h) * L e)
      nlinarith
    have hnm : ‖L‖ * ‖x + (2 * h) • e‖ ≤ ‖L‖ * (M * h) :=
      mul_le_mul_of_nonneg_left hn'.le (norm_nonneg L)
    dsimp [N] at hx
    nlinarith

end Submission.Obl.SphereFlow__PIC2__shifted_cone_step
