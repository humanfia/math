import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.BoxBounds

/-! Compact outgoing tubes and real-axis brackets for the channel. -/

open Complex Filter Topology Metric

namespace Submission.Obl.transit_gate_passage

noncomputable def terminalTube (b r L : ℝ) : Set ℂ :=
  {v | b ≤ v.re ∧ v.re ≤ r ∧ |v.im| ≤ 2 * L * v.re ^ 2}

theorem isCompact_terminalTube {b r L : ℝ} (hb : 0 < b) (hL : 0 ≤ L) :
    IsCompact (terminalTube b r L) := by
  have hc : IsClosed (terminalTube b r L) :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs (by fun_prop)))
  apply (isCompact_closedBall (0 : ℂ) (r + 2 * L * r ^ 2)).of_isClosed_subset hc
  intro v hv
  apply mem_closedBall_zero_iff.mpr
  have hx : 0 ≤ v.re := le_trans hb.le hv.1
  have hsq : v.re ^ 2 ≤ r ^ 2 := by nlinarith only [hx, hv.2.1]
  have hn := Complex.norm_le_abs_re_add_abs_im v
  rw [abs_of_nonneg hx] at hn
  have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * L)
  linarith [hv.2.1, hv.2.2]

theorem terminalTube_outgoing {b r L : ℝ} (hb : 0 < b) (hL : 0 ≤ L)
    (hr : r ≤ 1 / 12) (hLr : 2 * L * r ≤ 1 / 4)
    {v : ℂ} (hv : v ∈ terminalTube b r L) :
    0 < v.re ∧ 1 + |(-1 / v).im| < -(-1 / v).re := by
  have hx : 0 < v.re := hb.trans_le hv.1
  have hv0 : v ≠ 0 := by intro he; simp [he] at hx
  have hN : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv0
  have hxy : |v.im| ≤ v.re / 4 := by
    have hx2 : v.re ^ 2 ≤ r * v.re := by nlinarith only [hv.2.1, hx]
    have hm₁ := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ 2 * L)
    have hm₂ := mul_le_mul_of_nonneg_right hLr hx.le
    nlinarith only [hv.2.2, hm₁, hm₂]
  have hNbound : Complex.normSq v ≤ 2 * v.re ^ 2 := by
    have hy2 := mul_self_le_mul_self (abs_nonneg v.im) hxy
    rw [Complex.normSq_apply]
    nlinarith only [hy2, sq_abs v.im, sq_nonneg v.re]
  have hlast : Complex.normSq v + |v.im| < v.re := by
    have hrx : v.re ≤ 1 / 12 := hv.2.1.trans hr
    have hs : v.re ^ 2 ≤ v.re / 12 := by nlinarith only [hrx, hx]
    linarith
  refine ⟨hx, ?_⟩
  have hre : -(-1 / v).re = v.re / Complex.normSq v := by simp [neg_div, one_div, Complex.inv_re]
  have him : |(-1 / v).im| = |v.im| / Complex.normSq v := by
    simp [neg_div, one_div, Complex.inv_im, abs_div, abs_of_pos hN]
  rw [hre, him]
  apply (lt_div_iff₀ hN).mpr
  have hi : (1 + |v.im| / Complex.normSq v) * Complex.normSq v =
      Complex.normSq v + |v.im| := by field_simp
  rwa [hi]

/-- The outgoing limiting coordinate takes arbitrarily negative values near the origin. -/
theorem exists_small_outgoing_axis (β T r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ b ≤ r ∧ (baseOutgoing β (b : ℂ)).re < T := by
  obtain ⟨N, hN, hNb⟩ := exists_log_correction_bound β
  obtain ⟨x, hx⟩ := exists_gt (max N (max 1 (max (1 / r) (-2 * T))))
  have hxN : N < x := (le_max_left _ _).trans_lt hx
  have hx1 : 1 < x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
  have hx0 : 0 < x := by linarith
  have hxr : 1 / r < x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hx
  have hxT : -2 * T < x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hx
  refine ⟨1 / x, by positivity, ?_, ?_⟩
  · apply (div_le_iff₀ hx0).mpr
    have hm := (div_lt_iff₀ hr).mp hxr
    nlinarith only [hm]
  · have hb := hNb (x : ℂ) (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hxN.le) (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hx1.le)
    have he : baseOutgoing β ((1 / x : ℝ) : ℂ) = -(x : ℂ) - (β : ℂ) * Complex.log (x : ℂ) := by
      simp [baseOutgoing, Complex.ofReal_div, neg_div]
    rw [he, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    have hre := Complex.abs_re_le_norm ((β : ℂ) * Complex.log (x : ℂ))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hre
    have hlo := (abs_le.mp hre).1
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] at hb
    linarith

end Submission.Obl.transit_gate_passage
