import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.PassageControl

/-!
# Converting a controlled channel into the required landing statement

The target is placed one eighth of a unit inside the outgoing window. This
absorbs the coordinate matching error and keeps the overshoot below `3/2`.
-/

open Complex Function

namespace Submission.Obl.transit_gate_passage

private theorem abs_im_le_of_norm_sub_le {a b : ℂ} {e : ℝ} (h : ‖a - b‖ ≤ e) :
    |a.im| ≤ |b.im| + e := by
  have hi : |a.im - b.im| ≤ e := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (a - b)).trans h
  have ht : |a.im| ≤ |a.im - b.im| + |b.im| := by
    calc |a.im| = |(a.im - b.im) + b.im| := by ring_nf
      _ ≤ |a.im - b.im| + |b.im| := abs_add_le _ _
  linarith

/-- A local channel and matching at its exit imply the requested finite transit estimates. -/
theorem landing_of_control {F χ u ψi ψo : ℂ → ℂ} {w phase : ℂ}
    {xout H M eta eps : ℝ}
    (heta : eta ≤ 1 / 8) (heps : eta < eps)
    (hphase : |phase.im| ≤ M) (hheight : |(ψi w).im| ≤ H)
    (hin : ‖χ w - ψi w‖ ≤ eta)
    (h : PassageControl F χ w (xout - phase.re + 1 / 8) eta)
    (hout : ∀ v ∈ h.channel,
      xout - phase.re + 1 / 8 ≤ (χ v).re →
      (χ v).re < xout - phase.re + 1 / 8 + 5 / 4 →
      1 + |(u v).im| < -(u v).re ∧ ‖χ v - (ψo v - phase)‖ ≤ eta) :
    ∃ N : ℕ,
      (1 + |(u (F^[N] w)).im| < -(u (F^[N] w)).re ∧
        xout ≤ (ψo (F^[N] w)).re ∧
        (ψo (F^[N] w)).re ≤ xout + 3 / 2 ∧
        |(ψo (F^[N] w)).im| ≤ H + M + 1) ∧
      ∀ n ≤ N + 2, ‖χ (F^[n] w) - (χ w + (n : ℂ))‖ < eps := by
  obtain ⟨N, hN0, hNlo, hNhi, hmem, herr⟩ := h.passage
  obtain ⟨hregion, hmatch⟩ := hout _ (hmem N (by omega)) hNlo hNhi
  have hmatch' : ‖ψo (F^[N] w) - (χ (F^[N] w) + phase)‖ ≤ eta := by
    have hid : ψo (F^[N] w) - (χ (F^[N] w) + phase) =
        -(χ (F^[N] w) - (ψo (F^[N] w) - phase)) := by ring
    rw [hid, norm_neg]
    exact hmatch
  have hre := (Complex.abs_re_le_norm (ψo (F^[N] w) - (χ (F^[N] w) + phase))).trans hmatch'
  simp only [Complex.sub_re, Complex.add_re] at hre
  obtain ⟨hrlo, hrhi⟩ := abs_le.mp hre
  refine ⟨N, ⟨hregion, by linarith, by linarith, ?_⟩, fun n hn => (herr n hn).trans_lt heps⟩
  have hstart := abs_im_le_of_norm_sub_le hin
  have hlast := abs_im_le_of_norm_sub_le (herr N (by omega))
  simp only [Complex.add_im, Complex.natCast_im, add_zero] at hlast
  have houtim := abs_im_le_of_norm_sub_le hmatch'
  have hsum : |(χ (F^[N] w) + phase).im| ≤ |(χ (F^[N] w)).im| + |phase.im| := by
    simpa only [Complex.add_im] using abs_add_le (χ (F^[N] w)).im phase.im
  linarith

end Submission.Obl.transit_gate_passage
