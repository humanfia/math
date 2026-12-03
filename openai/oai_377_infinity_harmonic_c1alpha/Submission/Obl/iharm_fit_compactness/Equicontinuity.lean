import Submission.Obl.iharm_fit_compactness.Growth

namespace Submission.Obl.iharm_fit_compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equicontinuity only needs bounded fit parameters at each fixed center and radius. -/
theorem equicontinuous_of_bounded_fit_parameters {C : ℝ} (hC : 0 ≤ C)
    (v : ℕ → E × ℝ → ℝ)
    (hparams : ∀ (x : E) (t r : ℝ), 0 < r → ∃ M : ℝ,
      ∀ n, ∃ (p : E) (a : ℝ), Fit C (v n) x t r p a ∧ ‖p‖ + |a| ≤ M) :
    Equicontinuous v := by
  intro z
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let r := ε / (4 * (C + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hCr : C * r ≤ ε / 4 := by
    have he : r * (4 * (C + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [hr.le]
  obtain ⟨M, hM⟩ := hparams z.1 z.2 r hr
  have hM0 : 0 ≤ M := by
    obtain ⟨p, a, hp, hb⟩ := hM 0
    exact (add_nonneg (norm_nonneg p) (abs_nonneg a)).trans hb
  let Q := 2 * M + M ^ 2 / 2 + 1
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let δ := min (r / (2 * (M + 1))) (ε / (4 * Q))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ * (M + 1) ≤ r / 2 := by
    have hd := min_le_left (r / (2 * (M + 1))) (ε / (4 * Q))
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (M + 1))).mp hd
    dsimp [δ]
    nlinarith only [hh]
  have hδε : δ * Q ≤ ε / 4 := by
    have hd := min_le_right (r / (2 * (M + 1))) (ε / (4 * Q))
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * Q)).mp hd
    dsimp [δ]
    nlinarith only [hh]
  refine ⟨δ, hδ, ?_⟩
  intro w hw n
  obtain ⟨p, a, hp, hb⟩ := hM n
  have hpM : ‖p‖ ≤ M := by linarith [abs_nonneg a]
  have haM : |a| ≤ M := by linarith [norm_nonneg p]
  have hh : ‖w.1 - z.1‖ ≤ δ := by
    have hh := (show dist w.1 z.1 ≤ dist w z by rw [Prod.dist_eq]; exact le_max_left _ _).trans hw.le
    simpa only [dist_eq_norm] using hh
  have hl : |w.2 - z.2| ≤ δ := by
    have hh := (show dist w.2 z.2 ≤ dist w z by rw [Prod.dist_eq]; exact le_max_right _ _).trans hw.le
    simpa only [Real.dist_eq] using hh
  have htime : |w.2 - z.2| ≤ r := by
    nlinarith [mul_nonneg hδ.le hM0]
  have hspace : ‖w.1 - z.1 - (w.2 - z.2) • p‖ ≤ r := by
    calc
      ‖w.1 - z.1 - (w.2 - z.2) • p‖ ≤ ‖w.1 - z.1‖ + ‖(w.2 - z.2) • p‖ := norm_sub_le _ _
      _ = ‖w.1 - z.1‖ + |w.2 - z.2| * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ δ + δ * M := by gcongr
      _ ≤ r := by nlinarith only [hδr, hr.le]
  have hi := hp.increment_bound htime hspace
  have hib : |v n w - v n z| ≤
      C * r + ‖p‖ * ‖w.1 - z.1‖ + (|a| + ‖p‖ ^ 2 / 2) * |w.2 - z.2| := by
    simpa only [add_sub_cancel, Prod.mk.eta] using hi
  rw [Real.dist_eq, abs_sub_comm (v n z) (v n w)]
  calc
    |v n w - v n z| ≤ C * r + ‖p‖ * ‖w.1 - z.1‖ +
      (|a| + ‖p‖ ^ 2 / 2) * |w.2 - z.2| := hib
    _ ≤ C * r + M * δ + (M + M ^ 2 / 2) * δ := by gcongr
    _ < ε := by dsimp [Q] at hδε; nlinarith only [hCr, hδε, hδ, hε]

end Submission.Obl.iharm_fit_compactness
