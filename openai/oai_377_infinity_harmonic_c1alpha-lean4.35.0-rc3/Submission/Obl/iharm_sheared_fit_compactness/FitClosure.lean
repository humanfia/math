import Submission.Obl.iharm_fit_compactness.FitLimit
import Submission.Obl.iharm_final_fitted_limit.LimitGlue

namespace Submission.Obl.iharm_sheared_fit_compactness

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Eventual bounded coefficients at a fixed center and radius give a fit of the limit. -/
theorem fit_of_eventual_bounded_coefficients
    {C B : ℝ} {v : ℕ → E × ℝ → ℝ} {g : E × ℝ → ℝ}
    {x : E} {t R : ℝ} (hB : 0 ≤ B)
    (hv : ∀ᶠ n in atTop, ∃ (p : E) (q : ℝ), ‖p‖ + |q| ≤ B ∧
      ∀ (h : E) (l : ℝ), |l| ≤ R → ‖h - l • p‖ ≤ R →
        |v n (x + h, t + l) - v n (x, t) - inner ℝ p h - q * l| ≤ C * R)
    (hlim : TendstoLocallyUniformly v g atTop) (hg : Continuous g) :
    ∃ (p : E) (a : ℝ), iharm_fit_compactness.Fit C g x t R p a := by
  obtain ⟨s, hs, hfit⟩ := extraction_of_eventually_atTop hv
  apply iharm_fit_compactness.exists_fit_of_bounded_parameters
    (M := B + B ^ 2 / 2)
    (v := fun n => v (s n)) ?_
    (iharm_final_fitted_limit.locally_uniform_subseq hlim hs) hg
  intro n
  obtain ⟨p, q, hb, hf⟩ := hfit n
  refine ⟨p, q + ‖p‖ ^ 2 / 2, ?_, ?_⟩
  · intro h l hl hh
    simpa only [add_sub_cancel_right] using hf h l hl hh
  · have hp : ‖p‖ ≤ B := by linarith [abs_nonneg q]
    have hsquare : ‖p‖ ^ 2 ≤ B ^ 2 := by nlinarith [norm_nonneg p]
    calc
      ‖p‖ + |q + ‖p‖ ^ 2 / 2| ≤ ‖p‖ + (|q| + |‖p‖ ^ 2 / 2|) :=
        add_le_add le_rfl (abs_add_le _ _)
      _ = ‖p‖ + |q| + ‖p‖ ^ 2 / 2 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ ‖p‖ ^ 2 / 2)]
        ring
      _ ≤ B + B ^ 2 / 2 := by linarith

end Submission.Obl.iharm_sheared_fit_compactness
