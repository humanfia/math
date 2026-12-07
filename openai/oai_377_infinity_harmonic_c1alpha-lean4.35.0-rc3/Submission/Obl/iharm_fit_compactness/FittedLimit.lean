import Submission.Obl.iharm_fit_compactness.Extract
import Submission.Obl.iharm_fit_compactness.FitLimit

namespace Submission.Obl.iharm_fit_compactness

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The extraction and closed-fit parts of compactness, separated from the viscosity equation. -/
theorem exists_fitted_limit {C : ℝ} (v : ℕ → E × ℝ → ℝ)
    (hcont : ∀ n, Continuous (v n)) (heq : Equicontinuous v)
    (hbound : ∀ z, ∃ M : ℝ, ∀ n, |v n z| ≤ M)
    (hparams : ∀ (x : E) (t r : ℝ), 0 < r → ∃ M : ℝ, ∀ n,
      ∃ (p : E) (a : ℝ), Fit C (v n) x t r p a ∧ ‖p‖ + |a| ≤ M)
    (hcenter : ∀ n, Centered C (v n)) :
    ∃ f : E × ℝ → ℝ, Continuous f ∧ Fits C f ∧ Centered C f ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoLocallyUniformly (fun n => v (s n)) f atTop := by
  obtain ⟨f, hf, s, hs, hlim⟩ := exists_locally_uniform_subsequence v hcont heq hbound
  refine ⟨f, hf, ?_, centered_of_tendsto (fun n => hcenter (s n)) hlim, s, hs, hlim⟩
  intro x t r hr
  obtain ⟨M, hM⟩ := hparams x t r hr
  exact exists_fit_of_bounded_parameters (fun n => hM (s n)) hlim hf

end Submission.Obl.iharm_fit_compactness
