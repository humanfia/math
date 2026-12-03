import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.EnumerationPhaseLimit
import Submission.Obl.E197__full_extension_of_dyadic_samples.Factors

open Submission.Lib.RankedDilation
open Submission.Obl.E197__full_extension_of_dyadic_samples

theorem Submission.E197.full_extension_of_dyadic_samples :
    ∀ (e : Bool → ℕ → ℕ) (N : ℕ → ℝ) (v : ℕ → Phase),
      AvoidingPartition e →
      (∀ j, ∃ k : ℕ, N j = (2 : ℝ) ^ k) →
      Filter.Tendsto N Filter.atTop Filter.atTop →
      (∀ γ : ℕ →₀ ℤ,
        Filter.Tendsto (fun j ↦ N j * ‖characterValue γ (v j)‖) Filter.atTop (nhds 0) ∨
        Filter.Tendsto (fun j ↦ N j * ‖characterValue γ (v j)‖) Filter.atTop Filter.atTop) →
      ∃ (d : Model) (s i : ℕ → ℕ), d.Full e ∧ StrictMono s ∧ d.scale = N ∘ s ∧
        (∀ j, project i (d.frequency j) = v (s j)) ∧
        ∀ b : Model, b.Realizes e → b.scale = N → b.frequency = v →
          IsFactor d b i ∧ projectLaw i d.law = b.law := by
  intro e N v he hN hdiv hv
  obtain ⟨d, s, i, hd, hs, hscale, hf⟩ := Limit.Erdos197.exists_full_preserving_coordinates he hN hdiv hv
  refine ⟨d, s, i, hd, hs, hscale, hf, ?_⟩
  rintro b hb rfl rfl
  exact ⟨isFactor_of_projected_samples hd.1 hb hs hscale hf,
    projectLaw_eq_of_projected_samples hd.1 hb hs hscale hf⟩
