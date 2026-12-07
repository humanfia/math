import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.characteristic_ray_cover_second_quadrant.Frozen
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue019
set_option linter.unusedVariables false

/-!
# `Submission.characteristic_ray_cover_second_quadrant`

The second-quadrant subtree (node `globalCoverNode04909`, the box
`[-2,0] x [0,2]`) of o064's exact global parameter cover (branch x0328), with
the leaf-soundness modules using accepted o104, o109 and o111, gives the
alternatives for the canonical chart (`RegionCover`). The 672 repelling
certificates use the kernel-checked natural-number checker `FastRepelling`.
`Frozen` turns the canonical alternatives into the frozen statement for every
Böttcher chart.
-/

namespace Submission.Obl.characteristic_ray_cover_second_quadrant

open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open GlobalParameterCover

theorem regionAlternative_of_quadrant {c : ℂ} (hc : c ∈ Mandelbar) (hre : c.re ≤ 0)
    (him : 0 ≤ c.im) : RegionAlternative c := by
  refine globalCoverNode04909 c ?_ hc
  have hn := Submission.Obl.attachment_periodic_access_height.norm_le_two_of_mem_mandelbar hc
  have hr := abs_le.mp ((Complex.abs_re_le_norm c).trans hn)
  have hi := abs_le.mp ((Complex.abs_im_le_norm c).trans hn)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith [hr.1, hr.2, hi.1, hi.2]

end Submission.Obl.characteristic_ray_cover_second_quadrant

theorem Submission.characteristic_ray_cover_second_quadrant : ∀ (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => c ∈ LeanEval.ComplexAnalysis.Mandelbar → Complex.re c ≤ 0 → 0 ≤ Complex.im c → (‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨ (∀ b : OpenPartialHomeomorph ℂ ℂ, D c b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → 1 < ‖deriv (F c 10) p‖) ∨ Filter.Eventually (fun a : ℂ => a ∈ LeanEval.ComplexAnalysis.Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, D a b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → ¬ Filter.Tendsto (r b 404) Filter.atBot (nhds p)) (nhds c))) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))) := by
  intro c hc hre him
  exact Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover.frozen_of_regionAlternative
    hc (Submission.Obl.characteristic_ray_cover_second_quadrant.regionAlternative_of_quadrant hc hre him)
