import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue027
set_option linter.unusedVariables false

/-!
# `Submission.characteristic_ray_cover_first_quadrant_high`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/characteristic_ray_cover_first_quadrant_high/`
belong to this obligation.
-/

theorem Submission.characteristic_ray_cover_first_quadrant_high : ∀ (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => c ∈ LeanEval.ComplexAnalysis.Mandelbar → 0 ≤ Complex.re c → 1 ≤ Complex.im c → (‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨ (∀ b : OpenPartialHomeomorph ℂ ℂ, D c b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → 1 < ‖deriv (F c 10) p‖) ∨ Filter.Eventually (fun a : ℂ => a ∈ LeanEval.ComplexAnalysis.Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, D a b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → ¬ Filter.Tendsto (r b 404) Filter.atBot (nhds p)) (nhds c))) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))) := by
  intro c hc hx hy
  change Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover.ParameterClassified c
  have hn := Submission.Obl.attachment_periodic_access_height.norm_le_two_of_mem_mandelbar hc
  have hr : c.re ≤ 2 := (le_abs_self c.re).trans ((Complex.abs_re_le_norm c).trans hn)
  have hi : c.im ≤ 2 := (le_abs_self c.im).trans ((Complex.abs_im_le_norm c).trans hn)
  rcases le_total c.re 1 with h | h
  · apply Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover.globalCoverNode11349 c ?_ hc
    simpa [Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover.Rectangle.Mem] using
      (show (0 : ℝ) ≤ c.re ∧ c.re ≤ 1 ∧ 1 ≤ c.im ∧ c.im ≤ 2 from ⟨hx, h, hy, hi⟩)
  · apply Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover.globalCoverNode11438 c ?_ hc
    simpa [Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover.Rectangle.Mem] using
      (show (1 : ℝ) ≤ c.re ∧ c.re ≤ 2 ∧ 1 ≤ c.im ∧ c.im ≤ 2 from ⟨h, hr, hy, hi⟩)
