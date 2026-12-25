import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_bad_fit_nonaffine_limit.Convergence
import Submission.Obl.iharm_bad_fit_nonaffine_limit.Fit
set_option linter.unusedVariables false

/-!
# `Submission.iharm_bad_fit_nonaffine_limit`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_bad_fit_nonaffine_limit`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_bad_fit_nonaffine_limit/`
belong to this obligation.
-/

theorem Submission.iharm_bad_fit_nonaffine_limit : ∀ (m : ℕ), ∀ (U : ℕ → (EuclideanSpace ℝ (Fin (m + 1))) → ℝ) (z : ℕ → (EuclideanSpace ℝ (Fin (m + 1)))) (r l c : ℕ → ℝ) (Q : (ℕ → ((EuclideanSpace ℝ (Fin m)) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin (m + 1))))) (v : ℕ → (EuclideanSpace ℝ (Fin m)) × ℝ → ℝ), ∀ (s : ℕ → ℕ) (g : (EuclideanSpace ℝ (Fin m)) × ℝ → ℝ) (C : ℝ), (∀ i : ℕ, 0 < r i) → (∀ i : ℕ, 0 < l i) → (∀ i : ℕ, 0 < c i) → (∀ᶠ i in Filter.atTop, c i ≤ C) → Filter.Tendsto l Filter.atTop (nhds 0) → (∀ (i : ℕ) (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), ‖Q i (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2) → (∀ (i : ℕ) (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), U i (z i + r i • Q i (Real.sqrt (l i) • x, t)) = U i (z i) + r i * c i * (t + l i * v i (x, t))) → (∀ i : ℕ, ¬∃ (N : (EuclideanSpace ℝ (Fin (m + 1)))) (d : ℝ), ‖N‖ = 1 ∧ 0 < d ∧ ∀ Z : (EuclideanSpace ℝ (Fin (m + 1))), |inner ℝ N (Z - z i)| ≤ r i → ‖Z - z i - inner ℝ N (Z - z i) • N‖ ≤ Real.sqrt (l i) * r i → |U i Z - U i (z i) - d * inner ℝ N (Z - z i)| ≤ l i * r i) → StrictMono s → TendstoLocallyUniformly (fun i => v (s i)) g Filter.atTop → g (0, 0) = 0 → ¬∃ (p : (EuclideanSpace ℝ (Fin m))) (q a : ℝ), ∀ (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), g (x, t) = inner ℝ p x + q * t + a := by
  intro m U z r l c Q v s g C hr hl hc hC hlt hQ hU hbad hs hlim hg0
  rintro ⟨p, q, a, hga⟩
  have ha : a = 0 := by
    simpa only [inner_zero_right, mul_zero, zero_add, hg0] using (hga 0 0).symm
  have hg : ∀ x t, g (x, t) = inner ℝ p x + q * t := by
    intro x t
    simpa only [ha, add_zero] using hga x t
  have hclose := Submission.Obl.iharm_bad_fit_nonaffine_limit.eventually_close
    v g s c C p q hs hC hlim hg
  have hls := hlt.comp hs.tendsto_atTop
  have hl1 : ∀ᶠ i in Filter.atTop, l (s i) ≤ 1 := by
    filter_upwards [hls.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
    exact hi.le
  have hlq : ∀ᶠ i in Filter.atTop, |l (s i) * q| ≤ 1 / 2 := by
    have hlsq : Filter.Tendsto (fun i => |l (s i) * q|) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_apply, zero_mul, abs_zero] using (hls.mul_const q).abs
    filter_upwards [hlsq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with i hi
    exact hi.le
  obtain ⟨i, hclosei, hl1i, hlqi⟩ := (hclose.and (hl1.and hlq)).exists
  apply hbad (s i)
  exact Submission.Obl.iharm_bad_fit_nonaffine_limit.good_fit_of_close
    (U (s i)) (z (s i)) (r (s i)) (l (s i)) (c (s i)) (Q (s i)) (v (s i)) p q
    (hr (s i)) (hl (s i)) (hc (s i)) hl1i hlqi (hQ (s i)) (hU (s i)) hclosei
