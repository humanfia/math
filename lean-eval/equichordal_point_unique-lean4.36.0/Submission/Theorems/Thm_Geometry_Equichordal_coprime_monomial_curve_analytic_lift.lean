import Submission.P2M.Sol_2e00285245764ae7b0517b2d1e84cb40
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.coprime_monomial_curve_analytic_lift (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a)
    (hrel : ∀ᶠ z in 𝓝 a, (q z).1 ^ n = (q z).2 ^ m) :
    ∃ t : ℂ → ℂ, AnalyticAt ℂ t a ∧
      (∀ᶠ z in 𝓝 a, q z = (t z ^ m, t z ^ n)) ∧
      ∀ r : ℂ → ℂ,
        (∀ᶠ z in 𝓝 a, q z = (r z ^ m, r z ^ n)) →
        ∀ᶠ z in 𝓝 a, r z = t z := by
  first
    | (revert m n hm hn hcop q a hq hrel; exact @_root_.P2M_Sol_2e00285245764ae7b0517b2d1e84cb40.solution)
    | (revert m n hm hn hcop q a hq hrel; exact no_implicit_lambda% _root_.P2M_Sol_2e00285245764ae7b0517b2d1e84cb40.solution)
    | (revert m n hm hn hcop q a hq hrel; exact _root_.P2M_Sol_2e00285245764ae7b0517b2d1e84cb40.solution)
    | (apply _root_.P2M_Sol_2e00285245764ae7b0517b2d1e84cb40.solution <;> assumption)
    | exact _root_.P2M_Sol_2e00285245764ae7b0517b2d1e84cb40.solution
    | (intros; apply _root_.P2M_Sol_2e00285245764ae7b0517b2d1e84cb40.solution <;> assumption)
