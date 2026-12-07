import Submission.P2M.Sol_7dc614e1ead742e594c3cca1b134a756
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros

open Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_of_continuous_germ_pow (h : ℂ → ℂ) (a : ℂ) (n : ℕ) (hn : 0 < n)
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt h z)
    (hp : AnalyticAt ℂ (fun z => h z ^ n) a) : AnalyticAt ℂ h a := by
  first
    | (revert h a n hn hc hp; exact @_root_.P2M_Sol_7dc614e1ead742e594c3cca1b134a756.solution)
    | (revert h a n hn hc hp; exact no_implicit_lambda% _root_.P2M_Sol_7dc614e1ead742e594c3cca1b134a756.solution)
    | (revert h a n hn hc hp; exact _root_.P2M_Sol_7dc614e1ead742e594c3cca1b134a756.solution)
    | (apply _root_.P2M_Sol_7dc614e1ead742e594c3cca1b134a756.solution <;> assumption)
    | exact _root_.P2M_Sol_7dc614e1ead742e594c3cca1b134a756.solution
    | (intros; apply _root_.P2M_Sol_7dc614e1ead742e594c3cca1b134a756.solution <;> assumption)
