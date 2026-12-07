import Submission.P2M.Sol_853e938df2f242fc89694a032996c9f6
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Order

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_local_power_self_equalizer (f : ℂ → ℂ) (a : ℂ)
    (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ n : ℕ, 0 < n ∧
      analyticOrderAt (fun z => f z - f a) a = (n : ℕ∞) ∧
      ∃ r > 0, ∃ φ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (ball 0 r) ∧ InjOn φ (ball 0 r) ∧ φ 0 = a ∧
        Filter.map φ (𝓝 0) = 𝓝 a ∧ MapsTo φ (ball 0 r) V ∧
        (∀ z ∈ ball 0 r, f (φ z) = f a + z ^ n) ∧
        (∀ z ∈ ball 0 r, ∀ w ∈ ball 0 r,
          f (φ z) = f (φ w) ↔
            ∃ i : Fin n, w = Complex.exp
              (2 * Real.pi * Complex.I * (i.1 : ℂ) / (n : ℂ)) * z) := by
  first
    | (revert f a hf hnonconst V hV; exact @_root_.P2M_Sol_853e938df2f242fc89694a032996c9f6.solution)
    | (revert f a hf hnonconst V hV; exact no_implicit_lambda% _root_.P2M_Sol_853e938df2f242fc89694a032996c9f6.solution)
    | (revert f a hf hnonconst V hV; exact _root_.P2M_Sol_853e938df2f242fc89694a032996c9f6.solution)
    | (apply _root_.P2M_Sol_853e938df2f242fc89694a032996c9f6.solution <;> assumption)
    | exact _root_.P2M_Sol_853e938df2f242fc89694a032996c9f6.solution
    | (intros; apply _root_.P2M_Sol_853e938df2f242fc89694a032996c9f6.solution <;> assumption)
