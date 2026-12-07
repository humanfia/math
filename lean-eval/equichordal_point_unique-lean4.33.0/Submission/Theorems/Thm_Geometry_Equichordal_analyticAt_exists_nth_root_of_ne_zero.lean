import Submission.P2M.Sol_219a0893b81244ba88422532563a34ff
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_exists_nth_root_of_ne_zero (f : ℂ → ℂ) (a c : ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f a) (hfa : f a ≠ 0) (hn : n ≠ 0)
    (hc : c ^ n = f a) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = c ∧
      ∀ᶠ z in 𝓝 a, g z ^ n = f z := by
  first
    | (revert f a c n hf hfa hn hc; exact @_root_.P2M_Sol_219a0893b81244ba88422532563a34ff.solution)
    | (revert f a c n hf hfa hn hc; exact no_implicit_lambda% _root_.P2M_Sol_219a0893b81244ba88422532563a34ff.solution)
    | (revert f a c n hf hfa hn hc; exact _root_.P2M_Sol_219a0893b81244ba88422532563a34ff.solution)
    | (apply _root_.P2M_Sol_219a0893b81244ba88422532563a34ff.solution <;> assumption)
    | exact _root_.P2M_Sol_219a0893b81244ba88422532563a34ff.solution
    | (intros; apply _root_.P2M_Sol_219a0893b81244ba88422532563a34ff.solution <;> assumption)
