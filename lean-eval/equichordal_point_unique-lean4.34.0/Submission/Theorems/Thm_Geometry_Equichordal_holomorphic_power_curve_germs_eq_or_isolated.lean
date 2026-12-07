import Submission.P2M.Sol_963b5632c8ae477cb26a2695a12ed6fd
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_power_curve_germs_eq_or_isolated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (L : E →L[ℂ] ℂ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hbase : f 0 = g 0)
    (hpf : ∀ᶠ z in 𝓝 (0 : ℂ), L (f z) = L (f 0) + z ^ m)
    (hpg : ∀ᶠ z in 𝓝 (0 : ℂ), L (g z) = L (g 0) + z ^ n) :
    Filter.map f (𝓝 0) = Filter.map g (𝓝 0) ∨
      ∃ U V : Set ℂ, IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧
        ∀ s ∈ U, ∀ t ∈ V, (f s = g t ↔ s = 0 ∧ t = 0) := by
  first
    | (revert E f g hf hg L m n hm hn hbase hpf hpg; exact @_root_.P2M_Sol_963b5632c8ae477cb26a2695a12ed6fd.solution)
    | (revert E f g hf hg L m n hm hn hbase hpf hpg; exact no_implicit_lambda% _root_.P2M_Sol_963b5632c8ae477cb26a2695a12ed6fd.solution)
    | (revert E f g hf hg L m n hm hn hbase hpf hpg; exact _root_.P2M_Sol_963b5632c8ae477cb26a2695a12ed6fd.solution)
    | (apply _root_.P2M_Sol_963b5632c8ae477cb26a2695a12ed6fd.solution <;> assumption)
    | exact _root_.P2M_Sol_963b5632c8ae477cb26a2695a12ed6fd.solution
    | (intros; apply _root_.P2M_Sol_963b5632c8ae477cb26a2695a12ed6fd.solution <;> assumption)
