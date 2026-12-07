import Submission.P2M.Sol_71eae6870cda41f6840cf57ae45397a2
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Set.Card

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_primitive_binomial_curve_coordinates (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a) (hq0 : q a = 0)
    (hrel : ∀ᶠ z in 𝓝 a, (q z).1 ^ n = (q z).2 ^ m)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) (hinj : InjOn q V) :
    let d := m.gcd n
    analyticOrderAt (fun z => (q z).1) a = (m / d : ℕ) ∧
      analyticOrderAt (fun z => (q z).2) a = (n / d : ℕ) ∧
      ∃ (α : ℂ) (e : OpenPartialHomeomorph ℂ ℂ), α ^ n = 1 ∧
        a ∈ e.source ∧ e.source ⊆ V ∧ e a = 0 ∧
        AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        ∀ z ∈ e.source, q z = (α * e z ^ (m / d), e z ^ (n / d)) := by
  first
    | (revert m n hm hn q a hq hq0 hrel V hV hinj; exact @_root_.P2M_Sol_71eae6870cda41f6840cf57ae45397a2.solution)
    | (revert m n hm hn q a hq hq0 hrel V hV hinj; exact no_implicit_lambda% _root_.P2M_Sol_71eae6870cda41f6840cf57ae45397a2.solution)
    | (revert m n hm hn q a hq hq0 hrel V hV hinj; exact _root_.P2M_Sol_71eae6870cda41f6840cf57ae45397a2.solution)
    | (apply _root_.P2M_Sol_71eae6870cda41f6840cf57ae45397a2.solution <;> assumption)
    | exact _root_.P2M_Sol_71eae6870cda41f6840cf57ae45397a2.solution
    | (intros; apply _root_.P2M_Sol_71eae6870cda41f6840cf57ae45397a2.solution <;> assumption)
