import Submission.P2M.Sol_91cffb01ef8843d8b681ea6c32baf3da
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Int.GCD

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.coprime_monomial_curve_normalization (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    AnalyticOnNhd ℂ (fun t : ℂ => (t ^ m, t ^ n)) univ ∧
      IsClosedEmbedding (fun t : ℂ => (t ^ m, t ^ n)) ∧
      range (fun t : ℂ => (t ^ m, t ^ n)) =
        {p : ℂ × ℂ | p.1 ^ n = p.2 ^ m} ∧
      ∃ e : ℂ ≃ₜ {p : ℂ × ℂ | p.1 ^ n = p.2 ^ m},
        ∀ t, (e t).val = (t ^ m, t ^ n) := by
  first
    | (revert m n hm hn hcop; exact @_root_.P2M_Sol_91cffb01ef8843d8b681ea6c32baf3da.solution)
    | (revert m n hm hn hcop; exact no_implicit_lambda% _root_.P2M_Sol_91cffb01ef8843d8b681ea6c32baf3da.solution)
    | (revert m n hm hn hcop; exact _root_.P2M_Sol_91cffb01ef8843d8b681ea6c32baf3da.solution)
    | (apply _root_.P2M_Sol_91cffb01ef8843d8b681ea6c32baf3da.solution <;> assumption)
    | exact _root_.P2M_Sol_91cffb01ef8843d8b681ea6c32baf3da.solution
    | (intros; apply _root_.P2M_Sol_91cffb01ef8843d8b681ea6c32baf3da.solution <;> assumption)
