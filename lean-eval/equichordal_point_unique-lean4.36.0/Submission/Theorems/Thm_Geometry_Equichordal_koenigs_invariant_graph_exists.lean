import Submission.P2M.Sol_da4d2beba4344996a0c0b4580b525f7f
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.koenigs_invariant_graph_exists
    {f g : ℂ → ℂ} {T : ℂ × ℂ → ℂ × ℂ}
    {U C : Set (ℂ × ℂ)} {r a b μ : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hf0 : f 0 = (a : ℂ))
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hder : deriv g 0 = (μ : ℂ)) (hμ : μ ∈ Ioo 0 1) (hab : a ≠ b)
    (hsource : ∀ z ∈ ball (0 : ℂ) r, (f z, z) ∈ U)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) r → (f t, (t : ℂ)) ∈ C)
    (hgReal : ∀ᶠ t : ℝ in nhds 0, (g (t : ℂ)).im = 0)
    (heq : ∀ z ∈ ball (0 : ℂ) r, T (f z, z) = (f (g z), g z)) :
    ∃ ε > 0, ∃ Φ : ℂ → ℂ × ℂ,
      AnalyticOnNhd ℂ Φ (ball 0 ε) ∧
      Φ 0 = ((a : ℂ), 0) ∧ InjOn Φ (ball 0 ε) ∧
      deriv (fun z => (Φ z).2 / ((Φ z).1 - (b : ℂ))) 0 = 1 ∧
      MapsTo Φ (ball 0 ε) U ∧
      (∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) ε → Φ t ∈ C) ∧
      (∀ z ∈ ball (0 : ℂ) ε, T (Φ z) = Φ ((μ : ℂ) * z)) := by
  first
    | (revert f g T U C r a b μ hr hf hf0 hg hg0 hder hμ hab hsource hreal hgReal heq; exact @_root_.P2M_Sol_da4d2beba4344996a0c0b4580b525f7f.solution)
    | (revert f g T U C r a b μ hr hf hf0 hg hg0 hder hμ hab hsource hreal hgReal heq; exact no_implicit_lambda% _root_.P2M_Sol_da4d2beba4344996a0c0b4580b525f7f.solution)
    | (revert f g T U C r a b μ hr hf hf0 hg hg0 hder hμ hab hsource hreal hgReal heq; exact _root_.P2M_Sol_da4d2beba4344996a0c0b4580b525f7f.solution)
    | (apply _root_.P2M_Sol_da4d2beba4344996a0c0b4580b525f7f.solution <;> assumption)
    | exact _root_.P2M_Sol_da4d2beba4344996a0c0b4580b525f7f.solution
    | (intros; apply _root_.P2M_Sol_da4d2beba4344996a0c0b4580b525f7f.solution <;> assumption)
