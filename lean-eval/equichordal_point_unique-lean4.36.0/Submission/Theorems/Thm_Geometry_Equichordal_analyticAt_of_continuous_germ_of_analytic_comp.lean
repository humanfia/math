import Submission.P2M.Sol_7c5f57bfc1ee4daa9606ecfcb4f2c9b8
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_of_continuous_germ_of_analytic_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (h : ℂ → ℂ) (a : ℂ)
    (hg : AnalyticAt ℂ g (h a))
    (hgnonconst : ¬ ∀ᶠ w in 𝓝 (h a), g w = g (h a))
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt h z)
    (hcomp : AnalyticAt ℂ (g ∘ h) a) : AnalyticAt ℂ h a := by
  first
    | (revert E g h a hg hgnonconst hc hcomp; exact @_root_.P2M_Sol_7c5f57bfc1ee4daa9606ecfcb4f2c9b8.solution)
    | (revert E g h a hg hgnonconst hc hcomp; exact no_implicit_lambda% _root_.P2M_Sol_7c5f57bfc1ee4daa9606ecfcb4f2c9b8.solution)
    | (revert E g h a hg hgnonconst hc hcomp; exact _root_.P2M_Sol_7c5f57bfc1ee4daa9606ecfcb4f2c9b8.solution)
    | (apply _root_.P2M_Sol_7c5f57bfc1ee4daa9606ecfcb4f2c9b8.solution <;> assumption)
    | exact _root_.P2M_Sol_7c5f57bfc1ee4daa9606ecfcb4f2c9b8.solution
    | (intros; apply _root_.P2M_Sol_7c5f57bfc1ee4daa9606ecfcb4f2c9b8.solution <;> assumption)
