import Submission.P2M.Sol_348d81be2ce444bd8ae80d076008d28f
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Card

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_power_kernel_of_scalar_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (g : ℂ → E) (hg : AnalyticAt ℂ g 0) (L : E →L[ℂ] ℂ)
    (n : ℕ) (hn : 0 < n)
    (hscalar : ∀ᶠ z in 𝓝 (0 : ℂ), L (g z) = L (g 0) + z ^ n)
    (V : Set ℂ) (hV : V ∈ 𝓝 (0 : ℂ)) :
    ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ ∃ r > 0,
      ball (0 : ℂ) r ⊆ V ∧ AnalyticOnNhd ℂ g (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
        g z = g w ↔ z ^ d = w ^ d := by
  first
    | (revert E g hg L n hn hscalar V hV; exact @_root_.P2M_Sol_348d81be2ce444bd8ae80d076008d28f.solution)
    | (revert E g hg L n hn hscalar V hV; exact no_implicit_lambda% _root_.P2M_Sol_348d81be2ce444bd8ae80d076008d28f.solution)
    | (revert E g hg L n hn hscalar V hV; exact _root_.P2M_Sol_348d81be2ce444bd8ae80d076008d28f.solution)
    | (apply _root_.P2M_Sol_348d81be2ce444bd8ae80d076008d28f.solution <;> assumption)
    | exact _root_.P2M_Sol_348d81be2ce444bd8ae80d076008d28f.solution
    | (intros; apply _root_.P2M_Sol_348d81be2ce444bd8ae80d076008d28f.solution <;> assumption)
