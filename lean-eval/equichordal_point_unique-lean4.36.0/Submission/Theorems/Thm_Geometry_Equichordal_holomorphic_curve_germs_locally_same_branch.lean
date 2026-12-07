import Submission.P2M.Sol_5a80e5c56c464d40ab6331ce84bc68d1
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_curve_germs_locally_same_branch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnf : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hng : ¬ ∀ᶠ z in 𝓝 b, g z = g b)
    (hbase : f a = g b) (hgerm : Filter.map f (𝓝 a) = Filter.map g (𝓝 b)) :
    ∃ U V : Set ℂ, IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
      ∀ s ∈ U, ∀ t ∈ V, f s = g t →
        Filter.map f (𝓝 s) = Filter.map g (𝓝 t) := by
  first
    | (revert E f g a b hf hg hnf hng hbase hgerm; exact @_root_.P2M_Sol_5a80e5c56c464d40ab6331ce84bc68d1.solution)
    | (revert E f g a b hf hg hnf hng hbase hgerm; exact no_implicit_lambda% _root_.P2M_Sol_5a80e5c56c464d40ab6331ce84bc68d1.solution)
    | (revert E f g a b hf hg hnf hng hbase hgerm; exact _root_.P2M_Sol_5a80e5c56c464d40ab6331ce84bc68d1.solution)
    | (apply _root_.P2M_Sol_5a80e5c56c464d40ab6331ce84bc68d1.solution <;> assumption)
    | exact _root_.P2M_Sol_5a80e5c56c464d40ab6331ce84bc68d1.solution
    | (intros; apply _root_.P2M_Sol_5a80e5c56c464d40ab6331ce84bc68d1.solution <;> assumption)
