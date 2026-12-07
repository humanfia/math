import Submission.P2M.Sol_b689b6cbea3c435dbf419d07284e0b0b
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_curve_germs_eq_or_isolated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (a b : ℂ) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnf : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hng : ¬ ∀ᶠ z in 𝓝 b, g z = g b)
    (hbase : f a = g b) :
    Filter.map f (𝓝 a) = Filter.map g (𝓝 b) ∨
      ∃ U V : Set ℂ, IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
        ∀ s ∈ U, ∀ t ∈ V, (f s = g t ↔ s = a ∧ t = b) := by
  first
    | (revert E f g a b hf hg hnf hng hbase; exact @_root_.P2M_Sol_b689b6cbea3c435dbf419d07284e0b0b.solution)
    | (revert E f g a b hf hg hnf hng hbase; exact no_implicit_lambda% _root_.P2M_Sol_b689b6cbea3c435dbf419d07284e0b0b.solution)
    | (revert E f g a b hf hg hnf hng hbase; exact _root_.P2M_Sol_b689b6cbea3c435dbf419d07284e0b0b.solution)
    | (apply _root_.P2M_Sol_b689b6cbea3c435dbf419d07284e0b0b.solution <;> assumption)
    | exact _root_.P2M_Sol_b689b6cbea3c435dbf419d07284e0b0b.solution
    | (intros; apply _root_.P2M_Sol_b689b6cbea3c435dbf419d07284e0b0b.solution <;> assumption)
