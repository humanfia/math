import Submission.P2M.Sol_56dbd7b21b6340baa0f47027faeca08b
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic
open Topology Filter Set Complex
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.bounded_localHomeomorph_escaping_path_avoiding_countable
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (p : E → ℂ) (hp : IsLocalHomeomorph p)
    (hbound : ∃ C : ℝ, ∀ x, ‖p x‖ ≤ C)
    (x₀ : E) (A : Set ℂ) (hA : A.Countable) :
    ∃ (c : ℂ) (T : ℝ) (u : ℝ → E), c ∉ A ∧ 0 < T ∧
      ContinuousOn u (Ico 0 T) ∧ u 0 = x₀ ∧
      Tendsto (fun t => p (u t)) (𝓝[Iio T] T) (𝓝 c) ∧
      (∀ t ∈ Ioo 0 T, p (u t) ∉ A) ∧
      (∀ x : E, ¬ Tendsto u (𝓝[Iio T] T) (𝓝 x)) := by
  first
    | (revert E p hp hbound x₀ A hA; exact @_root_.P2M_Sol_56dbd7b21b6340baa0f47027faeca08b.solution)
    | (revert E p hp hbound x₀ A hA; exact no_implicit_lambda% _root_.P2M_Sol_56dbd7b21b6340baa0f47027faeca08b.solution)
    | (revert E p hp hbound x₀ A hA; exact _root_.P2M_Sol_56dbd7b21b6340baa0f47027faeca08b.solution)
    | (apply _root_.P2M_Sol_56dbd7b21b6340baa0f47027faeca08b.solution <;> assumption)
    | exact _root_.P2M_Sol_56dbd7b21b6340baa0f47027faeca08b.solution
    | (intros; apply _root_.P2M_Sol_56dbd7b21b6340baa0f47027faeca08b.solution <;> assumption)
