import Submission.P2M.Sol_fa58a66e52bd41b0ba71fb4d87d674a9
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.localHomeomorph_maximal_half_open_path_lift
    {E Y : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace Y] [T2Space Y]
    (p : E → Y) (hp : IsLocalHomeomorph p)
    (γ : ℝ → Y) (hγ : Continuous γ)
    (x₀ : E) (hx₀ : p x₀ = γ 0)
    (b : ℝ) (hb : 0 < b) (hmissing : γ b ∉ range p) :
    ∃ T ∈ Ioc (0 : ℝ) b, ∃ u : ℝ → E,
      ContinuousOn u (Ico 0 T) ∧ u 0 = x₀ ∧
      (∀ t ∈ Ico 0 T, p (u t) = γ t) ∧
      ∀ x : E, ¬ Tendsto u (𝓝[Iio T] T) (𝓝 x) := by
  first
    | (revert E Y p hp γ hγ x₀ hx₀ b hb hmissing; exact @_root_.P2M_Sol_fa58a66e52bd41b0ba71fb4d87d674a9.solution)
    | (revert E Y p hp γ hγ x₀ hx₀ b hb hmissing; exact no_implicit_lambda% _root_.P2M_Sol_fa58a66e52bd41b0ba71fb4d87d674a9.solution)
    | (revert E Y p hp γ hγ x₀ hx₀ b hb hmissing; exact _root_.P2M_Sol_fa58a66e52bd41b0ba71fb4d87d674a9.solution)
    | (apply _root_.P2M_Sol_fa58a66e52bd41b0ba71fb4d87d674a9.solution <;> assumption)
    | exact _root_.P2M_Sol_fa58a66e52bd41b0ba71fb4d87d674a9.solution
    | (intros; apply _root_.P2M_Sol_fa58a66e52bd41b0ba71fb4d87d674a9.solution <;> assumption)
