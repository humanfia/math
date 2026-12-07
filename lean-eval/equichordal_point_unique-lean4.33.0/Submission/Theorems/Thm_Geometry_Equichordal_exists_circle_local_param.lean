import Submission.P2M.Sol_1bac17dee6cf4094b49ea8dd1675639c
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.exists_circle_local_param {E : Type*} [TopologicalSpace E]
    (C : Set E) (p : E) (hp : p ∈ C)
    (hcircle : Nonempty (C ≃ₜ Circle)) :
    ∃ q : ℝ → E, Continuous q ∧ q 0 = p ∧
      Filter.map q (𝓝 0) = 𝓝[C] p ∧
      ∃ U ∈ 𝓝 (0 : ℝ), Set.InjOn q U := by
  first
    | (revert E C p hp hcircle; exact @_root_.P2M_Sol_1bac17dee6cf4094b49ea8dd1675639c.solution)
    | (revert E C p hp hcircle; exact no_implicit_lambda% _root_.P2M_Sol_1bac17dee6cf4094b49ea8dd1675639c.solution)
    | (revert E C p hp hcircle; exact _root_.P2M_Sol_1bac17dee6cf4094b49ea8dd1675639c.solution)
    | (apply _root_.P2M_Sol_1bac17dee6cf4094b49ea8dd1675639c.solution <;> assumption)
    | exact _root_.P2M_Sol_1bac17dee6cf4094b49ea8dd1675639c.solution
    | (intros; apply _root_.P2M_Sol_1bac17dee6cf4094b49ea8dd1675639c.solution <;> assumption)
