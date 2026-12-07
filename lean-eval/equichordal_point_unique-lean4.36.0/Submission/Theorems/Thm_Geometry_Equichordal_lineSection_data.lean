import Submission.P2M.Sol_35d79f31652e4c7596e69d349282ace4
import ChallengeDeps

open Metric Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.lineSection_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {P v : E}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (hv : v ≠ 0) :
    ∃ α β : ℝ, α < 0 ∧ 0 < β ∧
      (∀ t, P + t • v ∈ K ↔ t ∈ Set.Icc α β) ∧
      (∀ t, P + t • v ∈ interior K ↔ t ∈ Set.Ioo α β) ∧
      (∀ t, P + t • v ∈ frontier K ↔ t = α ∨ t = β) := by
  first
    | (revert E K P v hK hconv hP hv; exact @_root_.P2M_Sol_35d79f31652e4c7596e69d349282ace4.solution)
    | (revert E K P v hK hconv hP hv; exact no_implicit_lambda% _root_.P2M_Sol_35d79f31652e4c7596e69d349282ace4.solution)
    | (revert E K P v hK hconv hP hv; exact _root_.P2M_Sol_35d79f31652e4c7596e69d349282ace4.solution)
    | (apply _root_.P2M_Sol_35d79f31652e4c7596e69d349282ace4.solution <;> assumption)
    | exact _root_.P2M_Sol_35d79f31652e4c7596e69d349282ace4.solution
    | (intros; apply _root_.P2M_Sol_35d79f31652e4c7596e69d349282ace4.solution <;> assumption)
