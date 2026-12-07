import Submission.P2M.Sol_fa41d5efc0224e3aad7a7bc2277f361c
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas

open Geometry.Equichordal Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanCharacteristicSet_subsequence_dichotomy (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (v : ℕ → ℝ) (hv : ∀ n, v n ∈ fanCharacteristicSet b) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (Tendsto (v ∘ σ) atTop (𝓝 0) ∨
        ∃ c ∈ fanCharacteristicSet b, ∀ n, v (σ n) = c) := by
  first
    | (revert b hb hb1 v hv; exact @_root_.P2M_Sol_fa41d5efc0224e3aad7a7bc2277f361c.solution)
    | (revert b hb hb1 v hv; exact no_implicit_lambda% _root_.P2M_Sol_fa41d5efc0224e3aad7a7bc2277f361c.solution)
    | (revert b hb hb1 v hv; exact _root_.P2M_Sol_fa41d5efc0224e3aad7a7bc2277f361c.solution)
    | (apply _root_.P2M_Sol_fa41d5efc0224e3aad7a7bc2277f361c.solution <;> assumption)
    | exact _root_.P2M_Sol_fa41d5efc0224e3aad7a7bc2277f361c.solution
    | (intros; apply _root_.P2M_Sol_fa41d5efc0224e3aad7a7bc2277f361c.solution <;> assumption)
