import Submission.Topology

open LeanEval.ComplexAnalysis.MandelbrotProblem
open Set

namespace Submission.Approximation

open Helpers

theorem escapeSet_decreasing (n : ℕ) :
    escapeSet (n + 1) ⊆ escapeSet n := by
  intro c hc
  simp only [escapeSet, mem_setOf_eq] at hc ⊢
  by_contra hn
  have hn' : 2 < ‖orbit c n‖ := lt_of_not_ge hn
  have hgrow :=
    norm_lt_norm_Tc hn'
      (norm_parameter_le_orbit_of_orbit_two_lt hn')
  have hstep : ‖orbit c n‖ < ‖orbit c (n + 1)‖ := by
    simpa only [orbit_succ, Tc] using hgrow
  linarith

theorem escapeSet_zero : escapeSet 0 = Set.univ := by
  ext c
  simp [escapeSet]

theorem escapeSet_one :
    escapeSet 1 = Metric.closedBall (0 : ℂ) 2 := by
  ext c
  simp [escapeSet, Metric.mem_closedBall, dist_eq_norm]

theorem isCompact_escapeSet_one : IsCompact (escapeSet 1) := by
  rw [escapeSet_one]
  exact isCompact_closedBall (0 : ℂ) 2

theorem isConnected_escapeSet_one : IsConnected (escapeSet 1) := by
  rw [escapeSet_one]
  exact Metric.isConnected_closedBall (by norm_num)

theorem escapeSet_antitone : Antitone escapeSet :=
  antitone_nat_of_succ_le escapeSet_decreasing

theorem isCompact_escapeSet_succ (n : ℕ) :
    IsCompact (escapeSet (n + 1)) := by
  apply isCompact_escapeSet_one.of_isClosed_subset
    (isClosed_escapeSet (n + 1))
  exact escapeSet_antitone (by omega)

theorem mandelbrot_eq_iInter_escapeSet_succ :
    Mandelbrot = ⋂ n : ℕ, escapeSet (n + 1) := by
  rw [mandelbrot_eq_iInter_escapeSet]
  ext c
  simp only [mem_iInter]
  constructor
  · exact fun h n ↦ h (n + 1)
  · intro h n
    cases n with
    | zero => simp [escapeSet]
    | succ n => simpa [Nat.succ_eq_add_one] using h n

/-- This isolates the complex-dynamics content: connected finite escape sets
imply connectedness of their decreasing compact intersection. -/
theorem mandelbrot_connected_of_escapeSet_connected
    (hconn : ∀ n : ℕ, IsConnected (escapeSet (n + 1))) :
    IsConnected Mandelbrot := by
  rw [mandelbrot_eq_iInter_escapeSet_succ]
  apply Topology.isConnected_iInter_of_sequence
    (fun n : ℕ ↦ escapeSet (n + 1))
  · intro n
    simpa only [Nat.add_assoc] using escapeSet_decreasing (n + 1)
  · exact hconn
  · exact isCompact_escapeSet_one
  · exact fun n ↦ isClosed_escapeSet (n + 1)

end Submission.Approximation
