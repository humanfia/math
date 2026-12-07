import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section


open Set Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_repelling_loop_nonzero_height_band

/-- The filled Julia set, expressed using a bounded forward orbit. -/
def filledJulia (c : ℂ) : Set ℂ :=
  {w | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M}

/-- Removing a finite initial part of an orbit preserves boundedness. -/
theorem bounded_orbit_apply_iff (f : ℂ → ℂ) (w : ℂ) :
    (∃ M : ℝ, ∀ n : ℕ, ‖f^[n] (f w)‖ ≤ M) ↔
      ∃ M : ℝ, ∀ n : ℕ, ‖f^[n] w‖ ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max ‖w‖ M, ?_⟩
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [iterate_succ_apply]
      exact (hM n).trans (le_max_right _ _)
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => by simpa only [← iterate_succ_apply] using hM (n + 1)⟩

theorem bounded_orbit_iterate_iff (f : ℂ → ℂ) (w : ℂ) (k : ℕ) :
    (∃ M : ℝ, ∀ n : ℕ, ‖f^[n] (f^[k] w)‖ ≤ M) ↔
      ∃ M : ℝ, ∀ n : ℕ, ‖f^[n] w‖ ≤ M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', bounded_orbit_apply_iff, ih]

theorem iterate_mem_filledJulia_iff (c w : ℂ) (k : ℕ) :
    (Tantibar c)^[k] w ∈ filledJulia c ↔ w ∈ filledJulia c :=
  bounded_orbit_iterate_iff (Tantibar c) w k

/-- The heights having an escaping representative in a repelling half-plane. -/
def EscapingHeight (c : ℂ) (Ψ : ℂ → ℂ) (R t : ℝ) : Prop :=
  ∃ ξ : ℂ, ξ.re < -R ∧ ξ.im = t ∧ Ψ ξ ∉ filledJulia c

end Submission.Obl.root_repelling_loop_nonzero_height_band
