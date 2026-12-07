import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Defs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1M
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1E5

/-!
# The energy inequality along the regularized vector field (vector version of o071 CoreB1 `energy_ineq`)

The helper lemmas are in `Sys/B1E1.lean` … `Sys/B1E5.lean` (namespace `Sys.B1E`):
`B1E.regularized_energy_bound` gives, for every bound `R` of the low-order energy, a constant
`C R` with `vdenergy n u (Gr P ε u) ≤ C R * (1 + venergy n u)`; the monotone envelope
`B1.env` of these constants (taken at the integers) gives the monotone function of the
statement.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M) {N : ℕ}

/-- The energy inequality along the regularized vector field. -/
theorem energy_ineq (hd : 0 < d) (P : QOp A N) (hP : P.Compatible) (n : ℕ) (hn : n₀ d ≤ n) :
    ∃ C : ℝ → ℝ, Monotone C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ u : Fin N → M → ℝ,
      (∀ α, A.Smooth (u α)) →
      A.vdenergy n u (A.Gr P ε u) ≤ C (A.venergy (max (n - 1) (n₀ d)) u) * (1 + A.venergy n u) := by
  choose c hc using fun K : ℕ => B1E.regularized_energy_bound A hd P hP n hn (K : ℝ)
  refine ⟨B1.env c, B1.env_mono c, ?_⟩
  intro ε hε hε1 u hu
  have hR : A.venergy (max (n - 1) (n₀ d)) u ≤
      (⌈A.venergy (max (n - 1) (n₀ d)) u⌉₊ : ℝ) := Nat.le_ceil _
  have hb := (hc ⌈A.venergy (max (n - 1) (n₀ d)) u⌉₊).2 hε hε1 u hu hR
  exact hb.trans (mul_le_mul_of_nonneg_right (B1.env_ge c _) (by
    have := B1E.venergy_nonneg A n u
    linarith))

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
