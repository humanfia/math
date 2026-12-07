import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Defs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1M
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1L2b

/-!
# The `L²` difference inequality (vector version of o071 CoreB1 `l2_diff`)

The helpers are in `Sys/B1L2a.lean` (the estimate in a chart: integration by parts of the
principal part of the difference, absorption of the first-order terms) and `Sys/B1L2b.lean`
(the bounds on `M` and the assembly `B1L2.l2_main` for a fixed bound `R` of the low energies);
here the constant is made a monotone function of the low energies with `B1.env`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M) {N : ℕ}

/-- The `L²` difference inequality for two regularized flows. -/
theorem l2_diff (hd : 0 < d) (P : QOp A N) (hP : P.Compatible) :
    ∃ C : ℝ → ℝ, Monotone C ∧ ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ∀ u v : Fin N → M → ℝ, (∀ α, A.Smooth (u α)) → (∀ α, A.Smooth (v α)) →
    2 * ∑ α, A.integral ((u α - v α) * (A.Gr P ε u α - A.Gr P δ v α)) ≤
      C (max (A.venergy (n₀ d) u) (A.venergy (n₀ d) v)) *
        (∑ α, A.integral ((u α - v α) ^ 2) + ε + δ) := by
  choose c hc using fun n : ℕ => B1L2.l2_main A hd P hP (n : ℝ)
  refine ⟨B1.env c, B1.env_mono c, ?_⟩
  intro ε δ hε hε1 hδ hδ1 u v hu hv
  set q := max (A.venergy (n₀ d) u) (A.venergy (n₀ d) v) with hq_def
  have hq : q ≤ (⌈q⌉₊ : ℝ) := Nat.le_ceil q
  have hRu : A.venergy (n₀ d) u ≤ (⌈q⌉₊ : ℝ) := (le_max_left _ _).trans hq
  have hRv : A.venergy (n₀ d) v ≤ (⌈q⌉₊ : ℝ) := (le_max_right _ _).trans hq
  have key := hc ⌈q⌉₊ hε hε1 hδ hδ1 u v hu hv hRu hRv
  have hW : 0 ≤ ∑ α, A.integral ((u α - v α) ^ 2) + ε + δ := by
    have : 0 ≤ ∑ α, A.integral ((u α - v α) ^ 2) :=
      Finset.sum_nonneg fun α _ => B1.int_sq_nonneg A (fun x => u α x - v α x)
    linarith
  exact key.trans (mul_le_mul_of_nonneg_right (B1.env_ge c q) hW)

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
