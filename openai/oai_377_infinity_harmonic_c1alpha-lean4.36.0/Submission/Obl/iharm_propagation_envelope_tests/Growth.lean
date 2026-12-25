import Submission.Obl.iharm_propagation_envelope_tests.Basic
import Submission.Obl.iharm_quadratic_envelopes_limit.Growth

namespace Submission.Obl.iharm_propagation_envelope_tests

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Logarithmic growth is uniformly subquadratic on bounded time sets. -/
theorem Growth.subquadratic {v : E × ℝ → ℝ} (hg : Growth v) : Subquadratic v univ := by
  obtain ⟨G, hG, hg⟩ := hg
  intro ε hε B
  obtain ⟨A, hA, ha⟩ := iharm_quadratic_envelopes_limit.boxGrowth_uniform_majorant
    (E := E) G B ε hG.le hε
  exact ⟨A, hA, fun x t _ ht => ha v hg x t ht⟩

/-- A bounded time-linear sandwich preserves subquadratic spatial growth. -/
theorem Subquadratic.sandwich {v W : E × ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (hv : Subquadratic v univ) (hc : 0 ≤ c)
    (hW : ∀ z : E × ℝ, z.2 ∈ I → v z - c * |z.2| ≤ W z ∧ W z ≤ v z) :
    Subquadratic W I := by
  intro ε hε B
  obtain ⟨A, hA, ha⟩ := hv ε hε B
  refine ⟨A + c * |B|, by positivity, ?_⟩
  intro x t ht hB
  obtain ⟨hlo, hhi⟩ := hW (x, t) ht
  have hb := ha x t (mem_univ _) hB
  have htB : |t| ≤ |B| := hB.trans (le_abs_self B)
  rw [abs_le] at hb ⊢
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left htB hc]
  · linarith [mul_nonneg hc (abs_nonneg B)]

end Submission.Obl.iharm_propagation_envelope_tests
