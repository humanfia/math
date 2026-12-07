import Submission.Port.RealIrreducible
import Submission.Obl.exterior_parametrization_saturation_bound.Green

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.exterior_parametrization_saturation_bound

/-- Bounded return iterates force the degree-two escape rate to vanish. -/
lemma escapeRate_eq_zero_of_bounded_return {c w : ℂ}
    (hb : ∃ R : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[10 * n] w‖ ≤ R) :
    escapeRate c w = 0 := by
  obtain ⟨R, hR⟩ := hb
  let M := Real.log (max 1 R) + Real.log (1 + ‖c‖)
  have hbound (n : ℕ) : escapeRate c w ≤ M / ((2 : ℝ) ^ 10) ^ n := by
    apply (le_div_iff₀ (by positivity : 0 < ((2 : ℝ) ^ 10) ^ n)).mpr
    rw [mul_comm, ← pow_mul, ← escapeRate_iterate]
    apply (escapeRate_le_logSize c _).trans
    exact add_le_add
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (max_le_max le_rfl (hR n))) le_rfl
  have hz : Tendsto (fun n : ℕ => M / ((2 : ℝ) ^ 10) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2 ^ 10))
  exact le_antisymm (ge_of_tendsto hz (Eventually.of_forall hbound))
    (escapeRate_nonneg c w)

/-- A bounded open invariant set contains a disk of zero escape rate. -/
theorem exists_escapeRate_zero_disk {c : ℂ} {U : Set ℂ}
    (hUn : U.Nonempty) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUm : MapsTo ((LeanEval.ComplexAnalysis.Tantibar c)^[10]) U U) :
    ∃ (a : ℂ) (ε : ℝ), 0 < ε ∧ ∀ v : ℂ, ‖v - a‖ < ε → escapeRate c v = 0 := by
  obtain ⟨a, ha⟩ := hUn
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds ha)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hUb
  refine ⟨a, ε, hε, fun v hv => ?_⟩
  have hvU : v ∈ U := hb (by simpa only [Metric.mem_ball, dist_eq_norm] using hv)
  apply escapeRate_eq_zero_of_bounded_return
  refine ⟨R, fun n => ?_⟩
  simpa only [← Function.iterate_mul] using hR _ (hUm.iterate n hvU)

end Submission.Obl.exterior_parametrization_saturation_bound
