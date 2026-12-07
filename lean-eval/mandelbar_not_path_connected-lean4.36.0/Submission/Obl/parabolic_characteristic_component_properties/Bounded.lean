import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Basin

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_properties

lemma escape_step {c w : ℂ} (hw : ‖c‖ + 2 ≤ ‖w‖) :
    ‖w‖ + 1 ≤ ‖Tantibar c w‖ := by
  have h2 : 2 ≤ ‖w‖ := by linarith [norm_nonneg c]
  have hp := mul_nonneg (norm_nonneg w) (sub_nonneg.mpr h2)
  have hb := Submission.Seed.Mandelbar.norm_sq_sub_norm_le_norm_tantibar c w
  nlinarith

lemma linear_escape {c w : ℂ} (hw : ‖c‖ + 2 ≤ ‖w‖) (n : ℕ) :
    ‖w‖ + n ≤ ‖(Tantibar c)^[n] w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hcur : ‖c‖ + 2 ≤ ‖(Tantibar c)^[n] w‖ :=
        hw.trans ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans ih)
      have hs := escape_step hcur
      rw [Function.iterate_succ_apply']
      push_cast
      linarith

lemma norm_le_of_mem_basin {c z w : ℂ} (hw : w ∈ basin (returnMap c) z) :
    ‖w‖ ≤ ‖c‖ + 2 := by
  by_contra hn
  have hn' : ‖c‖ + 2 ≤ ‖w‖ := (lt_of_not_ge hn).le
  obtain ⟨M, hM⟩ := (isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun n : ℕ => (returnMap c)^[n] w) hw))
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have h1 := hM ((returnMap c)^[n] w) (mem_range_self n)
  rw [returnMap_iterate] at h1
  have h2 := linear_escape hn' (10 * n)
  push_cast at h2
  nlinarith [norm_nonneg w, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma isBounded_basin (c z : ℂ) : Bornology.IsBounded (basin (returnMap c) z) :=
  isBounded_iff_forall_norm_le.mpr ⟨‖c‖ + 2, fun _ hw => norm_le_of_mem_basin hw⟩

lemma norm_iterate_le_of_mem_basin {c z w : ℂ} (hw : w ∈ basin (returnMap c) z) (n : ℕ) :
    ‖(returnMap c)^[n] w‖ ≤ ‖c‖ + 2 :=
  norm_le_of_mem_basin ((iterate_mem_basin_iff _ _ _ _).mpr hw)

end Submission.Obl.parabolic_characteristic_component_properties
