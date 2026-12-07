import Submission.Port.RealIrreducible
import Submission.Obl.nonsymmetric_parabolic_five_witness.Geometry
import Submission.Obl.nonsymmetric_parabolic_five_witness.Convergence

open Function Filter
open LeanEval.ComplexAnalysis
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Submission.Obl.nonsymmetric_parabolic_five_witness

theorem witness_of_entry {c z : ℂ}
    (hc : ‖c - cCenter‖ ≤ radius) (hz : ‖z - zCenter‖ ≤ 2 * radius)
    (hp5 : (Tantibar c)^[5] z = z) (hm : Complex.normSq (jet c z 5).a = 1)
    (hnonsym : (c ^ 3).im ≠ 0) (hnotfixed : Tantibar c z ≠ z)
    (hentry : ‖(jet c z 10).b * ((Tantibar c)^[250] c - z) + 1 / 28‖ ≤ 1 / 1000) :
    ∃ c z : ℂ, (c ^ 3).im ≠ 0 ∧ Injective (fun n : ℕ => (Tantibar c)^[n] 0) ∧
      (Tantibar c)^[5] z = z ∧
      (∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z) ∧
      deriv ((Tantibar c)^[10]) z = 1 ∧ deriv (deriv ((Tantibar c)^[10])) z ≠ 0 ∧
      Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z) := by
  have hp10 : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 by rfl, iterate_add_apply, hp5, hp5]
  have ha10 := jet_ten_slope_of_five c z hp5 hm
  obtain ⟨hb, htaylor⟩ := jet_certificate (c := c) (z := z) hc hz
  change ‖(jet c z 10).b - (⟨-762, -14⟩ : ℂ)‖ ≤ 1 at hb
  change TaylorBound c z 10 (1 / 10000) 500000 at htaylor
  have hbmin := quadratic_coefficient_lower hb
  have hbn : (jet c z 10).b ≠ 0 := norm_pos_iff.mp (by linarith)
  have hF : ∀ w : ℂ, ‖w‖ ≤ 1 / 10000 →
      ‖(Tantibar c)^[10] (z + w) - z - w - (jet c z 10).b * w ^ 2‖ ≤
        500000 * ‖w‖ ^ 3 := by
    intro w hw
    have h := htaylor w hw
    have htwist : (conj : ℂ → ℂ)^[10] w = w := by
      simp [iterate_succ_apply]
    simpa only [jet_value, ha10, hp10, one_mul, htwist] using h
  obtain ⟨ht, hi⟩ := return_petal_convergence (F := (Tantibar c)^[10])
    (z := z) (b := (jet c z 10).b) (w := (Tantibar c)^[250] c) hbmin hF hentry
  have horbit : Injective (fun n : ℕ => (Tantibar c)^[n] 0) := by
    apply injective_orbit_of_sparse
    simpa only [critical_tail_eq] using hi
  have ht10 : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] c) atTop (𝓝 z) := by
    have heq : (fun n : ℕ => ((Tantibar c)^[10])^[n] ((Tantibar c)^[250] c)) =
        (fun n : ℕ => (Tantibar c)^[10 * (n + 25)] c) := by
      funext n
      rw [← iterate_mul, ← iterate_add_apply]
      congr 1
    rw [heq] at ht
    exact (tendsto_add_atTop_iff_nat 25).mp ht
  refine ⟨c, z, hnonsym, horbit, hp5, exact_period_five hp5 hnotfixed, ?_, ?_,
    tendsto_five_of_ten hp5 ht10⟩
  · rw [deriv_ten, ha10]
  · rw [deriv_deriv_ten]
    exact mul_ne_zero (by norm_num) hbn

end Submission.Obl.nonsymmetric_parabolic_five_witness
