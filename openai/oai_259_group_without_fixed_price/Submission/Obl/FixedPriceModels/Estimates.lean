import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The analytic estimate in the random expansion argument -/

namespace Submission.Obl.FixedPriceModels

open Filter

/-- There is a sufficiently small positive expansion scale for any fixed constant. -/
theorem exists_small_alpha (K : ℝ) (hK : 0 ≤ K) :
    ∃ α : ℝ, 0 < α ∧ α < 1 / 200 ∧ K * α ^ 3 < 1 / 2 := by
  let α : ℝ := min (1 / 400) (1 / (4 * (K + 1)))
  have hden : 0 < 4 * (K + 1) := by positivity
  have hα : 0 < α := lt_min (by norm_num) (by positivity)
  have hleft : α ≤ 1 / 400 := min_le_left _ _
  have hright : α ≤ 1 / (4 * (K + 1)) := min_le_right _ _
  have hαone : α ≤ 1 := by linarith
  have hαsq : α ^ 2 ≤ 1 := pow_le_one₀ hα.le hαone
  have hαcube : α ^ 3 ≤ α := by
    calc
      α ^ 3 = α * α ^ 2 := by ring
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left hαsq hα.le
      _ = α := mul_one α
  have hprod : K * α < 1 / 4 := by
    have hmul := (le_div_iff₀ hden).mp hright
    nlinarith
  refine ⟨α, hα, by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left hαcube hK
  linarith

/-- Summing the expansion failure bounds over every allowed size still tends to zero.
The sets of allowed sizes may vary arbitrarily with the model size. -/
theorem expansion_sum_tendsto_zero (K α : ℝ) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hq : K * α ^ 3 < 1) (S : ℕ → Finset ℕ)
    (hS : ∀ n s, s ∈ S n → 0 < s ∧ (s : ℝ) ≤ α * (n : ℝ)) :
    Tendsto (fun n : ℕ => ∑ s ∈ S n, (K * ((s : ℝ) / (n : ℝ)) ^ 3) ^ s)
      atTop (nhds 0) := by
  classical
  let f (n s : ℕ) : ℝ :=
    if s ∈ S n then (K * ((s : ℝ) / (n : ℝ)) ^ 3) ^ s else 0
  have hgeom : Summable (fun s : ℕ => (K * α ^ 3) ^ s) :=
    summable_geometric_of_lt_one (by positivity) hq
  have hnonneg (n s : ℕ) : 0 ≤ f n s := by
    dsimp [f]
    split_ifs <;> positivity
  have hpoint (s : ℕ) : Tendsto (fun n => f n s) atTop (nhds 0) := by
    by_cases hs : s = 0
    · subst s
      have hnmem (n : ℕ) : 0 ∉ S n := by
        intro hm
        exact (Nat.lt_irrefl 0) (hS n 0 hm).1
      simpa only [f, if_neg (hnmem _)] using (tendsto_const_nhds (x := (0 : ℝ)))
    · have hraw : Tendsto
          (fun n : ℕ => (K * ((s : ℝ) / (n : ℝ)) ^ 3) ^ s) atTop (nhds 0) := by
        have ht := ((tendsto_const_nhds (x := K)).mul
          ((tendsto_const_div_atTop_nhds_zero_nat (s : ℝ)).pow 3)).pow s
        simpa [hs] using ht
      apply squeeze_zero (fun n => hnonneg n s) (fun n => ?_) hraw
      dsimp [f]
      split_ifs
      · exact le_rfl
      · positivity
  have hbound (n s : ℕ) : ‖f n s‖ ≤ (K * α ^ 3) ^ s := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg n s)]
    by_cases hmem : s ∈ S n
    · obtain ⟨hspos, hsize⟩ := hS n s hmem
      have hnpos : 0 < n := by
        by_contra hn
        have hnzero : n = 0 := by omega
        subst n
        have hsreal : (0 : ℝ) < s := Nat.cast_pos.mpr hspos
        simp only [Nat.cast_zero, mul_zero] at hsize
        linarith
      have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
      have hratio := (div_le_iff₀ hnreal).mpr hsize
      have hratio0 : (0 : ℝ) ≤ (s : ℝ) / n := by positivity
      have hbase := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio0 hratio 3) hK
      simpa only [f, if_pos hmem] using
        pow_le_pow_left₀ (mul_nonneg hK (pow_nonneg hratio0 3)) hbase s
    · simp only [f, if_neg hmem]
      positivity
  have hlim := tendsto_tsum_of_dominated_convergence hgeom hpoint
    (Eventually.of_forall hbound)
  have heq (n : ℕ) : (∑' s, f n s) =
      ∑ s ∈ S n, (K * ((s : ℝ) / (n : ℝ)) ^ 3) ^ s := by
    rw [tsum_eq_sum (s := S n) (fun s hs => by simp [f, hs])]
    exact Finset.sum_congr rfl (fun s hs => by simp [f, hs])
  simpa only [heq, tsum_zero] using hlim

end Submission.Obl.FixedPriceModels
