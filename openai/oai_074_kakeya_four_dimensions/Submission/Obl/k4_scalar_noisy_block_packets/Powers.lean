import Submission.Obl.k4_scalar_noisy_block_packets.Interface
import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_scalar_noisy_block_packets

open MeasureTheory Set Filter
open scoped ENNReal

theorem subpower_add_one {N K : ℕ → ℝ} (hN : ∀ k, 1 ≤ N k)
    (hNt : Tendsto N atTop atTop) (hK : Subpower N K) :
    Subpower N (fun k => K k + 1) := by
  refine ⟨fun k => by linarith [hK.1 k], ?_⟩
  intro ε hε
  have he := k4_profile_density_bounds.eventually_subpower_mul_rpow_lt hN hNt hK.1 hK.2
    1 (a := 0) (b := ε) hε (A := 2) (by norm_num)
  filter_upwards [he] with k hk
  simp only [pow_one, Real.rpow_zero, mul_one] at hk
  linarith [hK.1 k]

/-- Finitely many exceptional initial values can be absorbed in a polynomial bound. -/
theorem subpower_global_bound {N K : ℕ → ℝ} (hN : ∀ k, 2 ≤ N k)
    (hK : Subpower N K) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ k, K k ≤ N k ^ (q : ℝ) := by
  classical
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hK.2 1 zero_lt_one)
  obtain ⟨q, hq⟩ := exists_nat_gt (max (1 : ℝ) (∑ k ∈ Finset.range k₀, K k))
  have hq1 : 1 ≤ q := by exact_mod_cast (le_max_left _ _).trans hq.le
  refine ⟨q, hq1, fun k => ?_⟩
  rw [Real.rpow_natCast]
  by_cases hk : k₀ ≤ k
  · have hn := hk₀ k hk
    rw [Real.rpow_one] at hn
    exact hn.trans (le_self_pow₀ (by linarith [hN k]) (by omega))
  · have hsum : K k ≤ ∑ i ∈ Finset.range k₀, K i :=
      Finset.single_le_sum (fun i _ => by linarith [hK.1 i]) (Finset.mem_range.2 (by omega))
    calc
      K k ≤ (q : ℝ) := hsum.trans ((le_max_right _ _).trans hq.le)
      _ ≤ (2 : ℝ) ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
      _ ≤ N k ^ q := pow_le_pow_left₀ (by norm_num) (hN k) q

/-- One fixed positive power pays for the width and common-block losses. -/
theorem direct_power_budget {N d s m C₀ ε δ h c : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hδh : δ + h ≤ ε) (hδε : 2 * δ ≤ ε)
    (hc : c ≤ N ^ (C₀ + δ)) :
    N ^ (-m) / N ^ ε ≤ 1 ∧ 1 ≤ N ^ ε ∧
    N ^ (-ε) ≤ (N ^ h)⁻¹ ∧
    c * (N ^ (-s)) ^ d / N ^ ε ≤ N ^ (-(d * s - C₀)) / N ^ δ ∧
    N ^ (-ε) * N ^ h ≤ N ^ (-δ) := by
  have hNpos : 0 < N := by linarith
  have hwidth : N ^ (-m) / N ^ ε ≤ 1 := by
    rw [← Real.rpow_sub hNpos]
    calc
      N ^ (-m - ε) ≤ N ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = 1 := Real.rpow_zero N
  refine ⟨hwidth, Real.one_le_rpow hN hε.le, ?_, ?_, ?_⟩
  · rw [← Real.rpow_neg hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  · calc
      c * (N ^ (-s)) ^ d / N ^ ε ≤
          N ^ (C₀ + δ) * (N ^ (-s)) ^ d / N ^ ε := by
        gcongr
      _ = N ^ (C₀ + δ - s * d - ε) := by
        rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_sub hNpos]
        congr 1
        ring
      _ ≤ N ^ (-(d * s - C₀)) / N ^ δ := by
        rw [← Real.rpow_sub hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)
  · rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

end Submission.Obl.k4_scalar_noisy_block_packets
