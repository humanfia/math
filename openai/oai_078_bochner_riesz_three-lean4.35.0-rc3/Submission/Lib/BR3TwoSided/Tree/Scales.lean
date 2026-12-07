/- Adapted from: here:o161

Promoted from this tree's accepted o011, `Submission/Obl/br3_rw_regularize/Scales.lean`,
for the retained two-sided regularization used by o161 and o168.
-/

import Mathlib

namespace Submission.Lib.BR3TwoSided.Tree

open Filter
open scoped Topology

/-- A polynomial block loss is dominated by an arbitrarily small exponential. -/
theorem exists_block_length (t : ℝ) (ht : 0 < t) :
    ∃ N : ℕ, 0 < N ∧
      2 * (((2 * N + 1 : ℕ) : ℝ) ^ 2) ≤ ((2 : ℝ) ^ N) ^ t := by
  let r : ℝ := 2 ^ t
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) ht
  have hlim : Tendsto (fun n : ℕ => 18 * ((n : ℝ) ^ 2 / r ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2 hr).const_mul 18
  have hev : ∀ᶠ n : ℕ in atTop, 18 * ((n : ℝ) ^ 2 / r ^ n) < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN, hbig⟩ := ((eventually_gt_atTop (0 : ℕ)).and hev).exists
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : 0 < r ^ N := pow_pos (lt_trans (by norm_num) hr) N
  have hbound : 18 * (N : ℝ) ^ 2 ≤ r ^ N := by
    apply le_of_lt
    have hbig' : (18 * (N : ℝ) ^ 2) / r ^ N < 1 := by
      simpa only [mul_div_assoc] using hbig
    simpa only [one_mul] using (div_lt_iff₀ hpow).mp hbig'
  refine ⟨N, hN, ?_⟩
  calc
    2 * (((2 * N + 1 : ℕ) : ℝ) ^ 2) ≤ 18 * (N : ℝ) ^ 2 := by
      push_cast
      have hsq : (2 * (N : ℝ) + 1) ^ 2 ≤ (3 * (N : ℝ)) ^ 2 := by
        gcongr
        linarith
      nlinarith
    _ ≤ r ^ N := hbound
    _ = ((2 : ℝ) ^ N) ^ t := Real.rpow_pow_comm (by norm_num) t N

/-- The first block grid whose mesh is at most one quarter of the separation. -/
theorem exists_block_scale (N : ℕ) (hN : 0 < N) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ4 : ρ < 4) :
    ∃ n : ℕ, 0 < n ∧ 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 ∧
      ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) := by
  let a : ℝ := 2 ^ N
  have ha : 1 < a := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hN)
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  have hex : ∃ n : ℕ, 1 / a ^ n ≤ ρ / 4 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ρ / 4)
      ((div_lt_one ha0).mpr ha : 1 / a < 1)
    exact ⟨n, le_of_lt (by simpa [one_div, inv_pow] using hn)⟩
  let n := Nat.find hex
  have hn : 1 / a ^ n ≤ ρ / 4 := Nat.find_spec hex
  have hn0 : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    simp only [this, pow_zero, div_one] at hn
    linarith
  refine ⟨n, hn0, ?_, ?_⟩
  · simpa only [a, pow_mul] using hn
  · have hprev : ¬ 1 / a ^ (n - 1) ≤ ρ / 4 :=
      Nat.find_min hex (by omega : n - 1 < n)
    simpa only [a, pow_mul] using lt_of_not_ge hprev

/-- Choose blocks and a mesh so that the simultaneous pruning loss is at most `ρ ^ (-ε)`. -/
theorem exists_regularization_scales (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∃ n : ℕ,
        1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 ∧
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) ∧
        ρ ^ ε * 9 * (2 * (((2 * N + 1 : ℕ) : ℝ) ^ 2)) ^ n ≤ 1 := by
  let t : ℝ := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨N, hN, hCN⟩ := exists_block_length t ht
  let a : ℝ := 2 ^ N
  let C : ℝ := 2 * (((2 * N + 1 : ℕ) : ℝ) ^ 2)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  let d : ℝ := 1 / (9 * (4 * a) ^ t)
  have hd : 0 < d := by dsimp [d]; positivity
  let ρ₀ : ℝ := min 1 (d ^ t⁻¹)
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos hd _)
  refine ⟨N, hN, ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall
  have hρ1 : ρ < 1 := hρsmall.trans_le (min_le_left _ _)
  obtain ⟨n, hn, hlo, hhi⟩ := exists_block_scale N hN ρ hρ (by linarith)
  refine ⟨n, hlo, hhi, ?_⟩
  have hρpow : ρ ^ t ≤ d := by
    calc
      ρ ^ t ≤ (d ^ t⁻¹) ^ t := Real.rpow_le_rpow hρ.le
        (hρsmall.trans_le (min_le_right _ _)).le ht.le
      _ = d := Real.rpow_inv_rpow hd.le ht.ne'
  have hmesh : ρ * a ^ n ≤ 4 * a := by
    have hhi' : ρ / 4 < 1 / a ^ (n - 1) := by
      simpa only [a, pow_mul] using hhi
    have hprod : ρ * a ^ (n - 1) < 4 := by
      have h := (lt_div_iff₀ (pow_pos ha0 (n - 1))).mp hhi'
      nlinarith
    have hp : a ^ n = a ^ (n - 1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    calc
      ρ * a ^ n = (ρ * a ^ (n - 1)) * a := by rw [hp]; ring
      _ ≤ 4 * a := mul_le_mul_of_nonneg_right hprod.le ha0.le
  have hmid : ρ ^ t * C ^ n ≤ (4 * a) ^ t := by
    calc
      ρ ^ t * C ^ n ≤ ρ ^ t * (a ^ t) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0 hCN n)
          (Real.rpow_nonneg hρ.le t)
      _ = (ρ * a ^ n) ^ t := by
        rw [Real.rpow_pow_comm ha0.le t n, Real.mul_rpow hρ.le (pow_nonneg ha0.le n)]
      _ ≤ (4 * a) ^ t := Real.rpow_le_rpow (by positivity) hmesh ht.le
  change ρ ^ ε * 9 * C ^ n ≤ 1
  calc
    ρ ^ ε * 9 * C ^ n = (9 * ρ ^ t) * (ρ ^ t * C ^ n) := by
      rw [show ε = t + t by dsimp [t]; ring, Real.rpow_add hρ]
      ring
    _ ≤ (9 * d) * (4 * a) ^ t :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρpow (by norm_num)) hmid
        (by positivity) (by positivity)
    _ = 1 := by
      dsimp [d]
      have hne : (4 * a) ^ t ≠ 0 := ne_of_gt (by positivity)
      field_simp

end Submission.Lib.BR3TwoSided.Tree
