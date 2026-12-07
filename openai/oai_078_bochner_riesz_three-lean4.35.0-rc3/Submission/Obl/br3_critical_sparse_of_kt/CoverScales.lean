import Submission.Obl.br3_critical_sparse_of_kt.Grid

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset Filter
open scoped Topology

theorem content_cover_scales (κ : ℝ) (hκ : 0 < κ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∃ n : ℕ, 4 ≤ n ∧ ρ ≤ scale 1 n ∧ scale 1 n ≤ 2 * ρ ∧
        ((Icc 4 n).card : ℝ) ≤ ρ ^ (-κ) := by
  let b : ℝ := 2 ^ κ
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hκ
  have hlim : Tendsto (fun n : ℕ => 2 * ((n : ℝ) / b ^ n)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).const_mul 2
  have hsmall : ∀ᶠ n : ℕ in atTop, 2 * ((n : ℝ) / b ^ n) < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ b ^ n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall] with n hn hh
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < b ^ n := pow_pos (by linarith) n
    have hh' : (2 * (n : ℝ)) / b ^ n < 1 := by simpa only [mul_div_assoc] using hh
    have hh'' := (div_lt_one hp).mp hh'
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let D : ℝ := scale 1 (N + 4) / 2
  refine ⟨D, div_pos (scale_pos 1 (N + 4)) (by norm_num), ?_⟩
  intro ρ hρ hρD
  have hρ1 : ρ ≤ 1 := by
    have hh : ρ < scale 1 (N + 4) / 2 := hρD
    linarith [scale_le_one 1 (N + 4)]
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hρ).mpr hρ1)
    (by norm_num : (1 : ℝ) < 2)
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hρh : ρ ≤ scale 1 n := by
    unfold scale
    simp only [Nat.one_mul]
    apply (le_div_iff₀ hp).mpr
    have hh := (le_div_iff₀ hρ).mp hn
    nlinarith
  have hhρ : scale 1 n < 2 * ρ := by
    unfold scale
    simp only [Nat.one_mul]
    apply (div_lt_iff₀ hp).mpr
    have hh := (div_lt_iff₀ hρ).mp hn'
    rw [pow_succ] at hh
    nlinarith
  have hlarge : N + 4 < n := by
    by_contra hnot
    have hh := scale_antitone 1 (le_of_not_gt hnot)
    have hρD' : 2 * ρ < scale 1 (N + 4) := by
      change ρ < scale 1 (N + 4) / 2 at hρD
      linarith
    linarith
  refine ⟨n, by omega, hρh, hhρ.le, ?_⟩
  have hcard : (Icc 4 n).card ≤ n + 1 := by
    calc
      _ ≤ (range (n + 1)).card := card_le_card (by
        intro k hk
        have hh := mem_Icc.mp hk
        exact mem_range.mpr (by omega))
      _ = _ := card_range _
  calc
    _ ≤ (n : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ b ^ n := hN n (by omega)
    _ = ((2 : ℝ) ^ n) ^ κ := Real.rpow_pow_comm (by norm_num) κ n
    _ ≤ (1 / ρ) ^ κ := Real.rpow_le_rpow (by positivity) hn hκ.le
    _ = ρ ^ (-κ) := by
      rw [Real.div_rpow zero_le_one hρ.le, Real.one_rpow, Real.rpow_neg hρ.le, one_div]

end Submission.Obl.br3_critical_sparse_of_kt
