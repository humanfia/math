import Mathlib

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- The true global share and compact cuts fit the original producer's
small-exception allowance; the atlas size never occurs in this budget. -/
theorem coarse_cut_budget {N α κ : ℝ} {base share compact : ENNReal}
    (hN : 1 ≤ N) (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hκcap : κ ≤ N^α)
    (hlarge : 2 ≤ N^(20*α))
    (hbase : base ≤ ENNReal.ofReal (N^(-100*α)))
    (hshare : share ≤ (⌈κ*N^α⌉₊ : ENNReal)*ENNReal.ofReal (N^(-1000*α)))
    (hcompact : compact ≤ ENNReal.ofReal (N^(-1000*α))) :
    base+share+compact ≤ 2*ENNReal.ofReal (N^(-80*α)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hp : 1 ≤ N^(2*α) := Real.one_le_rpow hN (by positivity)
  have hceil : (⌈κ*N^α⌉₊ : ℝ) ≤ 2*N^(2*α) := by
    have hh := (Nat.ceil_lt_add_one (mul_nonneg hκ (Real.rpow_nonneg hN0.le α))).le
    have hm : κ*N^α ≤ N^(2*α) := by
      calc
        _ ≤ N^α*N^α := mul_le_mul_of_nonneg_right hκcap (by positivity)
        _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
    linarith
  have hpow : N^(2*α)*N^(-1000*α) = N^(-998*α) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hdec : N^(-998*α) ≤ N^(-100*α) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hc : N^(-1000*α) ≤ N^(-100*α) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hs : share ≤ 2*ENNReal.ofReal (N^(-100*α)) := by
    calc
      _ ≤ ENNReal.ofReal (2*N^(2*α))*ENNReal.ofReal (N^(-1000*α)) :=
        hshare.trans (mul_le_mul' (by exact_mod_cast ENNReal.ofReal_le_ofReal hceil) le_rfl)
      _ = ENNReal.ofReal (2*N^(-998*α)) := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_assoc,hpow]
      _ ≤ ENNReal.ofReal (2*N^(-100*α)) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdec (by norm_num))
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  have hsum : base+share+compact ≤ 4*ENNReal.ofReal (N^(-100*α)) := by
    have hh := add_le_add (add_le_add hbase hs) (hcompact.trans (ENNReal.ofReal_le_ofReal hc))
    convert hh using 1 <;> ring
  have hmargin : 4*N^(-100*α) ≤ 2*N^(-80*α) := by
    have hh := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hN0.le (-100*α))
    rw [← Real.rpow_add hN0] at hh
    have he : 20*α+ -100*α = -80*α := by ring
    rw [he] at hh
    linarith
  apply hsum.trans
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hmargin

end Submission.Obl.k4_profile_adapted_degree_reduction
