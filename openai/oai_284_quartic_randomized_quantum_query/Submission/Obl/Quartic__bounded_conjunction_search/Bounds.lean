import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Quartic__bounded_conjunction_search

theorem ceil_sqrt_succ_le (k : ℕ) (hk : 1 ≤ k) :
    (Nat.ceil (Real.sqrt (k + 1 : ℝ)) : ℝ) ≤ 3 * Real.sqrt (k : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity)
  have hn := Real.sqrt_nonneg (k : ℝ)
  have h1 : 1 ≤ Real.sqrt (k : ℝ) := by nlinarith
  have hsp := Real.sq_sqrt (show (0 : ℝ) ≤ (k + 1 : ℝ) by positivity)
  have hnp := Real.sqrt_nonneg (k + 1 : ℝ)
  have h2 : Real.sqrt (k + 1 : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by nlinarith
  have hc := Nat.ceil_lt_add_one hnp
  linarith

theorem total_cost (K L k d a q Q : ℕ) (hk : 1 ≤ k)
    (hq : q ≤ K * (2 * d + 1) * Nat.ceil (Real.sqrt ((k + 1 : ℕ) : ℝ)) * 2)
    (hQ : Q ≤ L * a * (q + 1)) :
    (Q : ℝ) ≤ (L * (12 * K + 1) + 1 : ℕ) * (d + 1 : ℝ) *
      Real.sqrt (k : ℝ) * (a + 1 : ℝ) := by
  have hs : 1 ≤ Real.sqrt (k : ℝ) := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity)
    have := Real.sqrt_nonneg (k : ℝ)
    nlinarith
  have hceil : (Nat.ceil (Real.sqrt ((k + 1 : ℕ) : ℝ)) : ℝ) ≤
      3 * Real.sqrt (k : ℝ) := by simpa using ceil_sqrt_succ_le k hk
  have hqr : (q : ℝ) ≤ (K : ℝ) * (2 * (d : ℝ) + 1) *
      (Nat.ceil (Real.sqrt ((k + 1 : ℕ) : ℝ)) : ℝ) * 2 := by exact_mod_cast hq
  have hq1 : (q : ℝ) + 1 ≤ (12 * (K : ℝ) + 1) * (d + 1 : ℝ) *
      Real.sqrt (k : ℝ) := by
    calc
      (q : ℝ) + 1 ≤ (K : ℝ) * (2 * (d : ℝ) + 1) *
          (Nat.ceil (Real.sqrt ((k + 1 : ℕ) : ℝ)) : ℝ) * 2 + 1 := by linarith
      _ ≤ (K : ℝ) * (2 * (d + 1 : ℝ)) * (3 * Real.sqrt (k : ℝ)) * 2 + 1 := by
        gcongr; linarith
      _ = 12 * (K : ℝ) * (d + 1 : ℝ) * Real.sqrt (k : ℝ) + 1 := by ring
      _ ≤ 12 * (K : ℝ) * (d + 1 : ℝ) * Real.sqrt (k : ℝ) +
          (d + 1 : ℝ) * Real.sqrt (k : ℝ) := by gcongr; nlinarith
      _ = _ := by ring
  have hQr : (Q : ℝ) ≤ (L : ℝ) * (a : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hQ
  calc
    (Q : ℝ) ≤ (L : ℝ) * (a : ℝ) * ((q : ℝ) + 1) := hQr
    _ ≤ (L : ℝ) * (a : ℝ) * ((12 * (K : ℝ) + 1) * (d + 1 : ℝ) *
        Real.sqrt (k : ℝ)) := by gcongr
    _ = (L * (12 * K + 1) : ℕ) * (d + 1 : ℝ) * Real.sqrt (k : ℝ) * (a : ℝ) := by
      push_cast
      ring
    _ ≤ (L * (12 * K + 1) + 1 : ℕ) * (d + 1 : ℝ) * Real.sqrt (k : ℝ) *
        (a + 1 : ℝ) := by gcongr <;> norm_num

end Submission.Obl.Quartic__bounded_conjunction_search
