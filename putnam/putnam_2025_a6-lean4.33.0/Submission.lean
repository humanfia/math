import ChallengeDeps
import Submission.Helpers

namespace Submission

open Finset
open scoped BigOperators

theorem putnam_2025_a6 (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (2 * k + 2) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) ∧
    ¬((2 ^ (2 * k + 3) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨⟨u, hu, huo⟩, -⟩ := good_all j
  obtain ⟨w, hw, hwo⟩ := Pi_val j
  have hD : b (2 ^ (1 + j + 1)) - 2 * b (2 ^ (1 + j))
      = (2 : ℤ) ^ (2 * (1 + j) + 2) * (u * w) := by
    have hfac := b_add_sub (2 ^ (j + 1)) (2 ^ (j + 1))
    have h2 : (2 : ℕ) ^ (j + 1) + 2 ^ (j + 1) = 2 ^ (j + 2) := by
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
      ring
    rw [h2] at hfac
    have hfac' : b (2 ^ (j + 2))
        = b (2 ^ (j + 1))
          + b (2 ^ (j + 1)) * ∏ l ∈ range (2 ^ (j + 1)), (2 * b (2 ^ (j + 1) + l) + 2 * b l + 1) := by
      linarith [hfac]
    have hk1 : (2 : ℕ) ^ (1 + j + 1) = 2 ^ (j + 2) := by congr 1; omega
    have hk0 : (2 : ℕ) ^ (1 + j) = 2 ^ (j + 1) := by congr 1; omega
    rw [hk1, hk0]
    calc b (2 ^ (j + 2)) - 2 * b (2 ^ (j + 1))
        = b (2 ^ (j + 1))
            * ((∏ l ∈ range (2 ^ (j + 1)), (2 * b (2 ^ (j + 1) + l) + 2 * b l + 1)) - 1) := by
          rw [hfac']
          ring
      _ = (2 ^ (j + 2) * u) * (2 ^ (j + 2) * w) := by rw [hu, hw]
      _ = (2 : ℤ) ^ (2 * (1 + j) + 2) * (u * w) := by
          have hexp : (2 : ℤ) ^ (2 * (1 + j) + 2) = (2 : ℤ) ^ (j + 2) * 2 ^ (j + 2) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hexp]
          ring
  constructor
  · rw [hD]
    exact dvd_mul_right _ _
  · rw [hD]
    intro hd
    have hodd : Odd (u * w) := huo.mul hwo
    have h2 : (2 : ℤ) ^ (2 * (1 + j) + 3) = (2 : ℤ) ^ (2 * (1 + j) + 2) * 2 := by
      rw [show 2 * (1 + j) + 3 = (2 * (1 + j) + 2) + 1 by omega, pow_succ]
    rw [h2] at hd
    have h2dvd : (2 : ℤ) ∣ u * w :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))).mp hd
    obtain ⟨m, hm⟩ := h2dvd
    obtain ⟨t, ht⟩ := hodd
    omega

end Submission
