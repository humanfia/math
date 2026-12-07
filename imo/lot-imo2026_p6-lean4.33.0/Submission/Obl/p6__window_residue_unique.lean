import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6.window_residue_unique`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6__window_residue_unique`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6__window_residue_unique/`
belong to this obligation.
-/

/-
Proof. Write `k = L * (k / L) + k % L = L * (k / L) + r` (division algorithm, using `k % L = r`).
The window bounds `m < k ≤ m + L` squeeze the quotient: `m / L ≤ k / L ≤ m / L + 1`.
- If `k / L = m / L`, then `k = (m / L) * L + r`, and `m < k` forces `m % L < r`,
  so the canonical element of the class in the window is `(m / L) * L + r` (the `if` is `0`).
- If `k / L = m / L + 1`, then `k = (m / L + 1) * L + r`, and `k ≤ m + L` forces
  `r ≤ m % L`, so the canonical element is `(m / L + 1) * L + r` (the `if` is `L`).
-/

theorem Submission.p6.window_residue_unique : ∀ (L : ℕ) (hL : 0 < L) (m k r : ℕ) (hr : r < L) (hk : k ∈ Finset.Ioc m (m + L)) (hkr : k % L = r), k = r + (m / L) * L + (if r ≤ m % L then L else 0) := by
  intro L hL m k r hr hk hkr
  -- Division algorithm for m: (m / L) * L + m % L = m, with m % L < L.
  have hdiv : (m / L) * L + m % L = m := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod m L
  have hsL : m % L < L := Nat.mod_lt m hL
  have hkIoc : m < k ∧ k ≤ m + L := Finset.mem_Ioc.mp hk
  have hlo : m < k := hkIoc.1
  have hhi : k ≤ m + L := hkIoc.2
  -- Squeeze the quotient: m / L ≤ k / L. If k / L < m / L, then
  -- k < L * (k / L) + L ≤ L * (m / L) ≤ m, contradicting m < k.
  have hqlo : m / L ≤ k / L := by
    by_contra h
    have hkq : k / L < m / L := Nat.not_le.mp h
    have h1 : k < L * (k / L) + L := by
      calc k
          = L * (k / L) + k % L := (Nat.div_add_mod k L).symm
        _ < L * (k / L) + L := Nat.add_lt_add_left (Nat.mod_lt k hL) (L * (k / L))
    have h2 : L * (k / L) + L ≤ L * (m / L) := by
      have h3 : k / L + 1 ≤ m / L := Nat.add_one_le_iff.mpr hkq
      have h4 : L * (k / L + 1) ≤ L * (m / L) := Nat.mul_le_mul_left L h3
      have h5 : L * (k / L + 1) = L * (k / L) + L := by
        rw [Nat.mul_add, Nat.mul_one]
      rwa [h5] at h4
    have h4 : L * (m / L) ≤ m := by
      calc L * (m / L)
          = (m / L) * L := by rw [Nat.mul_comm]
        _ ≤ (m / L) * L + m % L := Nat.le_add_right _ _
        _ = m := hdiv
    exact Nat.lt_irrefl k (lt_trans (lt_of_lt_of_le h1 (le_trans h2 h4)) hlo)
  -- Squeeze the quotient: k / L ≤ m / L + 1. If k / L > m / L + 1, then
  -- k ≥ L * (m / L + 2) > m + L, contradicting k ≤ m + L.
  have hqhi : k / L ≤ m / L + 1 := by
    by_contra h
    have hkq : m / L + 1 < k / L := Nat.not_le.mp h
    have h3 : m / L + 1 + 1 ≤ k / L := Nat.succ_le_of_lt hkq
    have h4 : L * (m / L + 1 + 1) ≤ k := by
      have h5 : L * (m / L + 1 + 1) ≤ L * (k / L) := Nat.mul_le_mul_left L h3
      have h6 : L * (k / L) ≤ k := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self k L
      exact le_trans h5 h6
    have h7 : m + L < L * (m / L + 1 + 1) := by
      have h8 : m % L + L < L + L := Nat.add_lt_add_right hsL L
      calc m + L
          = (m / L) * L + m % L + L := by rw [hdiv]
        _ = L * (m / L) + (m % L + L) := by ring
        _ < L * (m / L) + (L + L) := Nat.add_lt_add_left h8 (L * (m / L))
        _ = L * (m / L + 1 + 1) := by ring
    exact Nat.lt_irrefl (m + L) (lt_of_lt_of_le (lt_of_lt_of_le h7 h4) hhi)
  by_cases hqeq : k / L = m / L
  · -- k = (m / L) * L + r, and m < k forces m % L < r: the `if`-branch is 0.
    have hk' : k = (m / L) * L + r := by
      calc k
          = L * (k / L) + k % L := (Nat.div_add_mod k L).symm
        _ = L * (m / L) + r := by rw [hqeq, hkr]
        _ = (m / L) * L + r := by rw [Nat.mul_comm]
    have hrs : m % L < r := by
      rw [← hdiv, hk'] at hlo
      exact Nat.add_lt_add_iff_left.mp hlo
    rw [if_neg (Nat.not_le_of_lt hrs), hk']
    ring
  · -- Then k / L = m / L + 1, k = (m / L + 1) * L + r, and k ≤ m + L forces
    -- r ≤ m % L: the `if`-branch is L.
    have hq1 : k / L = m / L + 1 := by
      have hlt : m / L < k / L := Nat.lt_of_le_of_ne hqlo (Ne.symm hqeq)
      exact Nat.le_antisymm hqhi (Nat.succ_le_of_lt hlt)
    have hk' : k = (m / L + 1) * L + r := by
      calc k
          = L * (k / L) + k % L := (Nat.div_add_mod k L).symm
        _ = L * (m / L + 1) + r := by rw [hq1, hkr]
        _ = (m / L + 1) * L + r := by rw [Nat.mul_comm]
    have hrs : r ≤ m % L := by
      have hbound : (m / L + 1) * L + r ≤ m + L := by rwa [hk'] at hhi
      have hR : m + L = (m / L + 1) * L + m % L := by
        calc m + L
            = (m / L) * L + m % L + L := by rw [hdiv]
          _ = (m / L + 1) * L + m % L := by ring
      rw [hR] at hbound
      exact Nat.add_le_add_iff_left.mp hbound
    rw [if_pos hrs, hk']
    ring
