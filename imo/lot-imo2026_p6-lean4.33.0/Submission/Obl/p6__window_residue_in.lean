import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6.window_residue_in`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6__window_residue_in`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6__window_residue_in/`
belong to this obligation.
-/

theorem Submission.p6.window_residue_in : ∀ (L : ℕ) (hL : 0 < L) (m r : ℕ) (hr : r < L), (r + (m / L) * L + (if r ≤ m % L then L else 0)) ∈ Finset.Ioc m (m + L) ∧ (r + (m / L) * L + (if r ≤ m % L then L else 0)) % L = r := by
  intro L hL m r hr
  -- Division algorithm: m = q * L + s with s < L.
  set q := m / L
  set s := m % L
  have hdiv : q * L + s = m := by
    simp only [q, s]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod m L
  have hsL : s < L := Nat.mod_lt m hL
  by_cases hLE : r ≤ m % L
  · -- r ≤ s: the element is k = r + q * L + L.
    rw [if_pos hLE]
    -- m < k: m = q*L + s < q*L + L ≤ q*L + L + r = k.
    have hlo : m < r + q * L + L := by
      calc m
          = q * L + s := hdiv.symm
        _ < q * L + L := Nat.add_lt_add_left hsL (q * L)
        _ ≤ q * L + L + r := Nat.le_add_right (q * L + L) r
        _ = r + q * L + L := by ring
    -- k ≤ m + L: k = r + q*L + L ≤ s + q*L + L = q*L + s + L = m + L.
    have hhi : r + q * L + L ≤ m + L := by
      calc r + q * L + L
          ≤ s + q * L + L := Nat.add_le_add_right (Nat.add_le_add_right hLE (q * L)) L
        _ = q * L + s + L := by ring
        _ = m + L := by rw [hdiv]
    -- k % L = r: k = r + (q + 1) * L, so k % L = r % L = r.
    have hres : (r + q * L + L) % L = r := by
      have hkeq : r + q * L + L = r + (q + 1) * L := by ring
      rw [hkeq, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hr
    rw [Finset.mem_Ioc]
    exact ⟨⟨hlo, hhi⟩, hres⟩
  · -- r > s: the element is k = r + q * L.
    have hGT : m % L < r := Nat.lt_of_not_le hLE
    rw [if_neg hLE]
    -- m < k: m = q*L + s < q*L + r = k.
    have hlo : m < r + q * L := by
      calc m
          = q * L + s := hdiv.symm
        _ < q * L + r := Nat.add_lt_add_left hGT (q * L)
        _ = r + q * L := by ring
    -- k ≤ m + L: k = q*L + r < q*L + L ≤ q*L + L + s = q*L + s + L = m + L.
    have hhi : r + q * L ≤ m + L := Nat.le_of_lt (by
      calc r + q * L
          = q * L + r := by ring
        _ < q * L + L := Nat.add_lt_add_left hr (q * L)
        _ ≤ q * L + L + s := Nat.le_add_right (q * L + L) s
        _ = q * L + s + L := by ring
        _ = m + L := by rw [hdiv])
    -- k % L = r: k = r + q * L, so k % L = r % L = r.
    have hres : (r + q * L) % L = r := by
      rw [Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hr
    rw [Finset.mem_Ioc]
    exact ⟨⟨hlo, hhi⟩, hres⟩
