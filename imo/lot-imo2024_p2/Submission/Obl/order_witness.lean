import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.order_witness`

For a prime `p` with `p ∣ a * b + 1`, we have `a * b ≡ -1 (mod p)`, so `p ∤ a` and `p ∤ b`.
Fermat's little theorem gives `a ^ (p - 1) ≡ 1` and `b ^ (p - 1) ≡ 1 (mod p)`.  Taking
`n = (p - 1) * (N + 1) - 1` we get `n ≥ N` and `n + 1 = (p - 1) * (N + 1)`, so
`a ^ (n + 1) ≡ 1`, i.e. `a * a ^ n ≡ 1 ≡ a * (-b) (mod p)`; cancelling `a` (a unit modulo the
prime `p`) gives `a ^ n ≡ -b`, that is `p ∣ a ^ n + b`.  The same argument applied to `b`
gives `p ∣ b ^ n + a`.  Note the argument also covers `p = 2`.
-/

namespace Submission.Obl.order_witness

/-- In `ZMod p`, a natural number is zero exactly when `p` divides it. -/
private lemma zmod_natCast_eq_zero_iff_dvd (p x : ℕ) : ((x : ZMod p) = 0) ↔ p ∣ x := by
  rw [← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

/-- A prime dividing `x * y + 1` does not divide `x`. -/
private lemma not_dvd_of_dvd_mul_add_one {p x y : ℕ} (hp : Nat.Prime p)
    (h : p ∣ x * y + 1) : ¬ p ∣ x := by
  intro hx
  have h1 : p ∣ x * y := dvd_mul_of_dvd_left hx y
  have h2 : p ∣ (x * y + 1) - x * y := Nat.dvd_sub h h1
  have h3 : (x * y + 1) - x * y = 1 := by omega
  rw [h3] at h2
  exact hp.ne_one (Nat.dvd_one.mp h2)

/-- If a prime `p` divides `x * y + 1` and not `x`, then
`p ∣ x ^ ((p - 1) * (N + 1) - 1) + y`. -/
private lemma dvd_pow_add_of_dvd_mul_add_one {p x y : ℕ} (hp : Nat.Prime p)
    (hxy : p ∣ x * y + 1) (hpx : ¬ p ∣ x) (N : ℕ) :
    p ∣ x ^ ((p - 1) * (N + 1) - 1) + y := by
  have : Fact p.Prime := ⟨hp⟩
  have hx0 : (x : ZMod p) ≠ 0 := fun h => hpx ((zmod_natCast_eq_zero_iff_dvd p x).mp h)
  have hfx : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hxy0 : (x : ZMod p) * (y : ZMod p) = -1 := by
    have h : ((x * y + 1 : ℕ) : ZMod p) = 0 :=
      (zmod_natCast_eq_zero_iff_dvd p (x * y + 1)).mpr hxy
    have h' : (x : ZMod p) * (y : ZMod p) + 1 = 0 := by
      simpa using h
    exact eq_neg_of_add_eq_zero_left h'
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hX : 1 ≤ (p - 1) * (N + 1) := by
    have hN : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    have := Nat.mul_le_mul hp1 hN
    simpa using this
  have hn : (p - 1) * (N + 1) - 1 + 1 = (p - 1) * (N + 1) := Nat.sub_add_cancel hX
  have hpow : (x : ZMod p) ^ ((p - 1) * (N + 1) - 1 + 1) = 1 := by
    rw [hn, pow_mul, hfx, one_pow]
  have hx1 : (x : ZMod p) * (x : ZMod p) ^ ((p - 1) * (N + 1) - 1) = 1 := by
    rw [← pow_succ']
    exact hpow
  have hy1 : (x : ZMod p) * (-(y : ZMod p)) = 1 := by
    rw [mul_neg, hxy0, neg_neg]
  have hxn : (x : ZMod p) ^ ((p - 1) * (N + 1) - 1) = -(y : ZMod p) :=
    mul_left_cancel₀ hx0 (hx1.trans hy1.symm)
  have hz : ((x ^ ((p - 1) * (N + 1) - 1) + y : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [hxn, neg_add_cancel]
  exact (zmod_natCast_eq_zero_iff_dvd p _).mp hz

end Submission.Obl.order_witness

theorem Submission.order_witness :
    ∀ (a b p : ℕ), Nat.Prime p → p ∣ a * b + 1 →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p ∣ a ^ n + b ∧ p ∣ b ^ n + a := by
  intro a b p hp hdiv N
  have hpa : ¬ p ∣ a := Submission.Obl.order_witness.not_dvd_of_dvd_mul_add_one hp hdiv
  have hpb : ¬ p ∣ b :=
    Submission.Obl.order_witness.not_dvd_of_dvd_mul_add_one (y := a) hp
      (by simpa [mul_comm] using hdiv)
  refine ⟨(p - 1) * (N + 1) - 1, ?_, ?_, ?_⟩
  · have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have hle : N + 1 ≤ (p - 1) * (N + 1) := by
      calc N + 1 = 1 * (N + 1) := (one_mul _).symm
        _ ≤ (p - 1) * (N + 1) := Nat.mul_le_mul_right _ hp1
    omega
  · exact Submission.Obl.order_witness.dvd_pow_add_of_dvd_mul_add_one hp hdiv hpa N
  · exact Submission.Obl.order_witness.dvd_pow_add_of_dvd_mul_add_one (x := b) (y := a) hp
      (by simpa [mul_comm] using hdiv) hpb N
