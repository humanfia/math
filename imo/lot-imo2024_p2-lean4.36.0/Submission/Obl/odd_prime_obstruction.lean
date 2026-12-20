import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.odd_prime_obstruction`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.odd_prime_obstruction`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/odd_prime_obstruction/`
belong to this obligation.
-/

namespace Submission.Obl.odd_prime_obstruction

/-- If a number divides both `A ^ n + B` and `A ^ (n + 1) + B`, then it divides `(A - 1) * B`. -/
lemma dvd_pred_mul {p A B n : ℕ} (h1 : p ∣ A ^ n + B) (h2 : p ∣ A ^ (n + 1) + B) :
    p ∣ (A - 1) * B := by
  have hmul : p ∣ A * (A ^ n + B) := dvd_mul_of_dvd_right h1 A
  have heq : A * (A ^ n + B) = A ^ (n + 1) + A * B := by ring
  rw [heq] at hmul
  have hsub : p ∣ (A ^ (n + 1) + A * B) - (A ^ (n + 1) + B) := Nat.dvd_sub hmul h2
  have e1 : (A ^ (n + 1) + A * B) - (A ^ (n + 1) + B) = A * B - B := by omega
  have e2 : A * B - B = (A - 1) * B := by rw [Nat.sub_mul, one_mul]
  rwa [e1, e2] at hsub

end Submission.Obl.odd_prime_obstruction

theorem Submission.odd_prime_obstruction : ∀ (a b g N : ℕ+) (p m : ℕ), Nat.Prime p → p ≠ 2 → p ∣ (a : ℕ) * (b : ℕ) + 1 → (N : ℕ) ≤ m → p ∣ (a : ℕ) ^ m + (b : ℕ) → p ∣ (b : ℕ) ^ m + (a : ℕ) → (∀ n : ℕ, N ≤ n → Nat.gcd (a^n + b) (b^n + a) = g) → False := by
  intro a b g N p m hp hp2 hdvd hNm hm1 hm2 H
  -- Rewrite the gcd hypothesis with all coercions pushed inside.
  have H' : ∀ n : ℕ, (N : ℕ) ≤ n →
      Nat.gcd ((a : ℕ) ^ n + (b : ℕ)) ((b : ℕ) ^ n + (a : ℕ)) = (g : ℕ) := by
    intro n hn
    simpa only [PNat.add_coe, PNat.pow_coe] using H n hn
  -- `p` divides `g`: it divides both arguments of the gcd at `n = m`.
  have hpG : p ∣ (g : ℕ) := by
    have h := H' m hNm
    rw [← h]
    exact Nat.dvd_gcd hm1 hm2
  -- `p` divides neither `a` nor `b`.
  have hpA : ¬ p ∣ (a : ℕ) := by
    intro hpa
    have h1 : p ∣ (a : ℕ) * (b : ℕ) := dvd_mul_of_dvd_left hpa _
    have h2 : p ∣ (a : ℕ) * (b : ℕ) + 1 - (a : ℕ) * (b : ℕ) := Nat.dvd_sub hdvd h1
    rw [show (a : ℕ) * (b : ℕ) + 1 - (a : ℕ) * (b : ℕ) = 1 by omega] at h2
    exact hp.not_dvd_one h2
  have hpB : ¬ p ∣ (b : ℕ) := by
    intro hpb
    have h1 : p ∣ (a : ℕ) * (b : ℕ) := dvd_mul_of_dvd_right hpb _
    have h2 : p ∣ (a : ℕ) * (b : ℕ) + 1 - (a : ℕ) * (b : ℕ) := Nat.dvd_sub hdvd h1
    rw [show (a : ℕ) * (b : ℕ) + 1 - (a : ℕ) * (b : ℕ) = 1 by omega] at h2
    exact hp.not_dvd_one h2
  -- `g` divides the two gcd arguments at `N` and at `N + 1`.
  have hgN : (g : ℕ) ∣ (a : ℕ) ^ (N : ℕ) + (b : ℕ) := by
    have h := H' (N : ℕ) le_rfl
    rw [← h]
    exact Nat.gcd_dvd_left _ _
  have hgN1 : (g : ℕ) ∣ (a : ℕ) ^ ((N : ℕ) + 1) + (b : ℕ) := by
    have h := H' ((N : ℕ) + 1) (Nat.le_succ _)
    rw [← h]
    exact Nat.gcd_dvd_left _ _
  have hgNb : (g : ℕ) ∣ (b : ℕ) ^ (N : ℕ) + (a : ℕ) := by
    have h := H' (N : ℕ) le_rfl
    rw [← h]
    exact Nat.gcd_dvd_right _ _
  have hgNb1 : (g : ℕ) ∣ (b : ℕ) ^ ((N : ℕ) + 1) + (a : ℕ) := by
    have h := H' ((N : ℕ) + 1) (Nat.le_succ _)
    rw [← h]
    exact Nat.gcd_dvd_right _ _
  have hpAN : p ∣ (a : ℕ) ^ (N : ℕ) + (b : ℕ) := dvd_trans hpG hgN
  have hpAN1 : p ∣ (a : ℕ) ^ ((N : ℕ) + 1) + (b : ℕ) := dvd_trans hpG hgN1
  have hpBN : p ∣ (b : ℕ) ^ (N : ℕ) + (a : ℕ) := dvd_trans hpG hgNb
  have hpBN1 : p ∣ (b : ℕ) ^ ((N : ℕ) + 1) + (a : ℕ) := dvd_trans hpG hgNb1
  -- Hence `p` divides `a - 1` and `b - 1`.
  have hpa1 : p ∣ (a : ℕ) - 1 := by
    have h := Submission.Obl.odd_prime_obstruction.dvd_pred_mul hpAN hpAN1
    rcases hp.dvd_or_dvd h with h' | h'
    · exact h'
    · exact absurd h' hpB
  have hpb1 : p ∣ (b : ℕ) - 1 := by
    have h := Submission.Obl.odd_prime_obstruction.dvd_pred_mul hpBN hpBN1
    rcases hp.dvd_or_dvd h with h' | h'
    · exact h'
    · exact absurd h' hpA
  -- Reduce the congruences modulo `p` and obtain `p ∣ 2`.
  have hA1 : 1 ≤ (a : ℕ) := a.pos
  have hB1 : 1 ≤ (b : ℕ) := b.pos
  have hAmod : (a : ℕ) ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hA1).mpr hpa1).symm
  have hBmod : (b : ℕ) ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hB1).mpr hpb1).symm
  have hANmod : (a : ℕ) ^ (N : ℕ) ≡ 1 [MOD p] := by
    have h := hAmod.pow (N : ℕ)
    simpa using h
  have hsum : (a : ℕ) ^ (N : ℕ) + (b : ℕ) ≡ 2 [MOD p] := by
    have h := hANmod.add hBmod
    simpa using h
  have hpdiv2 : p ∣ 2 := by
    have h0 : (a : ℕ) ^ (N : ℕ) + (b : ℕ) ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr hpAN
    exact Nat.modEq_zero_iff_dvd.mp (hsum.symm.trans h0)
  have hp_eq : p = 2 := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hpdiv2
  exact hp2 hp_eq
