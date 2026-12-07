import Mathlib
import ChallengeDeps
import Submission.Obl.bad_atom_pair
set_option linter.unusedVariables false

/-!
# `Submission.qfree_meets_cofactor`

*Multiplicativity trick.*  Let `a` be a valid sequence, `d` an admissible number (one sharing a
factor `> 1` with every term) and `q > a 0` a prime dividing `d`.  Then every admissible `u`
not divisible by `q` shares a factor `> 1` with `d / q`.

Proof.  Write `m := d / q` (so `d = q * m`).  Since `d >= q > a 0` and `d` is admissible, `d`
is a term.  Choose `k := u * m * (a 0 + 1) + 1`: it is coprime to `u * m` and exceeds `a 0`,
so `k * d` is an admissible number above `a 0`, hence a term.  Therefore `u` meets `k * d`: a
prime `p` divides both.  Since `q` does not divide `u`, `p != q`.  Since `p` divides the
product `k * (u * m)` (through `u`), `p` cannot divide `k` (as `gcd k (u * m) = 1`).  Thus `p`
divides `d = q * m` but not `q` and not `k`, so `p` divides `m = d / q`.  Hence
`1 < gcd u (d / q)`.

The degenerate case `d = 0` (admissible, `q | 0`) is separate: then `d / q = 0`, so
`gcd u (d / q) = u`, and `u > 1` because `u` is admissible and `q` does not divide `u`.

This uses `Submission.Obl.bad_atom_pair.gcd_mul_add_one` from lib for the coprimality of `k`.
-/

namespace Submission.Obl.qfree_meets_cofactor

/-- A positive multiple of an admissible number is admissible: from `d = a t` one gets
`k * d = a t * k` and the shared factor of `a t` with a term divides the shared factor of
`k * a t` with it. -/
lemma adm_mul_left {a : ℕ → ℕ} (ha : IsValidSeq a) {d : ℕ}
    (hd : ∀ n : ℕ, 1 < Nat.gcd d (a n)) (k : ℕ) :
    ∀ n : ℕ, 1 < Nat.gcd (k * d) (a n) := by
  intro n
  have hg : 1 < Nat.gcd d (a n) := hd n
  have hpos : 0 < Nat.gcd (k * d) (a n) :=
    Nat.gcd_pos_of_pos_right _ (by have := ha.1 n; omega)
  have hdvd : Nat.gcd d (a n) ∣ Nat.gcd (k * d) (a n) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left d (a n)).trans (dvd_mul_left d k))
      (Nat.gcd_dvd_right d (a n))
  exact lt_of_lt_of_le hg (Nat.le_of_dvd hpos hdvd)

end Submission.Obl.qfree_meets_cofactor

theorem Submission.qfree_meets_cofactor : ∀ a : ℕ → ℕ, IsValidSeq a → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → a 0 < b → ∃ m : ℕ, b = a m) → ∀ d q : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → Nat.Prime q → a 0 < q → q ∣ d → ∀ u : ℕ, (∀ n : ℕ, 1 < Nat.gcd u (a n)) → ¬ q ∣ u → 1 < Nat.gcd u (d / q) := by
  intro a ha hH d q hd hq hDq hqd u hu hqu
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · -- degenerate case `d = 0`: `d / q = 0`, so `gcd u (d / q) = u > 1`
    subst hd0
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hqu (dvd_zero q)
    have h1 : 1 < Nat.gcd u (a 0) := hu 0
    have h2 : Nat.gcd u (a 0) ≤ u :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (Nat.gcd_dvd_left u (a 0))
    simp only [Nat.zero_div, Nat.gcd_zero_right]
    omega
  · -- main case `d > 0`
    have hdq : q * (d / q) = d := Nat.mul_div_cancel' hqd
    have hdqne : d / q ≠ 0 := by
      intro h
      rw [h, Nat.mul_zero] at hdq
      omega
    have hdqpos : 0 < d / q := Nat.pos_of_ne_zero hdqne
    -- `d >= q > a 0`, so `d` is a term
    have hDd : a 0 < d := by
      have hqd_le : q ≤ d := by
        rw [← hdq]
        calc q = q * 1 := (Nat.mul_one q).symm
          _ ≤ q * (d / q) := Nat.mul_le_mul_left q hdqpos
      omega
    obtain ⟨t, ht⟩ := hH d hd hDd
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hqu (dvd_zero q)
    have hu1 : 0 < u := Nat.pos_of_ne_zero hu0
    -- `k := u * (d / q) * (a 0 + 1) + 1`, coprime to `u * (d / q)` and above `a 0`
    set M : ℕ := u * (d / q) with hMdef
    set k : ℕ := M * (a 0 + 1) + 1 with hkdef
    have hMpos : 0 < M := by
      rw [hMdef]
      exact Nat.mul_pos hu1 hdqpos
    have hkM : Nat.gcd k M = 1 := by
      rw [hkdef]
      exact Submission.Obl.bad_atom_pair.gcd_mul_add_one M (a 0 + 1)
    have hkgt : a 0 < k := by
      rw [hkdef]
      have h1 : 1 ≤ M := hMpos
      have h2 : a 0 + 1 ≤ M * (a 0 + 1) := by
        calc a 0 + 1 = 1 * (a 0 + 1) := (Nat.one_mul _).symm
          _ ≤ M * (a 0 + 1) := Nat.mul_le_mul_right _ h1
      omega
    have hk1 : 1 ≤ k := by omega
    -- `k * d` is admissible and above `a 0`, hence a term
    have hkdadm : ∀ n : ℕ, 1 < Nat.gcd (k * d) (a n) :=
      Submission.Obl.qfree_meets_cofactor.adm_mul_left ha hd k
    have hkdgt : a 0 < k * d := by
      calc a 0 < k := hkgt
        _ = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * d := Nat.mul_le_mul_left k (by omega)
    obtain ⟨s, hs⟩ := hH (k * d) hkdadm hkdgt
    have hmeet : 1 < Nat.gcd u (k * d) := by
      rw [hs]
      exact hu s
    obtain ⟨p, hp, hpg⟩ :=
      Nat.exists_prime_and_dvd (n := Nat.gcd u (k * d)) (by omega)
    have hpu : p ∣ u := hpg.trans (Nat.gcd_dvd_left u (k * d))
    have hpkd : p ∣ k * d := hpg.trans (Nat.gcd_dvd_right u (k * d))
    -- `q` does not divide `u`, so `p != q`
    have hpq : p ≠ q := by
      intro hpq
      rw [hpq] at hpu
      exact hqu hpu
    -- `p` cannot divide `k` (as `gcd k (u * (d / q)) = 1`)
    have hpk : ¬ p ∣ k := by
      intro hpk
      have hpM : p ∣ M := by
        rw [hMdef]
        exact dvd_mul_of_dvd_left hpu (d / q)
      have hdiv : p ∣ Nat.gcd k M := Nat.dvd_gcd hpk hpM
      rw [hkM] at hdiv
      exact hp.not_dvd_one hdiv
    -- hence `p` divides `d = q * (d / q)`, and not `q`, so `p` divides `d / q`
    have hpd : p ∣ d := by
      rcases hp.dvd_mul.mp hpkd with h | h
      · exact absurd h hpk
      · exact h
    have hpdq : p ∣ d / q := by
      have h : p ∣ q * (d / q) := by
        rw [hdq]
        exact hpd
      rcases hp.dvd_mul.mp h with h | h
      · rcases (Nat.dvd_prime hq).mp h with h1 | h1
        · exact absurd h1 (hp.ne_one)
        · exact absurd h1 hpq
      · exact h
    -- so `p` divides `gcd u (d / q)`, which is therefore `> 1`
    have hpos : 0 < Nat.gcd u (d / q) :=
      Nat.gcd_pos_of_pos_right u hdqpos
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hpu hpdq))
