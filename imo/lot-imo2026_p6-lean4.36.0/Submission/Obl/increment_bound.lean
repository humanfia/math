import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.increment_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.increment_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/increment_bound/`
belong to this obligation.
-/

namespace Submission.Obl.increment_bound

/-- Every term of a valid sequence shares a factor greater than one with `a 0`:
for `i = 0` this is `1 < a 0`, and for `i = j + 1` the second conjunct of `IsValidSeq`
at index `j`, applied to `i = 0`, gives `1 < gcd (a (j+1)) (a 0)`. -/
lemma one_lt_gcd_self_zero (a : ℕ → ℕ) (ha : IsValidSeq a) (i : ℕ) :
    1 < Nat.gcd (a i) (a 0) := by
  match i with
  | 0 => simpa using ha.1 0
  | j + 1 => simpa using (ha.2 j).2.1 0 (Nat.zero_le j)

end Submission.Obl.increment_bound

theorem Submission.increment_bound : ∀ a : ℕ → ℕ, IsValidSeq a → ∀ n : ℕ, a (n + 1) ≤ a n + a 0 := by
  intro a ha n
  have hD : 0 < a 0 := by have h := ha.1 0; omega
  -- A multiple of `a 0` lying in the open-closed interval `(a n, a n + a 0]`:
  -- the least multiple of `a 0` strictly above `a n`.
  set m : ℕ := a 0 * (a n / a 0 + 1) with hm
  have hm_gt : a n < m := by
    rw [hm]
    exact Nat.lt_mul_div_succ (a n) hD
  have hm_le : m ≤ a n + a 0 := by
    rw [hm, Nat.mul_add, Nat.mul_one]
    have h := Nat.mul_div_le (a n) (a 0)
    omega
  have hm_dvd : a 0 ∣ m := ⟨a n / a 0 + 1, hm⟩
  -- `m` shares a factor greater than one with every earlier term, since every
  -- earlier term shares a prime with `a 0`, and `a 0 ∣ m`.
  have hgcd : ∀ i ≤ n, 1 < Nat.gcd m (a i) := by
    intro i _
    have hi : 1 < Nat.gcd (a i) (a 0) := Submission.Obl.increment_bound.one_lt_gcd_self_zero a ha i
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (a i) (a 0) ≠ 1)
    have hpai : p ∣ a i := hpd.trans (Nat.gcd_dvd_left (a i) (a 0))
    have hpa0 : p ∣ a 0 := hpd.trans (Nat.gcd_dvd_right (a i) (a 0))
    have hpm : p ∣ m := hpa0.trans hm_dvd
    have hpg : p ∣ Nat.gcd m (a i) := Nat.dvd_gcd hpm hpai
    have hpos : 0 < Nat.gcd m (a i) := Nat.gcd_pos_of_pos_left (a i) (by omega)
    calc 1 < p := hp.one_lt
      _ ≤ Nat.gcd m (a i) := Nat.le_of_dvd hpos hpg
  -- Minimality of `a (n+1)` among numbers above `a n` sharing a factor with every
  -- earlier term forces `a (n+1) ≤ m`.
  by_contra hcon
  have hm_lt : m < a (n + 1) := lt_of_le_of_lt hm_le (Nat.not_le.mp hcon)
  obtain ⟨i, hi, hg⟩ := (ha.2 n).2.2 m hm_gt hm_lt
  have h1 := hgcd i hi
  rw [hg] at h1
  exact lt_irrefl 1 h1
