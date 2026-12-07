import Mathlib
import ChallengeDeps
import Submission.Obl.admissible_term
import Submission.Obl.admissible_small_prime
import Submission.Obl.bad_atom_pair
import Submission.Obl.two_atom_excluded
set_option linter.unusedVariables false

/-!
# `Submission.large_prime_descent`

The set of numbers sharing a factor with every term is closed under dividing out a prime
larger than `a 0`.

The proof is the chain of the four children:

* `Submission.admissible_term`: every admissible number above `a 0` is a term;
* `Submission.admissible_small_prime`: every admissible number has a prime factor `≤ a 0`;
* `Submission.bad_atom_pair`: a bad atom produces a second atom sharing exactly its large prime;
* `Submission.two_atom_excluded`: two atoms cannot share exactly one large prime.

A minimal admissible divisor `d` of `b` is an atom, so by the third and fourth children it has
no prime factor above `a 0`; since `q > a 0` this gives `q ∤ d`, hence `d ∣ b / q`, and `b / q`
is a multiple of the admissible number `d`.
-/

namespace Submission.Obl.large_prime_descent

/-- `Admissible a b`: `b` shares a factor greater than one with every term of the sequence. -/
def Admissible (a : ℕ → ℕ) (b : ℕ) : Prop := ∀ n : ℕ, 1 < Nat.gcd b (a n)

/-- `1` is not admissible. -/
lemma not_admissible_one (a : ℕ → ℕ) : ¬ Admissible a 1 := by
  intro h
  have h1 := h 0
  simp at h1

/-- Every positive admissible number has a minimal admissible divisor, an atom. -/
lemma exists_atom_divisor (a : ℕ → ℕ) :
    ∀ b : ℕ, 0 < b → Admissible a b →
      ∃ d : ℕ, d ∣ b ∧ Admissible a d ∧ ∀ e : ℕ, e ∣ d → e ≠ d → ¬ Admissible a e := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb0 hb
    by_cases h : ∃ e : ℕ, e ∣ b ∧ e ≠ b ∧ Admissible a e
    · obtain ⟨e, hedvd, hne, headm⟩ := h
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos hedvd hb0
      have helt : e < b := lt_of_le_of_ne (Nat.le_of_dvd hb0 hedvd) hne
      obtain ⟨d, hdvd, hdadm, hdmin⟩ := ih e helt he0 headm
      exact ⟨d, hdvd.trans hedvd, hdadm, hdmin⟩
    · exact ⟨b, dvd_refl b, hb, fun e he hene headm => h ⟨e, he, hene, headm⟩⟩

/-- If `q` is a prime, `q ∣ b`, `d ∣ b` and `q ∤ d`, then `d ∣ b / q`. -/
lemma dvd_div_of_dvd_of_prime {d b q : ℕ} (hdvd : d ∣ b) (hq : Nat.Prime q)
    (hqb : q ∣ b) (hqd : ¬ q ∣ d) : d ∣ b / q := by
  obtain ⟨k, hk⟩ := hdvd
  have hqk : q ∣ k := by
    have h1 : q ∣ d * k := by rw [← hk]; exact hqb
    rcases (hq.dvd_mul).mp h1 with h2 | h2
    · exact absurd h2 hqd
    · exact h2
  obtain ⟨j, hj⟩ := hqk
  refine ⟨j, ?_⟩
  have hbq : b = q * (d * j) := by rw [hk, hj]; ring
  rw [hbq, mul_comm q (d * j), Nat.mul_div_left _ (by have := hq.two_le; omega : 0 < q)]

end Submission.Obl.large_prime_descent

theorem Submission.large_prime_descent : ∀ a : ℕ → ℕ, IsValidSeq a → (∀ n : ℕ, a (n + 1) ≤ a n + a 0) → ∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → ∀ q : ℕ, Nat.Prime q → a 0 < q → q ∣ b → ∀ n : ℕ, 1 < Nat.gcd (b / q) (a n) := by
  intro a ha hgap b hb q hq hqgt hqb n
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    simpa using ha.1 n
  · -- a minimal admissible divisor of `b` is an atom
    obtain ⟨d, hdvd, hdadm, hdmin⟩ :=
      Submission.Obl.large_prime_descent.exists_atom_divisor a b hbpos hb
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hbpos
    have hd1 : 1 < d := by
      rcases Nat.lt_or_ge 1 d with h | h
      · exact h
      · have hd_eq : d = 1 := by omega
        subst hd_eq
        exact absurd hdadm (Submission.Obl.large_prime_descent.not_admissible_one a)
    -- every prime factor of the atom `d` is `≤ a 0`
    have hsmall : ∀ p : ℕ, Nat.Prime p → p ∣ d → p ≤ a 0 := by
      intro p hp hpd
      by_contra hle
      have hpgt : a 0 < p := by omega
      obtain ⟨e, hne, headm, hemin, hpe, hshare⟩ :=
        Submission.bad_atom_pair a ha
          (fun b' hb' hgt => Submission.admissible_term a ha b' hb' hgt)
          d p hdadm hdmin hp hpgt hpd
      exact Submission.two_atom_excluded a ha hgap
        (fun d' hd' h1' => Submission.admissible_small_prime a ha hgap d' hd' h1')
        d e p hdadm hdmin headm hemin (Ne.symm hne) hp hpgt hpd hpe hshare
    have hqd : ¬ q ∣ d := fun h => absurd (hsmall q hq h) (by omega)
    have hdvdq : d ∣ b / q :=
      Submission.Obl.large_prime_descent.dvd_div_of_dvd_of_prime hdvd hq hqb hqd
    calc 1 < Nat.gcd d (a n) := hdadm n
      _ ≤ Nat.gcd (b / q) (a n) :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by have := ha.1 n; omega))
            (Nat.dvd_gcd (Nat.gcd_dvd_left d (a n) |>.trans hdvdq) (Nat.gcd_dvd_right d (a n)))
