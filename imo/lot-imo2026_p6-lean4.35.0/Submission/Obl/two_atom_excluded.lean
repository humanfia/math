import Mathlib
import ChallengeDeps
import Submission.Obl.periodic_implies_main
import Submission.Obl.admissible_term
import Submission.Obl.admissible_small_prime
import Submission.Obl.qfree_meets_cofactor
import Submission.Obl.qfree_two_dense
import Submission.Obl.case_qdiv_first_atom
import Submission.Obl.case_qdiv_first_product
set_option linter.unusedVariables false

/-!
# `Submission.two_atom_excluded`

No two distinct atoms have exactly one common prime `q > a 0`.

The proof is assembled from four children plus the accepted o006:

* `qfree_meets_cofactor` (multiplicativity trick): every admissible `u` not divisible by `q`
  meets `d/q` (and, applied to `e`, meets `e/q`).  This supplies hypothesis (A1) below.
* `qfree_two_dense`: the terms not divisible by `q` are `2*(a 0)`-dense.  This is (A2).
* o006 `admissible_small_prime`: the cofactor `d/q` has a prime factor `p <= a 0`.  This is (A3).
* `case_qdiv_first_atom` / `case_qdiv_first_product`: the two cases of the general exclusion.

The glue proves the existence and the classification of the least positive admissible number
`T` divisible by `q`: either `T = q*c` with `c` an atom not divisible by `q`, or `T` is an atom.
(Note that `0` is admissible and divisible by `q`, which is why "positive" is needed.)
-/

open scoped Classical
open Submission.Obl.periodic_implies_main

namespace Submission.Obl.two_atom_excluded

/-- Multiples of an admissible number are admissible. -/
lemma adm_mul {a : ℕ → ℕ} (ha : IsValidSeq a) {b : ℕ} (hb : Adm a b) {k : ℕ}
    (hk : 1 ≤ k) : Adm a (b * k) := by
  intro n
  have hg : 1 < Nat.gcd b (a n) := hb n
  have hpos : 0 < Nat.gcd (b * k) (a n) :=
    Nat.gcd_pos_of_pos_right (b * k) (by have := ha.1 n; omega)
  have hdvd : Nat.gcd b (a n) ∣ Nat.gcd (b * k) (a n) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left b (a n)).trans (Nat.dvd_mul_right b k))
      (Nat.gcd_dvd_right b (a n))
  exact lt_of_lt_of_le hg (Nat.le_of_dvd hpos hdvd)

end Submission.Obl.two_atom_excluded

open Submission.Obl.two_atom_excluded

theorem Submission.two_atom_excluded : ∀ a : ℕ → ℕ, IsValidSeq a → (∀ n : ℕ, a (n + 1) ≤ a n + a 0) → (∀ d : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → 1 < d → ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d) → ∀ d e q : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → (∀ f : ℕ, f ∣ d → f ≠ d → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → (∀ n : ℕ, 1 < Nat.gcd e (a n)) → (∀ f : ℕ, f ∣ e → f ≠ e → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → d ≠ e → Nat.Prime q → a 0 < q → q ∣ d → q ∣ e → (∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ e → p = q) → False := by
  intro a ha hgap hsmall d e q hd hdmin he hemin hdne hq hqD hqd hqe hcommon
  -- The admissible-term property of o005.
  have hH : ∀ b : ℕ, Adm a b → a 0 < b → ∃ m : ℕ, b = a m :=
    fun b hb hgt => Submission.admissible_term a ha b hb hgt
  -- `d` is nonzero and `> 1`.
  have ha0adm : Adm a (a 0) := adm_term ha 0
  have hd0 : d ≠ 0 := by
    intro h0
    exact hdmin (a 0) (by rw [h0]; exact Nat.dvd_zero (a 0))
      (by rw [h0]; have := ha.1 0; omega) ha0adm
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hd_gt1 : 1 < d := by
    have hle : q ≤ d := Nat.le_of_dvd hdpos hqd
    have := ha.1 0
    omega
  -- `T`: the least positive admissible number divisible by `q`.
  have hex : ∃ b : ℕ, Adm a b ∧ 1 < b ∧ q ∣ b := ⟨d, hd, hd_gt1, hqd⟩
  set T : ℕ := Nat.find hex with hTdef
  have hT_adm : Adm a T := by rw [hTdef]; exact (Nat.find_spec hex).1
  have hT_gt1 : 1 < T := by rw [hTdef]; exact (Nat.find_spec hex).2.1
  have hT_q : q ∣ T := by rw [hTdef]; exact (Nat.find_spec hex).2.2
  have hT_min : ∀ b : ℕ, Adm a b → 1 < b → b < T → ¬ q ∣ b := by
    intro b hb hb1 hlt hqb
    have hlt' : b < Nat.find hex := by rw [hTdef] at hlt; exact hlt
    exact Nat.find_min hex hlt' ⟨hb, hb1, hqb⟩
  have hTpos : 0 < T := by omega
  -- An atom divisor `c` of `T`.
  have hdiv : ∃ c : ℕ, c ∣ T ∧ Adm a c := ⟨T, dvd_rfl, hT_adm⟩
  set c : ℕ := Nat.find hdiv with hcdef
  have hc_dvd : c ∣ T := by rw [hcdef]; exact (Nat.find_spec hdiv).1
  have hc_adm : Adm a c := by rw [hcdef]; exact (Nat.find_spec hdiv).2
  have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hc_dvd hTpos
  have hc_gt1 : 1 < c := by
    rcases Nat.lt_or_ge 1 c with h | h
    · exact h
    · exfalso
      have hc1 : c = 1 := by omega
      have := hc_adm 0
      rw [hc1, Nat.gcd_one_left] at this
      omega
  have hc_atom : ∀ f : ℕ, f ∣ c → f ≠ c → ¬ Adm a f := by
    intro f hfc hfne hfadm
    have hfcT : f ∣ T := hfc.trans hc_dvd
    have hfle : f ≤ c := Nat.le_of_dvd hcpos hfc
    have hflt : f < c := lt_of_le_of_ne hfle hfne
    have hflt' : f < Nat.find hdiv := by rw [hcdef] at hflt; exact hflt
    exact Nat.find_min hdiv hflt' ⟨hfcT, hfadm⟩
  -- (A1): the multiplicativity trick, applied to `d` and to `e`.
  have hA1 : ∀ u : ℕ, Adm a u → ¬ q ∣ u →
      1 < Nat.gcd u (d / q) ∧ 1 < Nat.gcd u (e / q) := by
    intro u hu hqu
    exact ⟨Submission.qfree_meets_cofactor a ha hH d q hd hq hqD hqd u hu hqu,
      Submission.qfree_meets_cofactor a ha hH e q he hq hqD hqe u hu hqu⟩
  -- (A2): the q-free terms are `2*(a 0)`-dense.
  have hA2 : ∀ X : ℕ, a 0 ≤ X → ∃ n : ℕ, X < a n ∧ a n ≤ X + 2 * (a 0) ∧ ¬ q ∣ a n :=
    fun X hX => Submission.qfree_two_dense a ha hgap q hq hqD X hX
  -- (A3): `d/q` has a prime factor `<= a 0`; this is the reused o006.
  have hA3 : ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d / q := by
    obtain ⟨p, hp, hpD, hpd⟩ := Submission.admissible_small_prime a ha hgap d hd hd_gt1
    have hpq : p ≠ q := by omega
    have hqd' : q * (d / q) = d := Nat.mul_div_cancel' hqd
    have hpd' : p ∣ q * (d / q) := by simpa [hqd'] using hpd
    rcases (hp.dvd_mul).mp hpd' with hpq' | hpdq
    · rcases (Nat.dvd_prime hq).mp hpq' with h1 | h1
      · exact absurd h1 hp.ne_one
      · exact absurd h1 hpq
    · exact ⟨p, hp, hpD, hpdq⟩
  -- The classification of `T`.
  by_cases hqc : q ∣ c
  · -- Case (B): `T` is an atom.
    have hcT : c ≤ T := Nat.le_of_dvd hTpos hc_dvd
    have hTc : T ≤ c := by
      rw [hTdef]
      exact Nat.find_min' hex ⟨hc_adm, hc_gt1, hqc⟩
    have hceq : c = T := le_antisymm hcT hTc
    have hT_atom : ∀ f : ℕ, f ∣ T → f ≠ T → ¬ Adm a f := by
      intro f hf hfne hfadm
      exact hc_atom f (by rwa [← hceq] at hf) (by rwa [← hceq] at hfne) hfadm
    exact Submission.case_qdiv_first_atom a ha hgap hsmall hH d e q hd hdmin he hemin
      hdne hq hqD hqd hqe hcommon hA1 hA2 hA3 T hT_gt1 hT_adm hT_q hT_min hT_atom
  · -- Case (A): `T = q * c`.
    obtain ⟨k, hk⟩ := hc_dvd
    have hqk : q ∣ k := by
      have hqck : q ∣ c * k := by rw [← hk]; exact hT_q
      rcases (hq.dvd_mul).mp hqck with h | h
      · exact absurd h hqc
      · exact h
    obtain ⟨h, hh⟩ := hqk
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, Nat.mul_zero] at hk
        omega
      · exact hpos
    have hhpos : 0 < h := by
      rcases Nat.eq_zero_or_pos h with h0 | hpos
      · rw [h0, Nat.mul_zero] at hh
        omega
      · exact hpos
    have hh1 : h = 1 := by
      by_contra hne
      have hge2 : 2 ≤ h := by omega
      have hlt : c * q < T := by
        rw [hk, hh]
        have hqk' : q < q * h := by nlinarith
        exact Nat.mul_lt_mul_of_pos_left hqk' hcpos
      have hadm : Adm a (c * q) := adm_mul ha hc_adm (by omega : 1 ≤ q)
      have hqcq : q ∣ c * q := dvd_mul_left q c
      exact hT_min (c * q) hadm (by nlinarith [hc_gt1, hq.two_le]) hlt hqcq
    have hTeq : T = q * c := by
      rw [hk, hh, hh1, Nat.mul_one, Nat.mul_comm]
    exact Submission.case_qdiv_first_product a ha hgap hsmall hH d e q hd hdmin he hemin
      hdne hq hqD hqd hqe hcommon hA1 hA2 hA3 T c hT_gt1 hT_adm hT_q hT_min hc_adm
      hc_atom hqc hTeq
