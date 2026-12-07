import Mathlib
import ChallengeDeps
import Submission.Obl.periodic_implies_main
import Submission.Obl.admissible_term
import Submission.Obl.bad_atom_pair
set_option linter.unusedVariables false

/-!
# `Submission.case_qdiv_first_atom`

Case B of the exclusion of two atoms with exactly one common prime `q > a 0`: the least
positive `q`-divisible admissible number `T` is an atom.

Prose proof.  Write `D := a 0`, `Adm b := ∀ n, 1 < gcd b (a n)`, atoms are admissible numbers
with no proper admissible divisor, and put `s := T / q`, so `T = q s` and `T >= q > D`.

1. `s ∉ A` (it is a proper divisor of the atom `T`), while `D ∈ A` and `q ∤ D`.
2. Every `q`-free admissible `u` satisfies `1 < gcd u s`: `u` meets the term `T = q s` (as `T`
   is admissible and above `D`, hence a term), and no common prime can be `q`.
3. Hence the admissible `q`-free `u := D` gives `s ≤ D`, and `s ∉ A` gives `s ≠ D`, so
   `s < D < q`; in particular `q ∤ s`.  Moreover `s >= 2`: if `s = 1` then `T = q` is a term,
   every atom meets it, so every atom is divisible by `q`; but `D` has an atom divisor.
4. Take a term `x` with `gcd x s = 1` (exists since `s ∉ A`) and let `c` be its least
   admissible divisor.  Then `c` is an atom and `gcd c s = 1`.  If `q ∤ c`, then by 2. the
   q-free admissible `c` meets `T = q s` in a prime different from `q`, i.e. `1 < gcd c s`,
   which is impossible; so `c = q m` with `gcd m s = 1`.
5. Let `j >= 1` be the least integer with `q <= s ^ j`.  Then `s ^ (j-1) < q`, so
   `w := s ^ j` satisfies `D < q <= w < q s = T`.  As `q ∤ s` and `gcd m s = 1`, `w` is coprime
   to the atom `c = q m`, hence `w ∉ A`; and `w > D`.
6. Let `N` be the least index with `w <= a N`; `N ≠ 0` as `a 0 = D < w`, and `w ≠ a N` since
   `w ∉ A`, so `a (N-1) < w < a N`.  The minimality clause of `IsValidSeq` gives a term
   `a i < w` coprime to `w`.  That term is admissible: if `q ∣ a i` it is at least `T > w`,
   and if `q ∤ a i` then, by 2., it meets `s ∣ w`.  Both contradict `gcd (a i) w = 1`.
-/

namespace Submission.Obl.case_qdiv_first_atom

open Submission.Obl.periodic_implies_main

end Submission.Obl.case_qdiv_first_atom

open Submission.Obl.periodic_implies_main

theorem Submission.case_qdiv_first_atom : ∀ a : ℕ → ℕ, IsValidSeq a → (∀ n : ℕ, a (n + 1) ≤ a n + a 0) → (∀ d : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → 1 < d → ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d) → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → a 0 < b → ∃ m : ℕ, b = a m) → ∀ d e q : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → (∀ f : ℕ, f ∣ d → f ≠ d → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → (∀ n : ℕ, 1 < Nat.gcd e (a n)) → (∀ f : ℕ, f ∣ e → f ≠ e → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → d ≠ e → Nat.Prime q → a 0 < q → q ∣ d → q ∣ e → (∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ e → p = q) → (∀ u : ℕ, (∀ n : ℕ, 1 < Nat.gcd u (a n)) → ¬ q ∣ u → 1 < Nat.gcd u (d / q) ∧ 1 < Nat.gcd u (e / q)) → (∀ X : ℕ, a 0 ≤ X → ∃ n : ℕ, X < a n ∧ a n ≤ X + 2 * (a 0) ∧ ¬ q ∣ a n) → (∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d / q) → ∀ T : ℕ, 1 < T → (∀ n : ℕ, 1 < Nat.gcd T (a n)) → q ∣ T → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → 1 < b → b < T → ¬ q ∣ b) → (∀ f : ℕ, f ∣ T → f ≠ T → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → False := by
  intro a ha hgap hsmall hH d e q hd hdmin he hemin hdne hq hqD hqd hqe hcommon
    hA1 hA2 hA3 T hT1 hTadm hTq hTmin hTatom
  classical
  -- `T > a 0`
  have hDT : a 0 < T := by
    have hqT : q ≤ T := Nat.le_of_dvd (by omega) hTq
    omega
  -- write `T = q * s`
  obtain ⟨s, hs⟩ := hTq
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, Nat.mul_zero] at hs
      omega
    · exact h
  -- `s` is a proper divisor of `T`
  have hsdvd : s ∣ T := ⟨q, by rw [hs, Nat.mul_comm]⟩
  have hsne : s ≠ T := by
    intro h
    have h1 : T = q * T := by rw [h] at hs; exact hs
    have hq1 : q = 1 :=
      Nat.mul_right_cancel (by omega : 0 < T) (by rw [Nat.one_mul]; exact h1.symm)
    have hq2 : 2 ≤ q := hq.two_le
    omega
  have hs_notadm : ¬ (∀ n : ℕ, 1 < Nat.gcd s (a n)) := hTatom s hsdvd hsne
  -- (2) every q-free admissible `u` meets `s`
  have key : ∀ u : ℕ, (∀ n : ℕ, 1 < Nat.gcd u (a n)) → ¬ q ∣ u → 1 < Nat.gcd u s := by
    intro u hu hqu
    obtain ⟨t, ht⟩ := hH T hTadm hDT
    have hguT : 1 < Nat.gcd u T := by
      rw [ht]
      exact hu t
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd u T) (by omega)
    have hpu : p ∣ u := hpg.trans (Nat.gcd_dvd_left u T)
    have hpT : p ∣ T := hpg.trans (Nat.gcd_dvd_right u T)
    have hps : p ∣ s := by
      have hmul : p ∣ q * s := by rw [← hs]; exact hpT
      rcases hp.dvd_mul.mp hmul with h | h
      · rcases (Nat.dvd_prime hq).mp h with h1 | h1
        · exact absurd h1 hp.ne_one
        · rw [h1] at hpu
          exact absurd hpu hqu
      · exact h
    exact lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right u hspos) (Nat.dvd_gcd hpu hps))
  -- (3) `s <= a 0`
  have hsle : s ≤ a 0 := by
    have hDadm : (∀ n : ℕ, 1 < Nat.gcd (a 0) (a n)) := adm_term ha 0
    have hmul : (∀ n : ℕ, 1 < Nat.gcd (a 0 * q) (a n)) :=
      Submission.Obl.bad_atom_pair.adm_mul ha hDadm (show 1 ≤ q by omega)
    have hgt1 : 1 < a 0 * q := by
      have h1 := ha.1 0
      have h2 : 0 < q := hq.pos
      nlinarith
    have hle : T ≤ a 0 * q := by
      by_contra h
      exact hTmin (a 0 * q) hmul hgt1 (by omega) (dvd_mul_left q (a 0))
    have h2 : q * s ≤ q * a 0 := by
      rw [← hs]
      calc T ≤ a 0 * q := hle
        _ = q * a 0 := Nat.mul_comm (a 0) q
    exact Nat.le_of_mul_le_mul_left h2 hq.pos
  have hs_lt_D : s < a 0 := by
    rcases lt_or_eq_of_le hsle with h | h
    · exact h
    · exfalso
      apply hs_notadm
      rw [h]
      exact adm_term ha 0
  have hqs : ¬ q ∣ s := by
    intro h
    have : q ≤ s := Nat.le_of_dvd hspos h
    omega
  -- (3b) `s >= 2`
  have hsge2 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with h | h
    · exfalso
      have hs1 : s = 1 := by omega
      have hTq_eq : T = q := by rw [hs, hs1, Nat.mul_one]
      have hqadm : (∀ n : ℕ, 1 < Nat.gcd q (a n)) := hTq_eq ▸ hTadm
      obtain ⟨t, ht⟩ := hH q hqadm hqD
      have hex_d : ∃ c' : ℕ, c' ∣ a 0 ∧ (∀ n : ℕ, 1 < Nat.gcd c' (a n)) :=
        ⟨a 0, dvd_rfl, adm_term ha 0⟩
      obtain ⟨c', hc'dvd, hc'adm⟩ := hex_d
      have hgcd : 1 < Nat.gcd c' q := by
        rw [ht]
        exact hc'adm t
      have hgq : Nat.gcd c' q = q := by
        rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right c' q) with h1 | h1
        · omega
        · exact h1
      have hq_c' : q ∣ c' := hgq ▸ Nat.gcd_dvd_left c' q
      have hq_D : q ∣ a 0 := hq_c'.trans hc'dvd
      have hle := Nat.le_of_dvd (by have := ha.1 0; omega) hq_D
      omega
    · exact h
  -- (4) an atom `c = q * m` with `gcd c s = 1` and `gcd m s = 1`
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, Nat.gcd s (a n) = 1 := by
    have h := hs_notadm
    simp only [not_forall, not_lt] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    have hpos : 0 < Nat.gcd s (a n) := Nat.gcd_pos_of_pos_right s (by have := ha.1 n; omega)
    omega
  have hex_c : ∃ c : ℕ, c ∣ a n₀ ∧ (∀ n : ℕ, 1 < Nat.gcd c (a n)) :=
    ⟨a n₀, dvd_rfl, adm_term ha n₀⟩
  set c := Nat.find hex_c with hcdef
  have hc_dvd : c ∣ a n₀ := (Nat.find_spec hex_c).1
  have hc_adm : ∀ n : ℕ, 1 < Nat.gcd c (a n) := (Nat.find_spec hex_c).2
  have hc_min : ∀ f : ℕ, f ∣ a n₀ → (∀ n : ℕ, 1 < Nat.gcd f (a n)) → c ≤ f := by
    intro f hf hfadm
    exact Nat.find_min' hex_c ⟨hf, hfadm⟩
  have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hc_dvd (by have := ha.1 n₀; omega)
  have hcs : Nat.gcd c s = 1 := by
    have hd : Nat.gcd c s ∣ Nat.gcd (a n₀) s :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left c s).trans hc_dvd) (Nat.gcd_dvd_right c s)
    have h0 : Nat.gcd (a n₀) s = 1 := by rw [Nat.gcd_comm]; exact hn₀
    rw [h0] at hd
    exact Nat.dvd_one.mp hd
  -- `q` divides the atom `c`
  have hqc : q ∣ c := by
    by_contra hqnc
    obtain ⟨t, ht⟩ := hH T hTadm hDT
    have hgcdcT : 1 < Nat.gcd c T := by
      rw [ht]
      exact hc_adm t
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd c T) (by omega)
    have hpc : p ∣ c := hpg.trans (Nat.gcd_dvd_left c T)
    have hpT : p ∣ T := hpg.trans (Nat.gcd_dvd_right c T)
    have hpq : p ≠ q := by
      intro h
      rw [h] at hpc
      exact hqnc hpc
    have hps : p ∣ s := by
      have hmul : p ∣ q * s := by rw [← hs]; exact hpT
      rcases hp.dvd_mul.mp hmul with h | h
      · rcases (Nat.dvd_prime hq).mp h with h1 | h1
        · exact absurd h1 hp.ne_one
        · exact absurd h1 hpq
      · exact h
    have : p ∣ Nat.gcd c s := Nat.dvd_gcd hpc hps
    rw [hcs] at this
    exact absurd this hp.not_dvd_one
  -- write `c = q * m` with `gcd m s = 1`
  obtain ⟨m, hm⟩ := hqc
  have hc_eq : c = q * m := hm
  have hms : Nat.gcd m s = 1 := by
    have hd : Nat.gcd m s ∣ Nat.gcd (q * m) s :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left m s).trans (dvd_mul_of_dvd_right (dvd_refl m) q))
        (Nat.gcd_dvd_right m s)
    rw [← hc_eq, hcs] at hd
    exact Nat.dvd_one.mp hd
  have hc_gt_D : a 0 < c := by
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.mul_zero] at hc_eq
        omega
      · exact h
    have hqle : q ≤ c := by
      rw [hc_eq]
      calc q = q * 1 := (Nat.mul_one q).symm
        _ ≤ q * m := Nat.mul_le_mul_left q hmpos
    omega
  -- (5) `w := s ^ j` with `D < w < T` and `gcd w c = 1`
  have hex_pow : ∃ k : ℕ, q ≤ s ^ k := by
    refine ⟨q, ?_⟩
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2 : 2 ^ q ≤ s ^ q := pow_le_pow_left' hsge2 q
    omega
  set j := Nat.find hex_pow with hjdef
  have hj_ge : q ≤ s ^ j := Nat.find_spec hex_pow
  have hj_min : ∀ k : ℕ, q ≤ s ^ k → j ≤ k := by
    intro k hk
    exact Nat.find_min' hex_pow hk
  have hj_pos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exfalso
      rw [h] at hj_ge
      simp only [Nat.pow_zero] at hj_ge
      omega
    · exact h
  have hj_pred_lt : s ^ (j - 1) < q := by
    by_contra h
    have hle : q ≤ s ^ (j - 1) := by omega
    have := hj_min (j - 1) hle
    omega
  set w := s ^ j with hwdef
  have hw_ge : q ≤ w := hj_ge
  have hw_gt_D : a 0 < w := by omega
  have hw_lt_T : w < T := by
    have hjeq : j = (j - 1) + 1 := by omega
    rw [hwdef, hjeq, pow_succ, hs]
    exact (Nat.mul_lt_mul_right hspos).mpr hj_pred_lt
  have hwc : Nat.gcd w c = 1 := by
    by_contra hne
    have hpos : 0 < Nat.gcd w c := Nat.gcd_pos_of_pos_right w hc_pos
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd w c) hne
    have hpw : p ∣ w := hpg.trans (Nat.gcd_dvd_left w c)
    have hpc : p ∣ c := hpg.trans (Nat.gcd_dvd_right w c)
    have hps : p ∣ s := by
      have h1 : p ∣ s ^ j := by rw [hwdef] at hpw; exact hpw
      exact hp.dvd_of_dvd_pow h1
    rw [hc_eq] at hpc
    rcases hp.dvd_mul.mp hpc with h | h
    · rcases (Nat.dvd_prime hq).mp h with h1 | h1
      · exact absurd h1 hp.ne_one
      · rw [h1] at hps
        have h2 : q ∣ Nat.gcd c s := Nat.dvd_gcd (by rw [hc_eq]; exact dvd_mul_right q m) hps
        rw [hcs] at h2
        exact absurd h2 hq.not_dvd_one
    · have h2 : p ∣ Nat.gcd m s := Nat.dvd_gcd h hps
      rw [hms] at h2
      exact absurd h2 hp.not_dvd_one
  -- `w` is not admissible
  have hw_notadm : ¬ (∀ n : ℕ, 1 < Nat.gcd w (a n)) := by
    intro hwadm
    obtain ⟨tc, htc⟩ := hH c hc_adm hc_gt_D
    have h1 : 1 < Nat.gcd w c := by
      rw [htc]
      exact hwadm tc
    rw [hwc] at h1
    omega
  -- (6) the last step
  have hex_N : ∃ k : ℕ, w ≤ a k := by
    refine ⟨w, ?_⟩
    have := Submission.Obl.admissible_term.add_two_le ha w
    omega
  set N := Nat.find hex_N with hNdef
  have hN_spec : w ≤ a N := Nat.find_spec hex_N
  have hN_min : ∀ k : ℕ, w ≤ a k → N ≤ k := by
    intro k hk
    exact Nat.find_min' hex_N hk
  have hN_ne : N ≠ 0 := by
    intro h
    rw [h] at hN_spec
    omega
  have hNm1 : N - 1 + 1 = N := by omega
  have han_lt : a (N - 1) < w := by
    by_contra h
    have hle : w ≤ a (N - 1) := by omega
    have := hN_min (N - 1) hle
    omega
  have hw_lt_aN : w < a N := by
    rcases lt_or_eq_of_le hN_spec with h | h
    · exact h
    · exfalso
      apply hw_notadm
      rw [h]
      exact adm_term ha N
  obtain ⟨i, hi_le, hi_gcd⟩ := (ha.2 (N - 1)).2.2 w han_lt (by rw [hNm1]; exact hw_lt_aN)
  have hai_lt : a i < w := by
    have hmono : a i ≤ a (N - 1) := (a_strictMono ha).monotone hi_le
    omega
  have hai_adm : ∀ n : ℕ, 1 < Nat.gcd (a i) (a n) := adm_term ha i
  have hai_gt1 : 1 < a i := ha.1 i
  by_cases hqai : q ∣ a i
  · have hge : T ≤ a i := by
      by_contra h
      exact hTmin (a i) hai_adm hai_gt1 (by omega) hqai
    omega
  · have h1 : 1 < Nat.gcd (a i) s := key (a i) hai_adm hqai
    have hsw : s ∣ w := by
      rw [hwdef]
      exact dvd_pow_self s (by omega : j ≠ 0)
    have hdle : Nat.gcd (a i) s ∣ Nat.gcd (a i) w :=
      Nat.dvd_gcd (Nat.gcd_dvd_left (a i) s) ((Nat.gcd_dvd_right (a i) s).trans hsw)
    have hpos2 : 0 < Nat.gcd (a i) w := Nat.gcd_pos_of_pos_right (a i) (by omega)
    have h2 : 1 < Nat.gcd (a i) w := lt_of_lt_of_le h1 (Nat.le_of_dvd hpos2 hdle)
    have h3 : Nat.gcd (a i) w = 1 := by rw [Nat.gcd_comm]; exact hi_gcd
    omega
