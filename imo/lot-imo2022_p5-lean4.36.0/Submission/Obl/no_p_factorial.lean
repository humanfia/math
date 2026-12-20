import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.no_p_factorial`

For a prime `p ≥ 7` and `b ≥ p`, `p ^ p` is never `b! + p`.

Proof: if `p ^ p = b! + p` then `b! = p * (p ^ (p - 1) - 1)`.  Since `p ≤ b`, the
factorial `(p - 1)!` divides `b!`, and `(p - 1)!` is coprime to `p`, so
`(p - 1)! ∣ p ^ (p - 1) - 1`.  For `p = 7` this is checked by computation.  For
`p ≥ 11` we compare the `2`-adic valuations: writing `p - 1 = 2 ^ α * u` with `u` odd,
Legendre's formula gives `v₂((p - 1)!) = (p - 1) - s₂(p - 1) ≥ (2 ^ α - 1) * u`
(`s₂` is the binary digit sum, and `s₂(p - 1) = s₂(u) ≤ u`), while the lifting-the-exponent
formula gives `v₂(p ^ (p - 1) - 1) = v₂(p + 1) + 2 * α - 1`; a case analysis on `α`
shows the latter is strictly smaller, contradicting the divisibility.
-/



namespace Submission.Obl.no_p_factorial

lemma alpha_pos (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) : 1 ≤ padicValNat 2 (p - 1) := by
  have hpne : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hpne
  have hne : p - 1 ≠ 0 := by omega
  rw [show padicValNat 2 (p - 1) = multiplicity 2 (p - 1) by simp [padicValNat, hne]]
  apply one_le_padicValNat_of_dvd hne
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩

lemma two_pow_ge_linear3 (k : ℕ) (hk : 3 ≤ k) : k + 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    have h2 : 2 * (n + 4) ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
    omega

lemma two_pow_ge_linear4 (a : ℕ) (ha : 4 ≤ a) : 2 * a + 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    have h2 : 2 * (2 * n + 2) ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
    omega

lemma key_ineq (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    padicValNat 2 (p ^ (p - 1) - 1) < padicValNat 2 ((p - 1).factorial) := by
  have hpne : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hpne
  have hne : p - 1 ≠ 0 := by omega
  have hne_p : p ^ (p - 1) - 1 ≠ 0 := by
    have hle1 : p ≤ p ^ (p - 1) := Nat.le_self_pow (by omega) p
    omega
  have hne_fact : (p - 1).factorial ≠ 0 := Nat.factorial_ne_zero (p - 1)
  rw [show padicValNat 2 (p ^ (p - 1) - 1) = multiplicity 2 (p ^ (p - 1) - 1) by simp [padicValNat, hne_p],
      show padicValNat 2 ((p - 1).factorial) = multiplicity 2 ((p - 1).factorial) by simp [padicValNat, hne_fact]]
  set α := multiplicity 2 (p - 1) with hαdef
  set u := (p - 1) / 2 ^ α with hudef
  have hα1 : 1 ≤ α := by
    rw [hαdef]
    have h := alpha_pos p hp h11
    rw [show padicValNat 2 (p - 1) = multiplicity 2 (p - 1) by simp [padicValNat, hne]] at h
    exact h
  have hdvd : 2 ^ α ∣ p - 1 := by
    rw [hαdef]
    exact pow_padicValNat_dvd 2 (p - 1)
  have hpu : p - 1 = 2 ^ α * u := by
    rw [hudef]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hu0 : 0 < u := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at hpu
    omega
  have huodd : Odd u := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    have h2u : 2 ∣ u := even_iff_two_dvd.mp hev
    have hbad : 2 ^ (α + 1) ∣ p - 1 := by
      have hm := Nat.mul_dvd_mul_left (2 ^ α) h2u
      rw [← hpu] at hm
      rw [pow_succ]
      exact hm
    have hnot : ¬ 2 ^ (α + 1) ∣ p - 1 := by
      rw [hαdef]
      exact pow_succ_padicValNat_not_dvd (p := 2) hne
    exact hnot hbad
  have hleg : multiplicity 2 ((p - 1).factorial) = (p - 1) - (Nat.digits 2 (p - 1)).sum := by
    have h := Nat.Prime.sub_one_mul_multiplicity_factorial (p := 2) (hp := by norm_num) (n := p - 1)
    simpa using h
  have hdig : (Nat.digits 2 (p - 1)).sum = (Nat.digits 2 u).sum := by
    conv_lhs => rw [hpu]
    rw [Nat.digits_base_pow_mul (b := 2) (k := α) (m := u) (by norm_num) hu0]
    simp
  have hdle : (Nat.digits 2 u).sum ≤ u := Nat.digit_sum_le 2 u
  have hlow : (2 ^ α - 1) * u ≤ multiplicity 2 ((p - 1).factorial) := by
    rw [hleg, hdig]
    calc (2 ^ α - 1) * u = 2 ^ α * u - u := by rw [Nat.sub_mul, one_mul]
      _ = (p - 1) - u := by rw [← hpu]
      _ ≤ (p - 1) - (Nat.digits 2 u).sum := Nat.sub_le_sub_left hdle _
  have hx : ¬ 2 ∣ p := by
    intro h
    obtain ⟨k, hk⟩ := hpodd
    omega
  have heven : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hpodd
    exact ⟨k, by omega⟩
  have hLTE : multiplicity 2 (p ^ (p - 1) - 1) + 1 =
      multiplicity 2 (p + 1) + α + α := by
    have h := padicValNat.pow_two_sub_one (x := p) (n := p - 1) (by omega) hx hne heven
    simpa [hαdef, add_assoc] using h
  rcases eq_or_lt_of_le hα1 with hαeq | hαgt
  · -- α = 1
    have h1 : α = 1 := hαeq.symm
    have hpu2 : p - 1 = 2 * u := by rw [hpu, h1]; norm_num
    have hp2 : p = 2 * u + 1 := by omega
    have hu5 : 5 ≤ u := by omega
    set k := multiplicity 2 (u + 1) with hkdef
    have hβ : multiplicity 2 (p + 1) = 1 + k := by
      have hp1 : p + 1 = 2 * (u + 1) := by omega
      rw [hp1, padicValNat.mul (by norm_num) (by omega), ← hkdef, padicValNat_self]
    have huk : k + 3 ≤ u := by
      by_cases hk2 : k ≤ 2
      · omega
      · push Not at hk2
        have hdvd2 : 2 ^ k ∣ u + 1 := by rw [hkdef]; exact pow_padicValNat_dvd 2 (u + 1)
        have hle : 2 ^ k ≤ u + 1 := Nat.le_of_dvd (by omega) hdvd2
        have hlin : k + 4 ≤ 2 ^ k := two_pow_ge_linear3 k hk2
        omega
    have hlow1 : u ≤ multiplicity 2 ((p - 1).factorial) := by simpa [h1] using hlow
    rw [h1] at hLTE
    omega
  · -- 2 ≤ α
    have hαge : 2 ≤ α := by omega
    have hβ : multiplicity 2 (p + 1) = 1 := by
      have h4 : 4 ∣ p - 1 := by
        have h2 : 2 ^ 2 ∣ 2 ^ α := Nat.pow_dvd_pow 2 hαge
        exact h2.trans hdvd
      have h2dvd : 2 ∣ p + 1 := by
        obtain ⟨m, hm⟩ := hpodd
        exact ⟨m + 1, by omega⟩
      have h4not : ¬ 4 ∣ p + 1 := by
        intro h
        have hsub : 4 ∣ p + 1 - (p - 1) := Nat.dvd_sub h h4
        have h2eq : p + 1 - (p - 1) = 2 := by omega
        rw [h2eq] at hsub
        norm_num at hsub
      have hne1 : p + 1 ≠ 0 := by omega
      have h2le : 1 ≤ multiplicity 2 (p + 1) := by
        have h' : (2:ℕ) ^ 1 ∣ p + 1 := by simpa using h2dvd
        exact (padicValNat_dvd_iff_le hne1).mp h'
      have h4notle : ¬ 2 ≤ multiplicity 2 (p + 1) := by
        intro h
        have h' : (2:ℕ) ^ 2 ∣ p + 1 := by
          have h'' := (padicValNat_dvd_iff_le hne1).mpr h
          simpa using h''
        exact h4not h'
      omega
    have hineq : 2 * α + 1 ≤ (2 ^ α - 1) * u := by
      rcases eq_or_lt_of_le hαge with hα2eq | hαgt2
      · -- α = 2
        have hα2 : α = 2 := hα2eq.symm
        have hp2 : p = 4 * u + 1 := by
          have h' : p - 1 = 4 * u := by rw [hpu, hα2]; norm_num
          omega
        have hu3 : 3 ≤ u := by omega
        have hval : 2 ^ α - 1 = 3 := by rw [hα2]; norm_num
        rw [hval]
        omega
      · -- 3 ≤ α
        rcases eq_or_lt_of_le (by omega : 3 ≤ α) with hα3eq | hαgt3
        · -- α = 3
          have hα3 : α = 3 := hα3eq.symm
          have hp3 : p = 8 * u + 1 := by
            have h' : p - 1 = 8 * u := by rw [hpu, hα3]; norm_num
            omega
          have hu2 : 2 ≤ u := by omega
          have hval : 2 ^ α - 1 = 7 := by rw [hα3]; norm_num
          rw [hval]
          omega
        · -- 4 ≤ α
          have hα4 : 4 ≤ α := by omega
          have hlin : 2 * α + 2 ≤ 2 ^ α := two_pow_ge_linear4 α hα4
          have hmul : 2 ^ α - 1 ≤ (2 ^ α - 1) * u := Nat.le_mul_of_pos_right (2 ^ α - 1) hu0
          omega
    omega

end Submission.Obl.no_p_factorial

theorem Submission.no_p_factorial :
    ∀ b p : ℕ, 0 < b → Nat.Prime p → 7 ≤ p → p ≤ b → p ^ p ≠ Nat.factorial b + p := by
  intro b p hb hp h7 hpb heq
  have hb_fact : b.factorial = p * (p ^ (p - 1) - 1) := by
    have hp1 : p * p ^ (p - 1) = p ^ p := by
      rw [← pow_succ']
      congr 1
      omega
    have hb' : b.factorial = p * p ^ (p - 1) - p := by omega
    rw [hb', Nat.mul_sub_left_distrib, mul_one]
  have hdvd : (p - 1).factorial ∣ p ^ (p - 1) - 1 := by
    have h1 : (p - 1).factorial ∣ b.factorial := Nat.factorial_dvd_factorial (by omega)
    rw [hb_fact] at h1
    exact (hp.coprime_factorial_of_lt (by omega)).symm.dvd_of_dvd_mul_left h1
  rcases eq_or_lt_of_le h7 with hp7 | hp7
  · rw [← hp7] at hdvd
    norm_num at hdvd
  · have h11 : 11 ≤ p := by
      have h8 : p ≠ 8 := by rintro rfl; norm_num at hp
      have h9 : p ≠ 9 := by rintro rfl; norm_num at hp
      have h10 : p ≠ 10 := by rintro rfl; norm_num at hp
      omega
    have hlt : padicValNat 2 (p ^ (p - 1) - 1) < padicValNat 2 ((p - 1).factorial) :=
      Submission.Obl.no_p_factorial.key_ineq p hp h11
    have hne : p ^ (p - 1) - 1 ≠ 0 := by
      have hle1 : p ≤ p ^ (p - 1) := Nat.le_self_pow (by omega) p
      omega
    have hle2 : padicValNat 2 ((p - 1).factorial) ≤ padicValNat 2 (p ^ (p - 1) - 1) := by
      have hne_fact : (p - 1).factorial ≠ 0 := Nat.factorial_ne_zero (p - 1)
      rw [show padicValNat 2 ((p - 1).factorial) = multiplicity 2 ((p - 1).factorial) by simp [padicValNat, hne_fact],
          show padicValNat 2 (p ^ (p - 1) - 1) = multiplicity 2 (p ^ (p - 1) - 1) by simp [padicValNat, hne]]
      have h2 : 2 ^ multiplicity 2 ((p - 1).factorial) ∣ p ^ (p - 1) - 1 :=
        dvd_trans (pow_padicValNat_dvd 2 ((p - 1).factorial)) hdvd
      exact (padicValNat_dvd_iff_le hne).mp h2
    omega
