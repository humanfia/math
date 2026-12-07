import Mathlib

private lemma putnam_2025_b3_le_totient_prime_pow {p e : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) :
    e ≤ (p ^ e).totient := by
  rcases e with _ | r
  · simp
  · rw [Nat.totient_prime_pow hp (Nat.succ_pos r)]
    have hr : r + 1 ≤ 2 ^ r := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have h2p : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left (by omega) r
    have hle : p ^ r ≤ p ^ r * (p - 1) :=
      Nat.le_mul_of_pos_right (p ^ r) (by omega)
    exact hr.trans (h2p.trans hle)

private lemma putnam_2025_b3_factorization_prime_le_totient {p k : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hk : k ≠ 0) :
    k.factorization p ≤ k.totient := by
  have hpow : p ^ k.factorization p ∣ k :=
    (hp.pow_dvd_iff_le_factorization hk).2 le_rfl
  have htdvd : (p ^ k.factorization p).totient ∣ k.totient :=
    Nat.totient_dvd_of_dvd hpow
  exact (putnam_2025_b3_le_totient_prime_pow hp hp_ge).trans
    (Nat.le_of_dvd (Nat.totient_pos.mpr (pos_iff_ne_zero.mpr hk)) htdvd)

private lemma putnam_2025_b3_prime_dvd_135 {p : ℕ} (hp : p.Prime) (h : p ∣ 135) :
    p = 3 ∨ p = 5 := by
  have hp_le : p ≤ 135 := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> try norm_num at hp <;> try norm_num at h <;> simp

private lemma putnam_2025_b3_coprime_135_prime_pow {p e : ℕ}
    (hp : p.Prime) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    Nat.Coprime 135 (p ^ e) := by
  have hcop : Nat.Coprime 135 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    rcases putnam_2025_b3_prime_dvd_135 hp h with rfl | rfl
    · exact h3 rfl
    · exact h5 rfl
  exact hcop.pow_right e

private lemma putnam_2025_b3_key_dvd (k : ℕ) (hk : 1 < k) :
    k ∣ 2025 ^ k.totient - 15 ^ k.totient := by
  let n := k.totient
  have hk0 : k ≠ 0 := by omega
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.totient_pos.mpr (by omega)
  have hdiff : 2025 ^ n - 15 ^ n = 15 ^ n * (135 ^ n - 1) := by
    calc
      2025 ^ n - 15 ^ n = (15 * 135) ^ n - 15 ^ n := by norm_num
      _ = 15 ^ n * 135 ^ n - 15 ^ n := by rw [mul_pow]
      _ = 15 ^ n * (135 ^ n - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hdiff_ne : 2025 ^ n - 15 ^ n ≠ 0 := by
    have hlt : 15 ^ n < 2025 ^ n :=
      Nat.pow_lt_pow_left (by norm_num) hnpos.ne'
    exact Nat.sub_ne_zero_of_lt hlt
  have hmain : k ∣ 2025 ^ n - 15 ^ n := by
    apply (Nat.factorization_prime_le_iff_dvd hk0 hdiff_ne).mp
    intro p hp
    let e := k.factorization p
    by_cases he : e = 0
    · simp [e, he]
    have hpk : p ^ e ∣ k :=
      (hp.pow_dvd_iff_le_factorization hk0).2 (by simp [e])
    have hpN : p ^ e ∣ 2025 ^ n - 15 ^ n := by
      by_cases hp3 : p = 3
      · subst p
        have he_le : e ≤ n := by
          dsimp [e, n]
          exact putnam_2025_b3_factorization_prime_le_totient
            (by norm_num : Nat.Prime 3) (by norm_num) hk0
        have hdiv15 : 3 ^ e ∣ 15 ^ n :=
          (pow_dvd_pow 3 he_le).trans
            (pow_dvd_pow_of_dvd (by norm_num : 3 ∣ 15) n)
        simpa [hdiff] using dvd_mul_of_dvd_left hdiv15 (135 ^ n - 1)
      · by_cases hp5 : p = 5
        · subst p
          have he_le : e ≤ n := by
            dsimp [e, n]
            exact putnam_2025_b3_factorization_prime_le_totient
              (by norm_num : Nat.Prime 5) (by norm_num) hk0
          have hdiv15 : 5 ^ e ∣ 15 ^ n :=
            (pow_dvd_pow 5 he_le).trans
              (pow_dvd_pow_of_dvd (by norm_num : 5 ∣ 15) n)
          simpa [hdiff] using dvd_mul_of_dvd_left hdiv15 (135 ^ n - 1)
        · have hcop : Nat.Coprime 135 (p ^ e) :=
            putnam_2025_b3_coprime_135_prime_pow hp hp3 hp5
          have htdvd : (p ^ e).totient ∣ k.totient :=
            Nat.totient_dvd_of_dvd hpk
          rcases htdvd with ⟨c, hc⟩
          have hmod0 : 135 ^ (p ^ e).totient ≡ 1 [MOD p ^ e] :=
            Nat.ModEq.pow_totient hcop
          have hmod : 135 ^ n ≡ 1 [MOD p ^ e] := by
            dsimp [n]
            rw [hc, pow_mul]
            simpa using hmod0.pow c
          have hone : 1 ≤ 135 ^ n := one_le_pow₀ (by norm_num : 1 ≤ 135)
          have hdivsecond : p ^ e ∣ 135 ^ n - 1 :=
            (Nat.modEq_iff_dvd' hone).mp hmod.symm
          simpa [hdiff] using dvd_mul_of_dvd_right hdivsecond (15 ^ n)
    exact (hp.pow_dvd_iff_le_factorization hdiff_ne).1 hpN
  simpa [n] using hmain

abbrev putnam_2025_b3_solution : Prop := True
-- True

/--
Suppose $S$ is a nonempty set of positive integers with the property that if $n$ is in $S$,
then every positive divisor of $2025^n - 15^n$ is in $S$. Must $S$ contain all positive integers?
-/
theorem putnam_2025_b3 :
    putnam_2025_b3_solution ↔
    ∀ S : Set ℕ,
      S.Nonempty →
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ (2025 ^ n - 15 ^ n) → d ∈ S) →
      S = {n : ℕ | 0 < n} := by
  constructor
  · intro _ S hSnonempty hSpos hSclosed
    rcases hSnonempty with ⟨m, hmS⟩
    have h_one_mem : 1 ∈ S := by
      exact hSclosed m hmS 1 (by norm_num) (one_dvd _)
    have hall : ∀ k : ℕ, 0 < k → k ∈ S := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          intro hkpos
          by_cases hk1 : k = 1
          · simpa [hk1] using h_one_mem
          · have hkgt : 1 < k := by omega
            have htot_pos : 0 < k.totient := Nat.totient_pos.mpr hkpos
            have htot_lt : k.totient < k := Nat.totient_lt k hkgt
            have htot_mem : k.totient ∈ S := ih k.totient htot_lt htot_pos
            exact hSclosed k.totient htot_mem k hkpos (putnam_2025_b3_key_dvd k hkgt)
    apply Set.ext
    intro k
    constructor
    · intro hkS
      exact hSpos k hkS
    · intro hkpos
      exact hall k hkpos
  · intro _
    trivial
