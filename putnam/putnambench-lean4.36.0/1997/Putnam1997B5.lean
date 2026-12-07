import Mathlib

def tetration : ℕ → ℕ → ℕ
  | _, 0 => 1
  | b, (m + 1) => b^(tetration b m)

private lemma tetration_two_succ_le : ∀ n : ℕ, n + 1 ≤ tetration 2 n
  | 0 => by simp [tetration]
  | n + 1 => by
      have h₁ : n + 2 ≤ 2 ^ (n + 1) :=
        Nat.succ_le_of_lt (Nat.lt_pow_self Nat.one_lt_two)
      have h₂ : 2 ^ (n + 1) ≤ 2 ^ tetration 2 n :=
        Nat.pow_le_pow_right (by omega) (tetration_two_succ_le n)
      exact h₁.trans (by simpa [tetration] using h₂)

private lemma tetration_two_modEq_of_le :
    ∀ m : ℕ, 0 < m → ∀ k : ℕ, m ≤ k →
      tetration 2 k ≡ tetration 2 (k - 1) [MOD m] := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hmpos k hmk
      by_cases hmone : m = 1
      · subst m
        exact Nat.modEq_one
      have hmne : m ≠ 0 := by omega
      let r := ordProj[2] m
      let q := ordCompl[2] m
      have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      have hkm2 : k - 2 + 1 = k - 1 := by omega
      have hk_growth : k ≤ tetration 2 (k - 1) := by
        simpa [hkm1] using tetration_two_succ_le (k - 1)
      have hm_le_pow : m ≤ 2 ^ tetration 2 (k - 2) := by
        exact hmk.trans (by simpa [← hkm2, tetration] using hk_growth)
      have hfac : m.factorization 2 ≤ tetration 2 (k - 2) :=
        Nat.factorization_le_of_le_pow hm_le_pow
      have hfac_curr : m.factorization 2 ≤ tetration 2 (k - 1) := by
        refine hfac.trans ?_
        rw [← hkm2, tetration]
        exact (Nat.lt_pow_self Nat.one_lt_two).le
      have hr_prev : r ∣ tetration 2 (k - 1) := by
        simpa [r, ← hkm2, tetration] using Nat.pow_dvd_pow 2 hfac
      have hr_curr : r ∣ tetration 2 k := by
        dsimp [r]
        rw [← hkm1, tetration]
        exact Nat.pow_dvd_pow 2 hfac_curr
      have hr :
          tetration 2 k ≡ tetration 2 (k - 1) [MOD r] :=
        (Nat.modEq_zero_iff_dvd.mpr hr_curr).trans
          (Nat.modEq_zero_iff_dvd.mpr hr_prev).symm
      have hq :
          tetration 2 k ≡ tetration 2 (k - 1) [MOD q] := by
        by_cases hqone : q = 1
        · simpa [hqone] using
            (Nat.modEq_one :
              tetration 2 k ≡ tetration 2 (k - 1) [MOD 1])
        have hqpos : 0 < q := by
          dsimp [q]
          exact Nat.ordCompl_pos 2 hmne
        have hqgt1 : 1 < q := by omega
        have hq_le_m : q ≤ m := by
          dsimp [q]
          exact Nat.ordCompl_le m 2
        have hphi_lt_m : q.totient < m :=
          (Nat.totient_lt q hqgt1).trans_le hq_le_m
        have hphi_pos : 0 < q.totient :=
          Nat.totient_pos.mpr hqpos
        have hphi_le_km1 : q.totient ≤ k - 1 :=
          Nat.le_sub_one_of_lt (hphi_lt_m.trans_le hmk)
        have hexp :
            tetration 2 (k - 1) ≡ tetration 2 (k - 2) [MOD q.totient] := by
          have h' := ih q.totient hphi_lt_m hphi_pos (k - 1) hphi_le_km1
          rw [Nat.sub_sub] at h'
          exact h'
        have hcop_two_q : (2 : ℕ).Coprime q := by
          dsimp [q]
          exact Nat.coprime_ordCompl Nat.prime_two hmne
        have hpow :
            2 ^ tetration 2 (k - 1) ≡ 2 ^ tetration 2 (k - 2) [MOD q] := by
          unfold Nat.ModEq at hexp ⊢
          calc
            2 ^ tetration 2 (k - 1) % q =
                2 ^ (tetration 2 (k - 1) % q.totient) % q :=
              Nat.pow_totient_mod (x := 2) (k := tetration 2 (k - 1)) (n := q)
                hqgt1 hcop_two_q
            _ = 2 ^ (tetration 2 (k - 2) % q.totient) % q := by
              rw [hexp]
            _ = 2 ^ tetration 2 (k - 2) % q :=
              (Nat.pow_totient_mod (x := 2) (k := tetration 2 (k - 2)) (n := q)
                hqgt1 hcop_two_q).symm
        unfold Nat.ModEq
        rw [show tetration 2 k % q = (2 ^ tetration 2 (k - 1)) % q by
          rw [← hkm1]
          rfl]
        rw [show tetration 2 (k - 1) % q = (2 ^ tetration 2 (k - 2)) % q by
          rw [← hkm2]
          rfl]
        simpa [Nat.ModEq] using hpow
      have hrq_coprime : r.Coprime q := by
        dsimp [r, q]
        simpa using
          (Nat.coprime_ordCompl Nat.prime_two hmne).pow_left (m.factorization 2)
      have hmod_rq :
          tetration 2 k ≡ tetration 2 (k - 1) [MOD r * q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hrq_coprime).mp ⟨hr, hq⟩
      simpa [r, q, Nat.ordProj_mul_ordCompl_eq_self] using hmod_rq
/--
Prove that for $n\geq 2$, \[\overbrace{2^{2^{\cdots^{2}}}}^{\mbox{$n$ terms}} \equiv \overbrace{2^{2^{\cdots^{2}}}}^{\mbox{$n-1$ terms}} \quad \pmod{n}.\]
-/
theorem putnam_1997_b5
(n : ℕ)
(hn : n ≥ 2)
: tetration 2 n ≡ tetration 2 (n-1) [MOD n] :=
  tetration_two_modEq_of_le n (by omega) n le_rfl
