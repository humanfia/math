import Mathlib

open scoped BigOperators

private def putnam1999A6Ratio (n : ℕ) : ℕ :=
  2 ^ (n - 1) * (2 ^ (n - 1) - 1)

private def putnam1999A6Closed (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (n - 1), putnam1999A6Ratio (i + 2)

private lemma putnam1999A6Closed_succ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    putnam1999A6Closed (n + 1) =
      putnam1999A6Closed n * putnam1999A6Ratio (n + 1) := by
  cases n with
  | zero => omega
  | succ m =>
      simp [putnam1999A6Closed, putnam1999A6Ratio, Finset.prod_range_succ,
        Nat.add_comm, Nat.add_left_comm, mul_comm, mul_assoc]

private lemma putnam1999A6Ratio_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < putnam1999A6Ratio n := by
  dsimp [putnam1999A6Ratio]
  exact Nat.mul_pos (Nat.pow_pos (by norm_num : 0 < 2))
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by norm_num)))

private lemma putnam1999A6Closed_pos (n : ℕ) :
    0 < putnam1999A6Closed n := by
  dsimp [putnam1999A6Closed]
  apply Finset.prod_pos
  intro i hi
  exact putnam1999A6Ratio_pos (by omega)

private lemma putnam1999A6Ratio_rec {n : ℕ} (hn : 4 ≤ n) :
    (putnam1999A6Ratio n : ℝ) =
      6 * (putnam1999A6Ratio (n - 1) : ℝ) -
        8 * (putnam1999A6Ratio (n - 2) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : m + 4 - 1 = m + 3 := by omega
  simp [putnam1999A6Ratio, h1, pow_succ]
  ring_nf

private lemma putnam1999A6Closed_step {m n : ℕ} (hm : 1 ≤ m)
    (h : n = m + 1) :
    putnam1999A6Closed n = putnam1999A6Closed m * putnam1999A6Ratio n := by
  subst h
  exact putnam1999A6Closed_succ_of_pos hm

private lemma putnam1999A6Closed_rec {n : ℕ} (hn : 4 ≤ n) :
    (putnam1999A6Closed n : ℝ) =
      (6 * (putnam1999A6Closed (n - 1) : ℝ)^2 *
            (putnam1999A6Closed (n - 3) : ℝ) -
          8 * (putnam1999A6Closed (n - 1) : ℝ) *
            (putnam1999A6Closed (n - 2) : ℝ)^2) /
        ((putnam1999A6Closed (n - 2) : ℝ) *
          (putnam1999A6Closed (n - 3) : ℝ)) := by
  have hs0 :
      putnam1999A6Closed (n - 2) =
        putnam1999A6Closed (n - 3) * putnam1999A6Ratio (n - 2) := by
    have hpos : 1 ≤ n - 3 := by omega
    have hadd : n - 2 = (n - 3) + 1 := by omega
    exact putnam1999A6Closed_step hpos hadd
  have hs1 :
      putnam1999A6Closed (n - 1) =
        putnam1999A6Closed (n - 2) * putnam1999A6Ratio (n - 1) := by
    have hpos : 1 ≤ n - 2 := by omega
    have hadd : n - 1 = (n - 2) + 1 := by omega
    exact putnam1999A6Closed_step hpos hadd
  have hs2 :
      putnam1999A6Closed n =
        putnam1999A6Closed (n - 1) * putnam1999A6Ratio n := by
    have hpos : 1 ≤ n - 1 := by omega
    have hadd : n = (n - 1) + 1 := by omega
    exact putnam1999A6Closed_step hpos hadd
  have hr := putnam1999A6Ratio_rec hn
  have hS2 : (putnam1999A6Closed (n - 2) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (putnam1999A6Closed_pos (n - 2)))
  have hS3 : (putnam1999A6Closed (n - 3) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (putnam1999A6Closed_pos (n - 3)))
  rw [hs2, hs1, hs0]
  push_cast
  rw [hr]
  field_simp [hS2, hS3]

private lemma putnam1999A6Closed_dvd {n : ℕ} (hn : 1 ≤ n) :
    n ∣ putnam1999A6Closed n := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd (putnam1999A6Closed n) n).2 ?_
  intro p k hp hpk
  cases k with
  | zero => simp
  | succ k =>
      by_cases hp2 : p = 2
      · subst hp2
        have hle : 2 ^ (k + 1) ≤ n := Nat.le_of_dvd (by omega) hpk
        have hklt : k < n - 1 := by
          have hltpow : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
          omega
        have hmem : k ∈ Finset.range (n - 1) := by simpa using hklt
        have hfactor : 2 ^ (k + 1) ∣ putnam1999A6Ratio (k + 2) := by
          dsimp [putnam1999A6Ratio]
          exact dvd_mul_right _ _
        have hprod : putnam1999A6Ratio (k + 2) ∣ putnam1999A6Closed n := by
          simpa [putnam1999A6Closed] using
            Finset.dvd_prod_of_mem (fun i => putnam1999A6Ratio (i + 2)) hmem
        exact dvd_trans hfactor hprod
      · let m := p ^ (k + 1)
        have hmpos : 0 < m := pow_pos hp.pos _
        have hmgt : 1 < m := Nat.one_lt_pow (by omega) hp.one_lt
        have hle : m ≤ n := Nat.le_of_dvd (by omega) hpk
        have hphi_pos : 0 < Nat.totient m := (Nat.totient_pos).2 hmpos
        have hphi_lt : Nat.totient m < m := Nat.totient_lt m hmgt
        have hmem : Nat.totient m - 1 ∈ Finset.range (n - 1) := by
          simp
          omega
        have hnotdvd : ¬ p ∣ 2 := by
          intro hpdvd
          rcases (Nat.dvd_prime Nat.prime_two).mp hpdvd with hpone | hptwo
          · exact hp.ne_one hpone
          · exact hp2 hptwo
        have hcop : Nat.Coprime 2 m := by
          dsimp [m]
          exact hp.coprime_pow_of_not_dvd hnotdvd
        have hmod : 2 ^ Nat.totient m ≡ 1 [MOD m] := by
          rw [Nat.ModEq, Nat.pow_totient_mod_eq_one hmgt hcop, Nat.mod_eq_of_lt hmgt]
        have hzero : 2 ^ Nat.totient m - 1 ≡ 0 [MOD m] := by
          have hone : 1 ≡ 1 [MOD m] := Nat.ModEq.refl 1
          have hsub := hmod.sub (Nat.one_le_pow _ _ (by norm_num : 0 < 2))
            (by norm_num) hone
          simpa using hsub
        have hpowdvd : m ∣ 2 ^ Nat.totient m - 1 :=
          Nat.modEq_zero_iff_dvd.mp hzero
        have hfactor : m ∣ putnam1999A6Ratio (Nat.totient m + 1) := by
          dsimp [putnam1999A6Ratio]
          exact dvd_mul_of_dvd_right hpowdvd _
        have hidx : Nat.totient m - 1 + 2 = Nat.totient m + 1 := by omega
        have hprod :
            putnam1999A6Ratio (Nat.totient m + 1) ∣ putnam1999A6Closed n := by
          have h := Finset.dvd_prod_of_mem
            (fun i => putnam1999A6Ratio (i + 2)) hmem
          simpa [putnam1999A6Closed, hidx] using h
        exact dvd_trans hfactor hprod

/--
The sequence $(a_n)_{n\geq 1}$ is defined by $a_1=1, a_2=2, a_3=24,$ and, for $n\geq 4$, \[a_n = \frac{6a_{n-1}^2a_{n-3} - 8a_{n-1}a_{n-2}^2}{a_{n-2}a_{n-3}}.\] Show that, for all n, $a_n$ is an integer multiple of $n$.
-/
theorem putnam_1999_a6
(a : ℤ → ℝ)
(ha1 : a 1 = 1)
(ha2 : a 2 = 2)
(ha3 : a 3 = 24)
(hange4 : ∀ n : ℕ, n ≥ 4 → a n = (6 * (a (n - 1))^2 * (a (n - 3)) - 8 * (a (n - 1)) * (a (n - 2))^2)/(a (n - 2) * a (n - 3)))
: ∀ n, n ≥ 1 → (∃ k : ℤ, a n = k * n) :=
by
  have ha_closed :
      ∀ n : ℕ, 1 ≤ n → a (n : ℤ) = (putnam1999A6Closed n : ℝ) := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        by_cases hsmall : n < 4
        · interval_cases n <;>
            norm_num [putnam1999A6Closed, putnam1999A6Ratio, ha1, ha2, ha3]
        · have hn4 : 4 ≤ n := by omega
          have hrec := hange4 n hn4
          have hc1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
          have hc2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
          have hc3 : (n : ℤ) - 3 = ((n - 3 : ℕ) : ℤ) := by omega
          rw [hrec, hc1, hc2, hc3]
          rw [ih (n - 1) (by omega) (by omega),
            ih (n - 2) (by omega) (by omega),
            ih (n - 3) (by omega) (by omega)]
          exact (putnam1999A6Closed_rec hn4).symm
  intro z hz
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
  have hm : 1 ≤ m := by omega
  rcases putnam1999A6Closed_dvd hm with ⟨c, hc⟩
  refine ⟨(c : ℤ), ?_⟩
  rw [ha_closed m hm, hc]
  norm_num [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc]
