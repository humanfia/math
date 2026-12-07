import ChallengeDeps
import Submission.Helpers
open Imo2023P1

namespace Submission.Obl.Root

open Nat

/-- Every power of a prime satisfies the divisor condition. -/
theorem dividable_prime_pow {p m : ℕ} (hp : p.Prime) :
    Dividable (p ^ m) := by
  intro a b c hab
  obtain ⟨⟨ha_dvd, hb_dvd, hab_lt, hab_nb⟩, ⟨_, hc_dvd, hbc_lt, hbc_nb⟩⟩ := hab
  obtain ⟨i, hi_m, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
  obtain ⟨j, hj_m, hb_eq⟩ := (Nat.dvd_prime_pow hp).mp hb_dvd
  obtain ⟨l, hl_m, rfl⟩ := (Nat.dvd_prime_pow hp).mp hc_dvd
  have hij : i < j := by
    have h : p ^ i < p ^ j := by
      rw [← hb_eq]; exact hab_lt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h
  have hji : j = i + 1 := by
    rcases lt_or_eq_of_le (show i + 1 ≤ j from hij) with h | h
    · exfalso
      have hdiv : p ^ (i + 1) ∣ p ^ m := pow_dvd_pow p (by omega)
      have h1 : p ^ i < p ^ (i + 1) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
      have h2 : p ^ (i + 1) < p ^ j := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr h
      exact hab_nb ⟨p ^ (i + 1), hdiv, h1, by rw [hb_eq]; exact h2⟩
    · omega
  have hjl : j < l := by
    have h : p ^ j < p ^ l := by rw [← hb_eq]; exact hbc_lt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h
  have hlj : l = j + 1 := by
    rcases lt_or_eq_of_le (show j + 1 ≤ l from hjl) with h | h
    · exfalso
      have hdiv : p ^ (j + 1) ∣ p ^ m := pow_dvd_pow p (by omega)
      have h1 : p ^ j < p ^ (j + 1) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
      have h2 : p ^ (j + 1) < p ^ l := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr h
      exact hbc_nb ⟨p ^ (j + 1), hdiv, by rw [hb_eq]; exact h1, h2⟩
    · omega
  have hl2 : l = i + 2 := by omega
  rw [hb_eq, hji, hl2]
  exact dvd_add (pow_dvd_pow p (by omega)) (pow_dvd_pow p (by omega))

open Nat

set_option maxHeartbeats 1000000 in
/-- A number `n > 1` satisfying the divisor condition is a prime power. -/
theorem isPrimePow_of_dividable {n : ℕ} (hn1 : 1 < n) (hd : Dividable n) :
    IsPrimePow n := by
  classical
  have hn0 : n ≠ 0 := by omega
  set p : ℕ := n.minFac with hp_def
  have hp : p.Prime := by rw [hp_def]; exact Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := by rw [hp_def]; exact Nat.minFac_dvd n
  have hp_min : ∀ m : ℕ, 1 < m → m ∣ n → p ≤ m := by
    intro m hm hmn
    rw [hp_def]
    exact Nat.minFac_le_of_dvd (by omega) hmn
  let s : Finset ℕ := n.divisors
  let k : ℕ := s.card
  let D : Fin k → ℕ := s.orderEmbOfFin rfl
  have h1s : 1 ∈ s := by
    show 1 ∈ n.divisors
    exact Nat.one_mem_divisors.mpr hn0
  have hps : p ∈ s := by
    show p ∈ n.divisors
    exact Nat.mem_divisors.mpr ⟨hp_dvd, hn0⟩
  have hns : n ∈ s := by
    show n ∈ n.divisors
    exact Nat.mem_divisors_self n hn0
  have hk0 : 0 < k := by
    show 0 < s.card
    exact Finset.card_pos.mpr ⟨1, h1s⟩
  have hk2 : 2 ≤ k := by
    have hne : (1 : ℕ) ≠ p := by have := hp.two_le; omega
    have hsub : ({1, p} : Finset ℕ) ⊆ s := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h1s
      · rw [Finset.mem_singleton] at hx
        rw [hx]
        exact hps
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hcard
  have D_mem : ∀ i : Fin k, D i ∈ s := fun i => Finset.orderEmbOfFin_mem s rfl i
  have D_dvd : ∀ i : Fin k, D i ∣ n := fun i => (Nat.mem_divisors.mp (D_mem i)).1
  have D_pos : ∀ i : Fin k, 0 < D i := fun i => Nat.pos_of_mem_divisors (D_mem i)
  have D_lt : ∀ i j : Fin k, D i < D j ↔ i < j := fun i j => (s.orderEmbOfFin rfl).lt_iff_lt
  have D_le : ∀ i j : Fin k, D i ≤ D j ↔ i ≤ j := fun i j => (s.orderEmbOfFin rfl).le_iff_le
  have D_surj : ∀ c ∈ s, ∃ i : Fin k, D i = c := by
    intro c hc
    have hrange : Set.range D = (s : Set ℕ) := Finset.range_orderEmbOfFin s rfl
    exact Set.mem_range.mp (by rw [hrange]; exact hc)
  have D_zero : ∀ (h : 0 < k), D ⟨0, h⟩ = 1 := by
    intro h
    obtain ⟨j, hj⟩ := D_surj 1 h1s
    have h0j : (⟨0, h⟩ : Fin k) ≤ j := by
      rw [Fin.le_def]; exact Nat.zero_le _
    have hle : D ⟨0, h⟩ ≤ D j := (D_le _ _).mpr h0j
    rw [hj] at hle
    have hpos : 0 < D ⟨0, h⟩ := D_pos _
    omega
  have D_one : ∀ (h : 1 < k), D ⟨1, h⟩ = p := by
    intro h
    have hgt : 1 < D ⟨1, h⟩ := by
      have hlt : D ⟨0, hk0⟩ < D ⟨1, h⟩ := (D_lt _ _).mpr (by simp only [Fin.lt_def]; omega)
      rwa [D_zero hk0] at hlt
    have hple : D ⟨1, h⟩ ≤ p := by
      obtain ⟨j, hj⟩ := D_surj p hps
      have h0j : (⟨0, hk0⟩ : Fin k) < j := by
        rw [← D_lt, D_zero hk0, hj]
        exact hp.one_lt
      have h1j : (⟨1, h⟩ : Fin k) ≤ j := by
        rw [Fin.le_def]
        show 1 ≤ j.val
        have : 0 < j.val := h0j
        omega
      exact (D_le _ _).mpr h1j |>.trans_eq hj
    exact le_antisymm hple (hp_min _ hgt (D_dvd _))
  have D_last : ∀ (h : k - 1 < k), D ⟨k - 1, h⟩ = n := by
    intro h
    obtain ⟨j, hj⟩ := D_surj n hns
    have hjk : j ≤ (⟨k - 1, h⟩ : Fin k) := by
      rw [Fin.le_def]
      show (j : ℕ) ≤ k - 1
      have := j.isLt
      omega
    have h1 : D j ≤ D ⟨k - 1, h⟩ := (D_le _ _).mpr hjk
    rw [hj] at h1
    have h2 : D ⟨k - 1, h⟩ ≤ n := Nat.le_of_dvd (by omega) (D_dvd _)
    exact le_antisymm h2 h1
  have div_lt_div : ∀ {a b : ℕ}, a ∣ n → b ∣ n → a < b → n / b < n / a :=
    fun ha hb hab => (Nat.div_lt_div_left hn0 hb ha).mpr hab
  have D_rev : ∀ i : Fin k, D (Fin.rev i) = n / D i := by
    let f : Fin k → ℕ := fun i => n / D (Fin.rev i)
    have hfmem : ∀ i : Fin k, f i ∈ s := by
      intro i
      show n / D (Fin.rev i) ∈ n.divisors
      rw [Nat.mem_divisors]
      exact ⟨⟨D (Fin.rev i), by rw [Nat.mul_comm, Nat.mul_div_cancel' (D_dvd _)]⟩, hn0⟩
    have hfmono : StrictMono f := by
      intro i j hij
      show n / D (Fin.rev i) < n / D (Fin.rev j)
      exact div_lt_div (D_dvd _) (D_dvd _) ((D_lt _ _).mpr (Fin.rev_lt_rev.mpr hij))
    have hfeq : f = s.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl hfmem hfmono
    intro i
    have hh := congrFun hfeq (Fin.rev i)
    simpa [f, Fin.rev_rev] using hh.symm
  -- no divisor strictly between two consecutive sorted divisors
  have D_between : ∀ ⦃a b : ℕ⦄ (ha : a < k) (hb : b < k), b = a + 1 →
      ∀ c, c ∣ n → D ⟨a, ha⟩ < c → c < D ⟨b, hb⟩ → False := by
    intro a b ha hb hab c hcdvd h1 h2
    have hcs : c ∈ s := by
      show c ∈ n.divisors
      exact Nat.mem_divisors.mpr ⟨hcdvd, hn0⟩
    obtain ⟨l, hl⟩ := D_surj c hcs
    rw [← hl] at h1 h2
    have h1v : a < l.val := (D_lt _ _).mp h1
    have h2v : l.val < b := (D_lt _ _).mp h2
    omega
  have consec : ∀ (i : ℕ) (hi : i + 1 < k),
      ConsecutiveFactors n (D ⟨i, by omega⟩) (D ⟨i + 1, hi⟩) := by
    intro i hi
    refine ⟨D_dvd _, D_dvd _, ?_, ?_⟩
    · exact (D_lt _ _).mpr (by simp only [Fin.lt_def]; omega)
    · rintro ⟨c, hcdvd, h1, h2⟩
      exact D_between (by omega : i < k) hi rfl c hcdvd h1 h2
  -- the induction step
  have step : ∀ (j : ℕ) (hjk : j < k), 2 ≤ j → j ≤ k - 2 →
      (∀ i : Fin k, i.val < j → D i = p ^ i.val) → D ⟨j, hjk⟩ = p ^ j := by
    intro j hjk hj2 hjk2 H
    have hj1k : j - 1 < k := by omega
    have hj2k : j - 2 < k := by omega
    have hDj1 : D ⟨j - 1, hj1k⟩ = p ^ (j - 1) := H ⟨j - 1, hj1k⟩ (by simp; omega)
    have hDj2 : D ⟨j - 2, hj2k⟩ = p ^ (j - 2) := H ⟨j - 2, hj2k⟩ (by simp; omega)
    have ht0 : k - 1 - j < k := by omega
    have ht1 : k - 1 - j + 1 < k := by omega
    have ht2 : k - 1 - j + 2 < k := by omega
    have hcf1 : ConsecutiveFactors n (D ⟨k - 1 - j, ht0⟩) (D ⟨k - 1 - j + 1, ht1⟩) := by
      have hh := consec (k - 1 - j) (by omega)
      exact hh
    have hcf2 : ConsecutiveFactors n (D ⟨k - 1 - j + 1, ht1⟩) (D ⟨k - 1 - j + 2, ht2⟩) := by
      have hh := consec (k - 1 - j + 1) (by omega)
      exact hh
    have hcond := hd ⟨hcf1, hcf2⟩
    have e0 : (⟨k - 1 - j, ht0⟩ : Fin k) = Fin.rev ⟨j, hjk⟩ := by
      apply Fin.ext
      rw [Fin.val_rev]
      show k - 1 - j = k - (j + 1)
      omega
    have e1 : (⟨k - 1 - j + 1, ht1⟩ : Fin k) = Fin.rev ⟨j - 1, hj1k⟩ := by
      apply Fin.ext
      rw [Fin.val_rev]
      show k - 1 - j + 1 = k - (j - 1 + 1)
      omega
    have e2 : (⟨k - 1 - j + 2, ht2⟩ : Fin k) = Fin.rev ⟨j - 2, hj2k⟩ := by
      apply Fin.ext
      rw [Fin.val_rev]
      show k - 1 - j + 2 = k - (j - 2 + 1)
      omega
    rw [e0, e1, e2, D_rev, D_rev, D_rev, hDj1, hDj2] at hcond
    -- algebra
    have hpj1_dvd : p ^ (j - 1) ∣ n := by
      have := D_dvd ⟨j - 1, hj1k⟩
      rwa [hDj1] at this
    have hpstep : p ^ (j - 2) * p = p ^ (j - 1) := by
      rw [← pow_succ]
      congr 1
      omega
    have hB : p * (n / p ^ (j - 1)) = n / p ^ (j - 2) := by
      apply Nat.eq_div_of_mul_eq_right (c := p ^ (j - 2))
      · exact pow_ne_zero _ hp.pos.ne'
      · calc p ^ (j - 2) * (p * (n / p ^ (j - 1)))
            = (p ^ (j - 2) * p) * (n / p ^ (j - 1)) := by ring
          _ = p ^ (j - 1) * (n / p ^ (j - 1)) := by rw [hpstep]
          _ = n := Nat.mul_div_cancel' hpj1_dvd
    have hsum : n / p ^ (j - 1) + p * (n / p ^ (j - 1)) =
        (n / p ^ (j - 1)) * (p + 1) := by ring
    rw [← hB, hsum] at hcond
    obtain ⟨u, hu⟩ := hcond
    have hCpos : 0 < n / D ⟨j, hjk⟩ := by
      rw [Nat.div_pos_iff]
      exact ⟨D_pos _, Nat.le_of_dvd (by omega) (D_dvd _)⟩
    have hkey : D ⟨j, hjk⟩ * (p + 1) = p ^ (j - 1) * u := by
      have hCmul : D ⟨j, hjk⟩ * (n / D ⟨j, hjk⟩) = n := Nat.mul_div_cancel' (D_dvd _)
      have hAmul : p ^ (j - 1) * (n / p ^ (j - 1)) = n := Nat.mul_div_cancel' hpj1_dvd
      have heq : (D ⟨j, hjk⟩ * (p + 1)) * (n / D ⟨j, hjk⟩) =
          (p ^ (j - 1) * u) * (n / D ⟨j, hjk⟩) := by
        calc (D ⟨j, hjk⟩ * (p + 1)) * (n / D ⟨j, hjk⟩)
            = D ⟨j, hjk⟩ * (n / D ⟨j, hjk⟩) * (p + 1) := by ring
          _ = n * (p + 1) := by rw [hCmul]
          _ = (p ^ (j - 1) * (n / p ^ (j - 1))) * (p + 1) := by rw [hAmul]
          _ = p ^ (j - 1) * ((n / p ^ (j - 1)) * (p + 1)) := by ring
          _ = p ^ (j - 1) * ((n / D ⟨j, hjk⟩) * u) := by rw [hu]
          _ = (p ^ (j - 1) * u) * (n / D ⟨j, hjk⟩) := by ring
      exact Nat.eq_of_mul_eq_mul_right hCpos heq
    have hdvd_mul : p ^ (j - 1) ∣ D ⟨j, hjk⟩ * (p + 1) := ⟨u, hkey⟩
    have hcop : Nat.Coprime (p ^ (j - 1)) (p + 1) := by
      rw [Nat.coprime_pow_left_iff (by omega : 0 < j - 1)]
      simp
    have hpj_dvd_Dj : p ^ (j - 1) ∣ D ⟨j, hjk⟩ := hcop.dvd_of_dvd_mul_right hdvd_mul
    set m : ℕ := D ⟨j, hjk⟩ / p ^ (j - 1) with hm_def
    have hDjm : D ⟨j, hjk⟩ = p ^ (j - 1) * m := by
      rw [hm_def]
      exact (Nat.mul_div_cancel' hpj_dvd_Dj).symm
    have hm_pos : 0 < m := by
      have hthis : 0 < p ^ (j - 1) * m := by rw [← hDjm]; exact D_pos _
      exact Nat.pos_of_mul_pos_left hthis
    have hm_dvd : m ∣ n := by
      have h1 : m ∣ D ⟨j, hjk⟩ := ⟨p ^ (j - 1), by rw [mul_comm, hDjm]⟩
      exact h1.trans (D_dvd _)
    have hms : m ∈ s := by
      show m ∈ n.divisors
      exact Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩
    have hDj_gt : D ⟨j - 1, hj1k⟩ < D ⟨j, hjk⟩ := (D_lt _ _).mpr (by simp only [Fin.lt_def]; omega)
    rcases Nat.lt_or_ge (p ^ (j - 1)) m with hmbig | hmsmall
    · -- m > p^(j-1): impossible
      exfalso
      have hgt : D ⟨j - 1, hj1k⟩ < m := by rw [hDj1]; exact hmbig
      have hle : D ⟨j, hjk⟩ ≤ m := by
        by_contra hcon
        rw [not_le] at hcon
        exact D_between hj1k hjk (by omega : j = (j - 1) + 1) m hm_dvd hgt hcon
      have hp2 : 2 ≤ p ^ (j - 1) := by
        have h1 : 1 < p ^ (j - 1) := Nat.one_lt_pow (by omega : j - 1 ≠ 0) hp.one_lt
        omega
      have hbig : m < p ^ (j - 1) * m := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ (j - 1) * m := by
              exact Nat.mul_lt_mul_of_pos_right (by omega : 1 < p ^ (j - 1)) hm_pos
      omega
    · -- m ≤ p^(j-1)
      obtain ⟨l, hl⟩ := D_surj m hms
      have hle_l : l ≤ (⟨j - 1, hj1k⟩ : Fin k) := by
        rw [← D_le]
        rw [hl, hDj1]
        exact hmsmall
      have hlval : l.val ≤ j - 1 := hle_l
      have hl_lt : l.val < j := by omega
      have hm_eq : m = p ^ l.val := by rw [← hl]; exact H l hl_lt
      have hm_gt1 : 1 < m := by
        have hlt : p ^ (j - 1) < D ⟨j, hjk⟩ := by
          rw [← hDj1]; exact hDj_gt
        rw [hDjm] at hlt
        have h2 : p ^ (j - 1) * 1 < p ^ (j - 1) * m := by simpa using hlt
        exact Nat.lt_of_mul_lt_mul_left h2
      have hlval_ge1 : 1 ≤ l.val := by
        rcases Nat.eq_zero_or_pos l.val with h | h
        · rw [h, pow_zero] at hm_eq
          omega
        · omega
      by_cases hlval_ge2 : 2 ≤ l.val
      · exfalso
        have hDj_eq : D ⟨j, hjk⟩ = p ^ (j - 1 + l.val) := by
          rw [hDjm, hm_eq, ← pow_add]
        have hpj_dvd : p ^ j ∣ n := by
          have hpdvd : p ^ j ∣ p ^ (j - 1 + l.val) := pow_dvd_pow p (by omega)
          rw [← hDj_eq] at hpdvd
          exact hpdvd.trans (D_dvd _)
        have hlt1 : D ⟨j - 1, hj1k⟩ < p ^ j := by
          rw [hDj1]
          exact (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
        have hlt2 : p ^ j < D ⟨j, hjk⟩ := by
          rw [hDj_eq]
          exact (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
        exact D_between hj1k hjk (by omega : j = (j - 1) + 1) (p ^ j) hpj_dvd hlt1 hlt2
      · have hlval_eq : l.val = 1 := by omega
        rw [hDjm, hm_eq, hlval_eq, ← pow_add]
        congr 1
        omega
  -- main induction
  have main : ∀ j, j ≤ k - 2 → ∀ i : Fin k, i.val ≤ j → D i = p ^ i.val := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      have hival : i.val = 0 := Nat.le_zero.mp hi
      have hi0 : i = ⟨0, hk0⟩ := Fin.ext hival
      rw [hi0, D_zero hk0, pow_zero]
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_eq_of_le hi with hlt | heq
      · exact ih (by omega) i (by omega)
      · have hjk : j + 1 < k := by omega
        have hi_eq : i = ⟨j + 1, hjk⟩ := Fin.ext heq
        rw [hi_eq]
        by_cases hj0 : j = 0
        · subst hj0
          simpa using D_one (by omega : 0 + 1 < k)
        · have hjstep : 2 ≤ j + 1 := by omega
          have H : ∀ i : Fin k, i.val < j + 1 → D i = p ^ i.val := by
            intro i hi'
            exact ih (by omega) i (by omega)
          exact step (j + 1) hjk hjstep hj H
  have D_pow : ∀ (h : k - 2 < k), D ⟨k - 2, h⟩ = p ^ (k - 2) := by
    intro h
    exact main (k - 2) (by omega) ⟨k - 2, h⟩ (by show (k - 2 : ℕ) ≤ k - 2; omega)
  have hDk2 : ∀ (h : k - 2 < k), D ⟨k - 2, h⟩ = n / p := by
    intro h
    have h1k : 1 < k := by omega
    have hrev1 : Fin.rev (⟨1, h1k⟩ : Fin k) = ⟨k - 2, h⟩ := by
      apply Fin.ext
      rw [Fin.val_rev]
    rw [← hrev1, D_rev, D_one h1k]
  -- conclude n = p^(k-1)
  have hn_eq : n = p ^ (k - 1) := by
    have hmul : p * D ⟨k - 2, by omega⟩ = n := by
      rw [hDk2 (by omega)]
      exact Nat.mul_div_cancel' hp_dvd
    have hcalc : p * p ^ (k - 2) = p ^ (k - 1) := by
      calc p * p ^ (k - 2) = p ^ 1 * p ^ (k - 2) := by rw [pow_one]
        _ = p ^ (1 + (k - 2)) := by rw [pow_add]
        _ = p ^ (k - 1) := by congr 1; omega
    rw [← hmul, D_pow (by omega)]
    exact hcalc
  rw [isPrimePow_nat_iff]
  exact ⟨p, k - 1, hp, by omega, hn_eq.symm⟩

end Submission.Obl.Root

namespace Submission

theorem imo2023_p1 : solution_set = { n | 1 < n ∧ ¬n.Prime ∧ Dividable n } := by
  ext n
  change (¬ n.Prime ∧ IsPrimePow n) ↔ (1 < n ∧ ¬ n.Prime ∧ Dividable n)
  constructor
  · rintro ⟨hnp, hpp⟩
    obtain ⟨p, m, hp, hm, hpm⟩ := isPrimePow_nat_iff n |>.mp hpp
    refine ⟨?_, hnp, ?_⟩
    · rw [← hpm]
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    · rw [← hpm]
      exact Submission.Obl.Root.dividable_prime_pow hp
  · rintro ⟨hn1, hnp, hd⟩
    exact ⟨hnp, Submission.Obl.Root.isPrimePow_of_dividable hn1 hd⟩

end Submission
