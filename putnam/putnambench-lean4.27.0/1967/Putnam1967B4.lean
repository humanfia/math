import Mathlib

open Nat

private lemma odd_finset_prod_iff {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    Odd (∏ x ∈ s, f x) ↔ ∀ x ∈ s, Odd (f x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    simp [Finset.prod_insert ha, Nat.odd_mul, ih]

private lemma nat_int_square_iff (m : ℕ) :
    (∃ j : ℤ, j ^ 2 = (m : ℤ)) ↔ IsSquare m := by
  rw [← Int.isSquare_natCast_iff (n := m)]
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.symm⟩

private lemma odd_card_divisors_iff_isSquare {m : ℕ} (hm : m ≠ 0) :
    Odd m.divisors.card ↔ IsSquare m := by
  classical
  constructor
  · intro hodd
    have hprod : Odd (∏ p ∈ m.primeFactors, (m.factorization p + 1)) := by
      simpa [Nat.card_divisors hm] using hodd
    have hfacOdd : ∀ p ∈ m.primeFactors, Odd (m.factorization p + 1) :=
      (odd_finset_prod_iff m.primeFactors (fun p => m.factorization p + 1)).mp hprod
    have hfacEven_mem : ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
      intro p hp
      exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (hfacOdd p hp))
    have hdiv2 : ∀ p, 2 ∣ m.factorization p := by
      intro p
      by_cases hp : p ∈ m.primeFactors
      · exact even_iff_two_dvd.mp (hfacEven_mem p hp)
      · have hzero : m.factorization p = 0 := by
          have hp' : p ∉ m.factorization.support := by
            simpa [Nat.support_factorization] using hp
          exact Finsupp.notMem_support_iff.mp hp'
        simp [hzero]
    let factors := m.factorization.mapRange (fun e => e / 2) (Nat.zero_div 2)
    let c := factors.prod (fun p e => p ^ e)
    have hprime : ∀ p, p ∈ factors.support → Nat.Prime p := by
      intro p hp
      exact Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
    have hcne : c ≠ 0 := by
      simp [c, factors]
    have hcm : c ^ 2 = m := by
      apply Nat.eq_of_factorization_eq (pow_ne_zero 2 hcne) hm
      intro p
      rw [Nat.factorization_pow, show c = factors.prod (fun p e => p ^ e) from rfl,
        Nat.prod_pow_factorization_eq_self hprime]
      simp [factors, Nat.mul_div_cancel' (hdiv2 p)]
    exact ⟨c, hcm.symm.trans (pow_two c)⟩
  · intro hsq
    obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq m).mp hsq
    rw [Nat.card_divisors hm]
    refine (odd_finset_prod_iff m.primeFactors (fun p => m.factorization p + 1)).mpr ?_
    intro p hp
    have heven : Even (m.factorization p) := by
      rw [hc, Nat.factorization_pow]
      simp
    exact Even.add_one heven

-- Note: uses (ℕ → Set.Icc 1 n → Bool) instead of (Set.Icc 0 n → Set.Icc 1 n → Bool)
/--
A certain locker room contains $n$ lockers numbered $1,2,3,\cdots,n$ and all are originally locked. An attendant performs a sequence of operations $T_1,T_2,\cdots,T_n$ whereby with the operation $T_k$, $1 \leq k \leq n$, the condition of being locked or unlocked is changed for all those lockers and only those lockers whose numbers are multiples of $k$. After all the $n$ operations have been performed it is observed that all lockers whose numbers are perfect squares (and only those lockers) are now open or unlocked. Prove this mathematically.
-/
theorem putnam_1967_b4
(n : ℕ)
(lockers : ℕ → Set.Icc 1 n → Bool)
(npos : n ≥ 1)
(hlockers0 : ∀ i : Set.Icc 1 n, lockers 0 i = false)
(hlockersk : ∀ k ∈ Set.Icc 1 n, ∀ i : Set.Icc 1 n, lockers k i = if k ∣ i then !(lockers (k - 1) i) else (lockers (k - 1) i))
: ∀ i : Set.Icc 1 n, lockers n i ↔ (∃ j : ℤ, j ^ 2 = i) :=
by
  classical
  have _ : 1 ≤ n := npos
  intro i
  let m : ℕ := i
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one i.2.1
  have hmne : m ≠ 0 := Nat.ne_of_gt hmpos
  have hstate :
      ∀ k ≤ n, lockers k i =
        decide (Odd ((Finset.Icc 1 k).filter (fun d : ℕ => d ∣ m)).card) := by
    intro k hk
    induction k with
    | zero =>
        simp [hlockers0 i]
    | succ k ih =>
        have hk' : k ≤ n := Nat.le_of_succ_le hk
        have hmem : k.succ ∈ Set.Icc 1 n := ⟨Nat.succ_pos k, hk⟩
        rw [hlockersk k.succ hmem i]
        have hprev :
            lockers (k.succ - 1) i =
              decide (Odd ((Finset.Icc 1 k).filter (fun d : ℕ => d ∣ m)).card) := by
          simpa using ih hk'
        rw [hprev]
        have hIcc : Finset.Icc 1 k.succ = insert k.succ (Finset.Icc 1 k) := by
          ext d
          simp
          omega
        have hnotmem : k.succ ∉ (Finset.Icc 1 k).filter (fun d : ℕ => d ∣ m) := by
          simp
        by_cases hdvd : k.succ ∣ m
        · rw [if_pos hdvd, hIcc]
          simp only [Finset.filter_insert, hdvd, ↓reduceIte]
          rw [Finset.card_insert_of_notMem hnotmem]
          by_cases hodd : Odd ((Finset.Icc 1 k).filter (fun d : ℕ => d ∣ m)).card
          · have hnotSucc :
                ¬ Odd (((Finset.Icc 1 k).filter (fun d : ℕ => d ∣ m)).card + 1) :=
              Nat.not_odd_iff_even.mpr (Odd.add_one hodd)
            simp [hodd, hnotSucc]
          · have hSucc :
                Odd (((Finset.Icc 1 k).filter (fun d : ℕ => d ∣ m)).card + 1) :=
              Even.add_one (Nat.not_odd_iff_even.mp hodd)
            simp [hodd, hSucc]
        · rw [if_neg hdvd, hIcc]
          simp [Finset.filter_insert, hdvd]
  have hnstate := hstate n le_rfl
  have hdivset : (Finset.Icc 1 n).filter (fun d : ℕ => d ∣ m) = m.divisors := by
    apply Finset.ext
    intro d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_hdpos, _hdle⟩, hdvd⟩
      exact ⟨hdvd, hmne⟩
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hmpos,
        le_trans (Nat.le_of_dvd hmpos hdvd) i.2.2⟩, hdvd⟩
  change lockers n i = true ↔ (∃ j : ℤ, j ^ 2 = (m : ℤ))
  rw [hnstate, hdivset]
  simp [odd_card_divisors_iff_isSquare hmne, nat_int_square_iff m]
