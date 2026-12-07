import Mathlib

open Filter Topology Metric

/--
Let $S$ be a finite set of integers, each greater than 1.  Suppose that for each integer $n$ there is some $s\in S$ such that $\gcd(s,n)=1$ or $\gcd(s,n)=s$.  Show that there exist $s,t\in S$ such that $\gcd(s,t)$ is prime.
-/
theorem putnam_1999_b6
  (S : Finset ℤ)
  (hSgt : ∀ s, s ∈ S → s > 1)
  (hSgcd : ∀ n, ∃ s ∈ S, Int.gcd s n = 1 ∨ Int.gcd s n = s) :
  ∃ᵉ (s ∈ S) (t ∈ S), Prime (Int.gcd s t) :=
by
  classical
  by_contra hnone
  have hno : ∀ s, s ∈ S → ∀ t, t ∈ S → ¬ Prime (Int.gcd s t) := by
    intro s hs t ht hp
    exact hnone ⟨s, hs, t, ht, hp⟩
  let pOf : ℤ → ℕ := fun z => Nat.minFac z.natAbs
  let P : Finset ℕ := S.image pOf
  let N : ℕ := ∏ p ∈ P, p
  have hPprime : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, hzS, rfl⟩
    refine Nat.minFac_prime ?_
    intro hzabs
    have hzgt : z > 1 := hSgt z hzS
    have hnonneg : 0 ≤ z := by linarith
    have hcast : (z.natAbs : ℤ) = 1 := by exact_mod_cast hzabs
    rw [Int.natAbs_of_nonneg hnonneg] at hcast
    linarith
  have hpair : (↑P : Set ℕ).Pairwise (Function.onFun IsRelPrime fun p : ℕ => p) := by
    intro a ha b hb hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hPprime a ha) (hPprime b hb)).mpr hne)
  have hNsq : Squarefree N := by
    simpa [N] using
      (Finset.squarefree_prod_of_pairwise_isCoprime (s := P) (f := fun p : ℕ => p) hpair
        (fun p hp => (hPprime p hp).prime.squarefree))
  have hNne : N ≠ 0 := hNsq.ne_zero
  have hgcd_ne_one : ∀ u, u ∈ S → Int.gcd u (N : ℤ) ≠ 1 := by
    intro u hu hcop
    let pu : ℕ := pOf u
    have hpu_mem : pu ∈ P := Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hpu_prime : Nat.Prime pu := hPprime pu hpu_mem
    have hpu_dvd_u : (pu : ℤ) ∣ u := by
      exact (Int.ofNat_dvd_left).2 (Nat.minFac_dvd u.natAbs)
    have hpu_dvd_N_nat : pu ∣ N := by
      simpa [N] using (Finset.dvd_prod_of_mem (fun p : ℕ => p) hpu_mem)
    have hpu_dvd_N_int : (pu : ℤ) ∣ (N : ℤ) := by
      exact Int.natCast_dvd_natCast.mpr hpu_dvd_N_nat
    have hpu_dvd_gcd : pu ∣ Int.gcd u (N : ℤ) :=
      Int.dvd_gcd hpu_dvd_u hpu_dvd_N_int
    have hpu_dvd_one : pu ∣ 1 := by simpa [hcop] using hpu_dvd_gcd
    exact hpu_prime.not_dvd_one hpu_dvd_one
  rcases hSgcd (N : ℤ) with ⟨s, hsS, hs_case⟩
  rcases hs_case with hs_coprime | hs_gcd_eq_s
  · exact hgcd_ne_one s hsS hs_coprime
  have hs_dvd_N_int : s ∣ (N : ℤ) := by
    simpa [hs_gcd_eq_s] using (Int.gcd_dvd_right s (N : ℤ))
  have hsabs_dvd_N : s.natAbs ∣ N := by
    have := (Int.natAbs_dvd_natAbs).2 hs_dvd_N_int
    simpa using this
  have hspos : 0 < s := by linarith [hSgt s hsS]
  have hsabs_gt1 : 1 < s.natAbs := by
    have hcast : (1 : ℤ) < (s.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (le_of_lt hspos)]
      exact hSgt s hsS
    exact_mod_cast hcast
  have hsabs_ne0 : s.natAbs ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hsabs_gt1)
  rcases Nat.exists_prime_and_dvd (ne_of_gt hsabs_gt1) with ⟨p0, hp0, hp0dvd⟩
  have hp0mem : p0 ∈ s.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp0, hp0dvd, hsabs_ne0⟩
  let Q : Finset ℕ := s.natAbs.primeFactors
  have hQne : Q.Nonempty := ⟨p0, by simpa [Q] using hp0mem⟩
  let q : ℕ := Q.max' hQne
  have hqmem : q ∈ s.natAbs.primeFactors := by
    simpa [Q, q] using Finset.max'_mem Q hQne
  obtain ⟨hqprime, hqdvd_s, -⟩ := Nat.mem_primeFactors.mp hqmem
  have hq_max : ∀ r, Nat.Prime r → r ∣ s.natAbs → r ≤ q := by
    intro r hr hrd
    exact Finset.le_max' Q r (by
      have : r ∈ s.natAbs.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrd, hsabs_ne0⟩
      simpa [Q] using this)
  have hq_mem_P : q ∈ P := by
    have hq_dvd_N : q ∣ N := dvd_trans hqdvd_s hsabs_dvd_N
    have hq_mem_Npf : q ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqprime, hq_dvd_N, hNne⟩
    have hNpf : N.primeFactors = P := by
      simpa [N] using (Nat.primeFactors_prod (s := P) hPprime)
    simpa [hNpf] using hq_mem_Npf
  rcases Finset.mem_image.mp hq_mem_P with ⟨t, htS, ht_min⟩
  have hqdvd_t : q ∣ t.natAbs := by
    simpa [pOf, ht_min] using (Nat.minFac_dvd t.natAbs)
  have hq_min : ∀ r, Nat.Prime r → r ∣ t.natAbs → q ≤ r := by
    intro r hr hrt
    have hle := Nat.minFac_le_of_dvd hr.two_le hrt
    simpa [pOf, ht_min] using hle
  have hq_dvd_gcd : q ∣ Int.gcd s t :=
    Int.dvd_gcd ((Int.ofNat_dvd_left).2 hqdvd_s) ((Int.ofNat_dvd_left).2 hqdvd_t)
  have hsabs_sq : Squarefree s.natAbs := Squarefree.squarefree_of_dvd hsabs_dvd_N hNsq
  have hgcd_sq : Squarefree (Int.gcd s t) := by
    rw [Int.gcd_eq_natAbs]
    exact Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left _ _) hsabs_sq
  have hgcd_eq_q : Int.gcd s t = q := by
    refine (Nat.Squarefree.ext_iff hgcd_sq hqprime.prime.squarefree).mpr ?_
    intro r hr
    constructor
    · intro hrd
      have hrd_nat : r ∣ s.natAbs.gcd t.natAbs := by simpa [Int.gcd_eq_natAbs] using hrd
      have hrd_s : r ∣ s.natAbs := dvd_trans hrd_nat (Nat.gcd_dvd_left _ _)
      have hrd_t : r ∣ t.natAbs := dvd_trans hrd_nat (Nat.gcd_dvd_right _ _)
      have hr_eq_q : r = q := le_antisymm (hq_max r hr hrd_s) (hq_min r hr hrd_t)
      simp [hr_eq_q]
    · intro hrq
      rcases hqprime.eq_one_or_self_of_dvd r hrq with hr_one | hr_eq_q
      · exact False.elim (hr.ne_one hr_one)
      · simpa [hr_eq_q] using hq_dvd_gcd
  exact hno s hsS t htS (by simpa [hgcd_eq_q] using hqprime.prime)
