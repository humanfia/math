import ChallengeDeps
import Submission.Helpers

namespace Submission

/--
Let $m_0$ and $n_0$ be distinct positive integers. For every positive integer $k$,
define $m_k$ and $n_k$ to be the relatively prime positive integers such that
$$\frac{m_k}{n_k} = \frac{2m_{k-1} + 1}{2n_{k-1} + 1}.$$
Prove that $2m_k + 1$ and $2n_k + 1$ are relatively prime for all but finitely many
positive integers $k$.
-/
theorem putnam_2025_a1
  (m n : ℕ → ℕ)
  (hm : ∀ k : ℕ, 0 < m k)
  (hn : ∀ k : ℕ, 0 < n k)
  (h_distinct : m 0 ≠ n 0)
  (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
  (h_recurrence : ∀ k : ℕ,
    (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
  {k : ℕ | ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite := by
  -- (1) cross-multiplied recurrence over ℕ
  have hcross : ∀ k : ℕ, m (k + 1) * (2 * n k + 1) = n (k + 1) * (2 * m k + 1) := by
    intro k
    have h := h_recurrence k
    have hnz : (n (k + 1) : ℚ) ≠ 0 := by
      have := hn (k + 1); positivity
    have hdz : (2 * (n k : ℚ) + 1) ≠ 0 := by
      have := hn k; positivity
    rw [div_eq_div_iff hnz hdz] at h
    have : ((m (k + 1) * (2 * n k + 1) : ℕ) : ℚ) = ((n (k + 1) * (2 * m k + 1) : ℕ) : ℚ) := by
      push_cast
      linarith [h]
    exact_mod_cast this
  -- (2) the quotient e k and its two defining identities
  let e : ℕ → ℕ := fun k => (2 * m k + 1) / m (k + 1)
  have hdm : ∀ k, m (k + 1) ∣ 2 * m k + 1 := by
    intro k
    exact (h_coprime (k + 1) (Nat.succ_pos k)).dvd_of_dvd_mul_left ⟨2 * n k + 1, (hcross k).symm⟩
  have hdn : ∀ k, n (k + 1) ∣ 2 * n k + 1 := by
    intro k
    exact (h_coprime (k + 1) (Nat.succ_pos k)).symm.dvd_of_dvd_mul_left ⟨2 * m k + 1, hcross k⟩
  have he_m : ∀ k, e k * m (k + 1) = 2 * m k + 1 := fun k => Nat.div_mul_cancel (hdm k)
  have he_n : ∀ k, e k * n (k + 1) = 2 * n k + 1 := by
    intro k
    have hpos : 0 < m (k + 1) := hm (k + 1)
    have key : m (k + 1) * (e k * n (k + 1)) = m (k + 1) * (2 * n k + 1) := by
      rw [← mul_assoc, mul_comm (m (k + 1)) (e k), he_m k, mul_comm (2 * m k + 1) (n (k + 1))]
      exact (hcross k).symm
    exact Nat.eq_of_mul_eq_mul_left hpos key
  have he_pos : ∀ k, 0 < e k := by
    intro k
    have : 0 < e k * m (k + 1) := by rw [he_m k]; omega
    exact Nat.pos_of_mul_pos_right this
  have he_odd : ∀ k, Odd (e k) := by
    intro k
    exact Odd.of_dvd_nat (odd_two_mul_add_one (m k)) ⟨m (k + 1), (he_m k).symm⟩
  -- (3) the "distance" U and its recursion
  let U : ℕ → ℕ := fun k => ((m k : ℤ) - (n k : ℤ)).natAbs
  have hU : ∀ k, U (k + 1) * e k = 2 * U k := by
    intro k
    have key : (e k : ℤ) * ((m (k + 1) : ℤ) - (n (k + 1) : ℤ)) = 2 * ((m k : ℤ) - (n k : ℤ)) := by
      have hm' : (e k : ℤ) * (m (k + 1) : ℤ) = ((2 * m k + 1 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, he_m k]
      have hn' : (e k : ℤ) * (n (k + 1) : ℤ) = ((2 * n k + 1 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, he_n k]
      rw [mul_sub, hm', hn']
      push_cast
      ring
    have h1 : ((e k : ℤ) * ((m (k + 1) : ℤ) - (n (k + 1) : ℤ))).natAbs = e k * U (k + 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : (2 * ((m k : ℤ) - (n k : ℤ))).natAbs = 2 * U k := by
      rw [Int.natAbs_mul]
      rfl
    calc U (k + 1) * e k = e k * U (k + 1) := by ring
      _ = ((e k : ℤ) * ((m (k + 1) : ℤ) - (n (k + 1) : ℤ))).natAbs := h1.symm
      _ = (2 * ((m k : ℤ) - (n k : ℤ))).natAbs := by rw [key]
      _ = 2 * U k := h2
  -- (4) the product P and the key divisibility
  let P : ℕ → ℕ := fun k => ∏ i ∈ Finset.range k, e i
  have hP_succ : ∀ k, P (k + 1) = P k * e k := fun k => Finset.prod_range_succ e k
  have hUP : ∀ k, U k * P k = 2 ^ k * U 0 := by
    intro k
    induction k with
    | zero => simp [P]
    | succ k ih =>
      calc U (k + 1) * P (k + 1) = U (k + 1) * (P k * e k) := by rw [hP_succ k]
        _ = (U (k + 1) * e k) * P k := by ring
        _ = (2 * U k) * P k := by rw [hU k]
        _ = 2 * (U k * P k) := by ring
        _ = 2 * (2 ^ k * U 0) := by rw [ih]
        _ = 2 ^ (k + 1) * U 0 := by rw [pow_succ]; ring
  have hU0pos : 0 < U 0 := by
    have hne : (m 0 : ℤ) - (n 0 : ℤ) ≠ 0 := by
      intro h
      exact h_distinct (by exact_mod_cast (sub_eq_zero.mp h : (m 0 : ℤ) = (n 0 : ℤ)))
    exact Int.natAbs_pos.mpr hne
  have hdvd : ∀ k, P k ∣ 2 ^ k * U 0 := by
    intro k
    exact ⟨U k, by rw [← hUP k, mul_comm]⟩
  have hPodd : ∀ k, Odd (P k) := by
    intro k
    induction k with
    | zero => simp [P]
    | succ k ih => rw [hP_succ k]; exact ih.mul (he_odd k)
  have hPU : ∀ k, P k ∣ U 0 := by
    intro k
    exact ((hPodd k).coprime_two_right.pow_right k).dvd_of_dvd_mul_left (hdvd k)
  have hPle : ∀ k, P k ≤ U 0 := fun k => Nat.le_of_dvd hU0pos (hPU k)
  -- (5) counting the bad indices
  have hmem : ∀ k, (¬ Nat.Coprime (2 * m k + 1) (2 * n k + 1)) ↔ 1 < e k := by
    intro k
    constructor
    · intro h
      by_contra hle
      simp only [not_lt] at hle
      have hpos := he_pos k
      have he1 : e k = 1 := by omega
      refine h ?_
      have hA : 2 * m k + 1 = m (k + 1) := by rw [← he_m k, he1, one_mul]
      have hB : 2 * n k + 1 = n (k + 1) := by rw [← he_n k, he1, one_mul]
      rw [hA, hB]
      exact h_coprime (k + 1) (Nat.succ_pos k)
    · intro h1 hc
      have hdvdA : e k ∣ 2 * m k + 1 := ⟨m (k + 1), (he_m k).symm⟩
      have hdvdB : e k ∣ 2 * n k + 1 := ⟨n (k + 1), (he_n k).symm⟩
      have hgdvd : e k ∣ Nat.gcd (2 * m k + 1) (2 * n k + 1) := Nat.dvd_gcd hdvdA hdvdB
      have hgpos : 0 < Nat.gcd (2 * m k + 1) (2 * n k + 1) :=
        Nat.gcd_pos_of_pos_left _ (by omega)
      have hle : e k ≤ Nat.gcd (2 * m k + 1) (2 * n k + 1) := Nat.le_of_dvd hgpos hgdvd
      have hgne : Nat.gcd (2 * m k + 1) (2 * n k + 1) ≠ 1 := by omega
      exact hgne hc
  have h3P : ∀ k, 3 ^ ((Finset.range k).filter (fun i => 1 < e i)).card ≤ P k := by
    intro k
    calc (3 : ℕ) ^ ((Finset.range k).filter (fun i => 1 < e i)).card
        = ∏ i ∈ (Finset.range k).filter (fun i => 1 < e i), (3 : ℕ) := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ (Finset.range k).filter (fun i => 1 < e i), e i := by
          apply Finset.prod_le_prod'
          intro i hi
          have hi1 : 1 < e i := (Finset.mem_filter.mp hi).2
          obtain ⟨c, hc⟩ := he_odd i
          omega
      _ ≤ ∏ i ∈ Finset.range k, e i := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · exact Finset.filter_subset _ _
          · intro i _ _; exact he_pos i
      _ = P k := rfl
  have hcard : ∀ k, ((Finset.range k).filter (fun i => 1 < e i)).card ≤ U 0 := by
    intro k
    have h3 : 3 ^ ((Finset.range k).filter (fun i => 1 < e i)).card ≤ U 0 :=
      le_trans (h3P k) (hPle k)
    by_contra hcon
    simp only [not_le] at hcon
    have hlt : U 0 < 3 ^ (U 0 + 1) :=
      lt_of_lt_of_le (Nat.lt_pow_self (show 1 < 3 by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    have hmono : 3 ^ (U 0 + 1) ≤ 3 ^ ((Finset.range k).filter (fun i => 1 < e i)).card :=
      Nat.pow_le_pow_right (by norm_num) hcon
    omega
  -- (6) finiteness
  by_contra hfin
  obtain ⟨t, ht_sub, ht_card⟩ := (show {k : ℕ | ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Infinite from hfin).exists_subset_card_eq (U 0 + 1)
  set N := t.sup id + 1 with hN
  have htr : t ⊆ Finset.range N := by
    intro i hi
    rw [Finset.mem_range, hN]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have htf : t ⊆ (Finset.range N).filter (fun i => 1 < e i) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨htr hi, ?_⟩
    exact (hmem i).mp (ht_sub (Finset.mem_coe.mpr hi))
  have h1 := Finset.card_le_card htf
  rw [ht_card] at h1
  have h2 := hcard N
  omega

end Submission
