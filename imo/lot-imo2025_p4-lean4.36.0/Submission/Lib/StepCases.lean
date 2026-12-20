import Mathlib
import Submission.Lib.Top3

namespace Submission.Lib.StepCases

open Finset

/-- If `y` is a proper divisor of `n` which is not one of `n/d₁, n/d₂, n/d₃`, then
`y < n/d₃`, where `d₁<d₂<d₃` are the three smallest divisors of `n` greater than `1`. -/
theorem lt_div_third {n d₁ d₂ d₃ : ℕ} (hn : 0 < n) (h1 : 1 < d₁) (h12 : d₁ < d₂)
    (h23 : d₂ < d₃) (hd1 : d₁ ∣ n) (hd2 : d₂ ∣ n) (hd3 : d₃ ∣ n)
    (hmin : ∀ d : ℕ, 1 < d → d ∣ n → d < d₃ → d = d₁ ∨ d = d₂)
    {y : ℕ} (hy : y ∈ Nat.properDivisors n) (h1' : y ≠ n / d₁) (h2' : y ≠ n / d₂)
    (h3' : y ≠ n / d₃) : y < n / d₃ := by
  obtain ⟨hcancel, hdvd, hdgt⟩ := Top3.mem_properDivisors_div hy
  have hmem : n / y ∉ ({d₁, d₂, d₃} : Finset ℕ) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact h1' (by rw [← hcancel, h])
    · exact h2' (by rw [← hcancel, h])
    · exact h3' (by rw [← hcancel, h])
  have hdgt3 : d₃ < n / y := by
    rcases Nat.lt_trichotomy (n / y) d₃ with h | h | h
    · rcases hmin (n / y) hdgt hdvd h with h' | h'
      · exact absurd (show n / y ∈ ({d₁, d₂, d₃} : Finset ℕ) by simp [h']) hmem
      · exact absurd (show n / y ∈ ({d₁, d₂, d₃} : Finset ℕ) by simp [h']) hmem
    · exfalso
      exact hmem (show n / y ∈ ({d₁, d₂, d₃} : Finset ℕ) by simp [h])
    · exact h
  have h := Top3.div_lt_div_of_dvd_of_lt hd3 hdvd hn hdgt3
  rwa [hcancel] at h

/-- The classification of one step: either `12 ∣ n` and the sum is `13n/12`, or
`30 ∣ n`, `4 ∤ n` and the sum is `31n/30`, or `6 ∣ n`, `4 ∤ n`, `5 ∤ n` and the sum
is `n`, or the sum is smaller than `n`. -/
theorem step_cases {n : ℕ} (hcard : 3 ≤ (Nat.properDivisors n).card) :
    (12 ∣ n ∧ (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum = 13 * n / 12) ∨
    (30 ∣ n ∧ ¬ 4 ∣ n ∧
      (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum = 31 * n / 30) ∨
    (6 ∣ n ∧ ¬ 4 ∣ n ∧ ¬ 5 ∣ n ∧
      (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum = n) ∨
    (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum < n := by
  have hn : 0 < n := by
    by_contra h
    have h0 : n = 0 := by omega
    subst h0
    simp [Nat.properDivisors_zero] at hcard
  have hdivcard : (Nat.divisors n).card = (Nat.properDivisors n).card + 1 := by
    rw [← Nat.insert_self_properDivisors (by omega)]
    exact Finset.card_insert_of_notMem Nat.self_notMem_properDivisors
  set e : Fin (Nat.divisors n).card ↪o ℕ := (Nat.divisors n).orderEmbOfFin rfl with he
  have he_mem : ∀ i : Fin (Nat.divisors n).card, e i ∈ Nat.divisors n := by
    intro i
    rw [he]
    exact Finset.orderEmbOfFin_mem _ _ i
  have he_surj : ∀ d ∈ Nat.divisors n, ∃ i : Fin (Nat.divisors n).card, e i = d := by
    intro d hd
    have hmem : d ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hd
    exact hmem
  have hk : 4 ≤ (Nat.divisors n).card := by omega
  have he0 : e ⟨0, by omega⟩ = 1 := by
    have h1 : 1 ∈ Nat.divisors n := Nat.one_mem_divisors.mpr (by omega)
    obtain ⟨i, hi⟩ := he_surj 1 h1
    have hle : (⟨0, by omega⟩ : Fin (Nat.divisors n).card) ≤ i := by
      simp only [Fin.le_def]; omega
    have hmono := e.monotone hle
    rw [hi] at hmono
    have hpos : 0 < e ⟨0, by omega⟩ := by
      obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp (he_mem ⟨0, by omega⟩)
      exact Nat.pos_of_dvd_of_pos hdvd hn
    omega
  set d₁ : ℕ := e ⟨1, by omega⟩ with hd₁
  set d₂ : ℕ := e ⟨2, by omega⟩ with hd₂
  set d₃ : ℕ := e ⟨3, by omega⟩ with hd₃
  have hd1dvd : d₁ ∣ n := by
    have h := he_mem ⟨1, by omega⟩
    rw [← hd₁] at h
    exact (Nat.mem_divisors.mp h).1
  have hd2dvd : d₂ ∣ n := by
    have h := he_mem ⟨2, by omega⟩
    rw [← hd₂] at h
    exact (Nat.mem_divisors.mp h).1
  have hd3dvd : d₃ ∣ n := by
    have h := he_mem ⟨3, by omega⟩
    rw [← hd₃] at h
    exact (Nat.mem_divisors.mp h).1
  have hd1gt : 1 < d₁ := by
    rw [hd₁]
    have h := e.strictMono (show (⟨0, by omega⟩ : Fin (Nat.divisors n).card) <
      ⟨1, by omega⟩ by simp)
    rw [he0] at h
    exact h
  have hd12 : d₁ < d₂ := by
    rw [hd₁, hd₂]
    exact e.strictMono (by simp)
  have hd23 : d₂ < d₃ := by
    rw [hd₂, hd₃]
    exact e.strictMono (by simp)
  have hmin : ∀ d : ℕ, 1 < d → d ∣ n → d < d₃ → d = d₁ ∨ d = d₂ := by
    intro d hd1' hdvd hlt3
    have hmem : d ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
    obtain ⟨i, hi⟩ := he_surj d hmem
    have hine : i ≠ ⟨0, by omega⟩ := by
      intro h
      have hd1 : d = 1 := by rw [← hi, h, he0]
      omega
    have hi1 : 1 ≤ (i : ℕ) := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · exfalso
        apply hine
        exact Fin.ext (by simpa using h)
      · exact h
    have hi3 : (i : ℕ) < 3 := by
      by_contra h
      have h3le : (⟨3, by omega⟩ : Fin (Nat.divisors n).card) ≤ i := by
        simp only [Fin.le_def]; omega
      have hmono := e.monotone h3le
      rw [hi] at hmono
      have : d₃ ≤ d := by rw [hd₃]; exact hmono
      omega
    have hcases : (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
    rcases hcases with h | h
    · left
      rw [← hi, show i = (⟨1, by omega⟩ : Fin (Nat.divisors n).card) from Fin.ext (by simpa using h)]
    · right
      rw [← hi, show i = (⟨2, by omega⟩ : Fin (Nat.divisors n).card) from Fin.ext (by simpa using h)]
  have hT : (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum = n / d₁ + n / d₂ + n / d₃ :=
    Top3.T_eq_sum_div hn hd1gt hd12 hd23 hd1dvd hd2dvd hd3dvd hmin
  by_cases hdec : (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum < n
  · exact Or.inr (Or.inr (Or.inr hdec))
  · push_neg at hdec
    have hT' : n ≤ n / d₁ + n / d₂ + n / d₃ := by rw [← hT]; exact hdec
    have hd1eq : d₁ = 2 := by
      rcases Nat.lt_or_ge d₁ 3 with h | h
      · omega
      · exfalso
        have hle1 : n / d₁ ≤ n / 3 := Nat.div_le_div_left h (by norm_num)
        have hle2 : n / d₂ ≤ n / 4 := Nat.div_le_div_left (by omega : 4 ≤ d₂) (by norm_num)
        have hle3 : n / d₃ ≤ n / 5 := Nat.div_le_div_left (by omega : 5 ≤ d₃) (by norm_num)
        omega
    have hd2eq : d₂ = 3 := by
      rcases Nat.lt_or_ge d₂ 4 with h | h
      · omega
      · exfalso
        have hle1 : n / d₁ = n / 2 := by rw [hd1eq]
        have hle2 : n / d₂ ≤ n / 4 := Nat.div_le_div_left h (by norm_num)
        have hle3 : n / d₃ ≤ n / 5 := Nat.div_le_div_left (by omega : 5 ≤ d₃) (by norm_num)
        omega
    have hd3le : d₃ ≤ 6 := by
      by_contra h
      push_neg at h
      have hle1 : n / d₁ = n / 2 := by rw [hd1eq]
      have hle2 : n / d₂ = n / 3 := by rw [hd2eq]
      have hle3 : n / d₃ ≤ n / 7 := Nat.div_le_div_left h (by norm_num)
      omega
    have hd3ge : 4 ≤ d₃ := by omega
    have hd3cases : d₃ = 4 ∨ d₃ = 5 ∨ d₃ = 6 := by omega
    rcases hd3cases with h3eq | h3eq | h3eq
    · -- d₃ = 4, so 12 ∣ n
      left
      have h4dvd : 4 ∣ n := h3eq ▸ hd3dvd
      have h2 : 2 ∣ n := hd1eq ▸ hd1dvd
      have h3 : 3 ∣ n := hd2eq ▸ hd2dvd
      have h12 : 12 ∣ n := by
        have h34 : 3 * 4 ∣ n := (by norm_num : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3 h4dvd
        simpa using h34
      exact ⟨h12, Top3.T_eq_of_dvd_12 h12⟩
    · -- d₃ = 5, so 30 ∣ n and 4 ∤ n
      right; left
      have h5dvd : 5 ∣ n := h3eq ▸ hd3dvd
      have h2 : 2 ∣ n := hd1eq ▸ hd1dvd
      have h3 : 3 ∣ n := hd2eq ▸ hd2dvd
      have h30 : 30 ∣ n := by
        have h6 : 6 ∣ n := by
          have : 2 * 3 ∣ n := (by norm_num : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
          simpa using this
        have h65 : 6 * 5 ∣ n := (by norm_num : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5dvd
        simpa using h65
      have hnot4 : ¬ 4 ∣ n := by
        intro h4
        have hy : n / 4 ∈ Nat.properDivisors n := Top3.div_mem_properDivisors h4 (by norm_num) hn
        have hlt54 : n / d₃ < n / 4 := by
          rw [h3eq]
          exact Top3.div_lt_div_of_dvd_of_lt h4 h5dvd hn (by norm_num)
        have hne1 : n / 4 ≠ n / d₁ := by
          rw [hd1eq]
          exact ne_of_lt (Top3.div_lt_div_of_dvd_of_lt h2 h4 hn (by norm_num))
        have hne2 : n / 4 ≠ n / d₂ := by
          rw [hd2eq]
          exact ne_of_lt (Top3.div_lt_div_of_dvd_of_lt h3 h4 hn (by norm_num))
        have hne3 : n / 4 ≠ n / d₃ := ne_of_gt hlt54
        have := lt_div_third hn hd1gt hd12 hd23 hd1dvd hd2dvd hd3dvd hmin hy hne1 hne2 hne3
        omega
      exact ⟨h30, hnot4, Top3.T_eq_of_dvd_30 h30 hnot4⟩
    · -- d₃ = 6, so 6 ∣ n, 4 ∤ n and 5 ∤ n
      right; right; left
      have h2 : 2 ∣ n := hd1eq ▸ hd1dvd
      have h3 : 3 ∣ n := hd2eq ▸ hd2dvd
      have h6 : 6 ∣ n := by
        have : 2 * 3 ∣ n := (by norm_num : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
        simpa using this
      have hnot4 : ¬ 4 ∣ n := by
        intro h4
        have hy : n / 4 ∈ Nat.properDivisors n := Top3.div_mem_properDivisors h4 (by norm_num) hn
        have hlt64 : n / d₃ < n / 4 := by
          rw [h3eq]
          exact Top3.div_lt_div_of_dvd_of_lt h4 h6 hn (by norm_num)
        have hne1 : n / 4 ≠ n / d₁ := by
          rw [hd1eq]
          exact ne_of_lt (Top3.div_lt_div_of_dvd_of_lt h2 h4 hn (by norm_num))
        have hne2 : n / 4 ≠ n / d₂ := by
          rw [hd2eq]
          exact ne_of_lt (Top3.div_lt_div_of_dvd_of_lt h3 h4 hn (by norm_num))
        have hne3 : n / 4 ≠ n / d₃ := ne_of_gt hlt64
        have := lt_div_third hn hd1gt hd12 hd23 hd1dvd hd2dvd hd3dvd hmin hy hne1 hne2 hne3
        omega
      have hnot5 : ¬ 5 ∣ n := by
        intro h5
        have hy : n / 5 ∈ Nat.properDivisors n := Top3.div_mem_properDivisors h5 (by norm_num) hn
        have hlt65 : n / d₃ < n / 5 := by
          rw [h3eq]
          exact Top3.div_lt_div_of_dvd_of_lt h5 h6 hn (by norm_num)
        have hne1 : n / 5 ≠ n / d₁ := by
          rw [hd1eq]
          exact ne_of_lt (Top3.div_lt_div_of_dvd_of_lt h2 h5 hn (by norm_num))
        have hne2 : n / 5 ≠ n / d₂ := by
          rw [hd2eq]
          exact ne_of_lt (Top3.div_lt_div_of_dvd_of_lt h3 h5 hn (by norm_num))
        have hne3 : n / 5 ≠ n / d₃ := ne_of_gt hlt65
        have := lt_div_third hn hd1gt hd12 hd23 hd1dvd hd2dvd hd3dvd hmin hy hne1 hne2 hne3
        omega
      exact ⟨h6, hnot4, hnot5, Top3.T_eq_of_dvd_6 h6 hnot4 hnot5⟩

/-- If `n` is odd, the sum of its three largest proper divisors is odd. -/
theorem odd_T {n : ℕ} (hcard : 3 ≤ (Nat.properDivisors n).card) (hn : Odd n) :
    Odd (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum := by
  have hlen : (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).length = 3 := by
    rw [List.length_take, List.length_reverse, Finset.length_sort]
    omega
  obtain ⟨a, b, c, hlabc⟩ := List.length_eq_three.mp hlen
  have hodd : ∀ x ∈ Nat.properDivisors n, Odd x := by
    intro x hx
    obtain ⟨hxdvd, -⟩ := Nat.mem_properDivisors.mp hx
    by_contra h
    have h2x : 2 ∣ x := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
    have h2n : 2 ∣ n := h2x.trans hxdvd
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h2n)
  have hmem : ∀ x ∈ ([a, b, c] : List ℕ), x ∈ Nat.properDivisors n := by
    intro x hx
    rw [← hlabc] at hx
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp (List.mem_of_mem_take hx))
  have ha : Odd a := hodd a (hmem a (by simp))
  have hb : Odd b := hodd b (hmem b (by simp))
  have hc : Odd c := hodd c (hmem c (by simp))
  rw [hlabc]
  have hsum : Odd (a + (b + c)) := by
    rw [← add_assoc]
    exact Even.add_odd (Odd.add_odd ha hb) hc
  simpa using hsum

/-- If `n` is odd, the sum of its three largest proper divisors is smaller than `n`. -/
theorem T_lt_of_odd {n : ℕ} (hcard : 3 ≤ (Nat.properDivisors n).card) (hn : Odd n) :
    (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum < n := by
  rcases step_cases hcard with ⟨h12, -⟩ | ⟨h30, -, -⟩ | ⟨h6, -, -, -⟩ | hlt
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hn)
      (even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 12) h12))
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hn)
      (even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 30) h30))
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hn)
      (even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 6) h6))
  · exact hlt

end Submission.Lib.StepCases
