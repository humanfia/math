import Mathlib

namespace Submission.Lib.Top3

open Finset

/-- In a strictly increasing list of naturals, the last three elements are the three
largest. Precisely: if `t ⊆ s` has three elements and every element of `s` outside `t`
is smaller than every element of `t`, then the sum of the three largest elements of
`s` (sorted, reversed, first three) is the sum of the elements of `t`. -/
theorem top3_sum_of_subset {s t : Finset ℕ} (ht : t.card = 3) (hsub : t ⊆ s)
    (hlt : ∀ y ∈ s, y ∉ t → ∀ x ∈ t, y < x) :
    (((s.sort (· ≤ ·)).reverse.take 3).sum) = ∑ x ∈ t, x := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hcard : s.card = 3
    · have hts : s = t := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      rw [hts]
      have hlen : (t.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, ht]
      rw [List.take_of_length_le (by rw [List.length_reverse, hlen]), List.sum_reverse]
      rw [List.Perm.sum_eq (Finset.sort_perm_toList (s := t) (r := (· ≤ ·)))]
      exact Finset.sum_toList t
    · have hltcard : t.card < s.card := by
        have := Finset.card_le_card hsub; omega
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hm, hmin⟩ : ∃ m ∈ s, ∀ b ∈ s, m ≤ b :=
        ⟨s.min' hne, s.min'_mem hne, fun b hb => s.min'_le b hb⟩
      have hms : m ∉ t := by
        intro hmem
        have hss : t ⊂ s := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨hsub, fun h => by rw [h] at hltcard; omega⟩
        obtain ⟨y, hys, hyt⟩ := Finset.exists_of_ssubset hss
        have h1 : y < m := hlt y hys hyt _ hmem
        have h2 : m ≤ y := hmin y hys
        omega
      have hsub' : t ⊆ s.erase m := by
        intro x hx
        rw [Finset.mem_erase]
        exact ⟨fun h => hms (h ▸ hx), hsub hx⟩
      have hlt' : ∀ y ∈ s.erase m, y ∉ t → ∀ x ∈ t, y < x := by
        intro y hy
        exact hlt y (Finset.mem_of_mem_erase hy)
      have ih' := ih (s.erase m) (Finset.erase_ssubset hm) hsub' hlt'
      have hsort : s.sort (· ≤ ·) = m :: (s.erase m).sort (· ≤ ·) := by
        conv_lhs => rw [← Finset.insert_erase hm]
        exact Finset.sort_insert (r := (· ≤ ·))
          (fun b hb => hmin b (Finset.mem_of_mem_erase hb)) (Finset.notMem_erase m s)
      have hlen : 3 ≤ ((s.erase m).sort (· ≤ ·)).length := by
        rw [Finset.length_sort, Finset.card_erase_of_mem hm]
        omega
      rw [hsort, List.reverse_cons]
      rw [List.take_append_of_le_length (by simpa using hlen)]
      exact ih'

/-- For `a < b` both dividing `n > 0`, `n / b < n / a`. -/
theorem div_lt_div_of_dvd_of_lt {a b n : ℕ} (ha : a ∣ n) (hb : b ∣ n) (hn : 0 < n)
    (hab : a < b) : n / b < n / a := by
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha hn
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hn
  rw [Nat.div_lt_iff_lt_mul hb0]
  have hpa : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn ha) ha0
  calc n = n / a * a := (Nat.div_mul_cancel ha).symm
    _ < n / a * b := Nat.mul_lt_mul_of_pos_left hab hpa

/-- If `1 < d` and `d ∣ n` with `n > 0`, then `n / d` is a proper divisor of `n`. -/
theorem div_mem_properDivisors {n d : ℕ} (hd : d ∣ n) (h1 : 1 < d) (hn : 0 < n) :
    n / d ∈ Nat.properDivisors n := by
  rw [Nat.mem_properDivisors]
  exact ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hn h1⟩

/-- A proper divisor `y` of `n` is `n / (n / y)` and `n / y` is a divisor of `n`
greater than `1`. -/
theorem mem_properDivisors_div {n y : ℕ} (hy : y ∈ Nat.properDivisors n) :
    n / (n / y) = y ∧ n / y ∣ n ∧ 1 < n / y := by
  obtain ⟨hydvd, hylt⟩ := Nat.mem_properDivisors.mp hy
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [Nat.properDivisors_zero] at hy
    · exact h
  have hmul : n / y * y = n := Nat.div_mul_cancel hydvd
  have h0 : n / y ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega
  have h1 : n / y ≠ 1 := by intro h1; rw [h1, one_mul] at hmul; omega
  exact ⟨Nat.div_div_self hydvd (by omega), Nat.div_dvd_of_dvd hydvd,
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h1⟩⟩

/-- The three largest proper divisors of `n` are `n/d₁, n/d₂, n/d₃` for the three
smallest divisors `d₁ < d₂ < d₃` of `n` greater than `1`. -/
theorem T_eq_sum_div {n d₁ d₂ d₃ : ℕ} (hn : 0 < n) (h1 : 1 < d₁) (h12 : d₁ < d₂)
    (h23 : d₂ < d₃) (hd1 : d₁ ∣ n) (hd2 : d₂ ∣ n) (hd3 : d₃ ∣ n)
    (hmin : ∀ d : ℕ, 1 < d → d ∣ n → d < d₃ → d = d₁ ∨ d = d₂) :
    (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum = n / d₁ + n / d₂ + n / d₃ := by
  have h13 : d₁ < d₃ := h12.trans h23
  have hA : n / d₂ < n / d₁ := div_lt_div_of_dvd_of_lt hd1 hd2 hn h12
  have hB : n / d₃ < n / d₂ := div_lt_div_of_dvd_of_lt hd2 hd3 hn h23
  have hC : n / d₃ < n / d₁ := div_lt_div_of_dvd_of_lt hd1 hd3 hn h13
  have ht : ({n / d₁, n / d₂, n / d₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨n / d₁, n / d₂, n / d₃, ne_of_gt hA, ne_of_gt hC, ne_of_gt hB, rfl⟩
  have hsub : ({n / d₁, n / d₂, n / d₃} : Finset ℕ) ⊆ Nat.properDivisors n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact div_mem_properDivisors hd1 h1 hn
    · exact div_mem_properDivisors hd2 (by omega) hn
    · exact div_mem_properDivisors hd3 (by omega) hn
  have hlt : ∀ y ∈ Nat.properDivisors n, y ∉ ({n / d₁, n / d₂, n / d₃} : Finset ℕ) →
      ∀ x ∈ ({n / d₁, n / d₂, n / d₃} : Finset ℕ), y < x := by
    intro y hy hyt x hx
    obtain ⟨hcancel, hdvd, hdgt⟩ := mem_properDivisors_div hy
    have hmem : n / y ∉ ({d₁, d₂, d₃} : Finset ℕ) := by
      intro hmem
      apply hyt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with h | h | h
      · exact Or.inl (by rw [← hcancel, h])
      · exact Or.inr (Or.inl (by rw [← hcancel, h]))
      · exact Or.inr (Or.inr (by rw [← hcancel, h]))
    have hdgt3 : d₃ < n / y := by
      rcases Nat.lt_trichotomy (n / y) d₃ with h | h | h
      · rcases hmin (n / y) hdgt hdvd h with h' | h'
        · exact absurd (show n / y ∈ ({d₁, d₂, d₃} : Finset ℕ) by simp [h']) hmem
        · exact absurd (show n / y ∈ ({d₁, d₂, d₃} : Finset ℕ) by simp [h']) hmem
      · exfalso
        apply hyt
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr (by rw [← hcancel, h]))
      · exact h
    have hy' : y < n / d₃ := by
      have h := div_lt_div_of_dvd_of_lt hd3 hdvd hn hdgt3
      rwa [hcancel] at h
    have hxge : n / d₃ ≤ x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · omega
      · omega
      · rfl
    omega
  have hmem1 : n / d₁ ∉ ({n / d₂, n / d₃} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact absurd h (ne_of_gt hA)
    · exact absurd h (ne_of_gt hC)
  have hmem2 : n / d₂ ∉ ({n / d₃} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact ne_of_gt hB
  rw [top3_sum_of_subset ht hsub hlt, Finset.sum_insert hmem1]
  rw [Finset.sum_insert hmem2, Finset.sum_singleton]
  ring

/-- If `12 ∣ n` the three largest proper divisors of `n` are `n/2, n/3, n/4`, so their
sum is `13n/12`. -/
theorem T_eq_of_dvd_12 {n : ℕ} (h12 : 12 ∣ n) :
    (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum = 13 * n / 12 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [Nat.properDivisors_zero]
  · obtain ⟨k, rfl⟩ := h12
    have hk : 0 < k := by omega
    have h2 : 2 ∣ 12 * k := dvd_mul_of_dvd_left (by norm_num) k
    have h3 : 3 ∣ 12 * k := dvd_mul_of_dvd_left (by norm_num) k
    have h4 : 4 ∣ 12 * k := dvd_mul_of_dvd_left (by norm_num) k
    have hmin : ∀ d : ℕ, 1 < d → d ∣ 12 * k → d < 4 → d = 2 ∨ d = 3 := by
      intro d hd hdvd hlt
      interval_cases d
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [T_eq_sum_div (by omega : 0 < 12 * k) (by norm_num) (by norm_num) (by norm_num)
      h2 h3 h4 hmin]
    omega

/-- If `30 ∣ n` and `4 ∤ n` the three largest proper divisors of `n` are
`n/2, n/3, n/5`, so their sum is `31n/30`. -/
theorem T_eq_of_dvd_30 {n : ℕ} (h30 : 30 ∣ n) (h4 : ¬ 4 ∣ n) :
    (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum = 31 * n / 30 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [Nat.properDivisors_zero]
  · obtain ⟨k, rfl⟩ := h30
    have hk : 0 < k := by omega
    have h2 : 2 ∣ 30 * k := dvd_mul_of_dvd_left (by norm_num) k
    have h3 : 3 ∣ 30 * k := dvd_mul_of_dvd_left (by norm_num) k
    have h5 : 5 ∣ 30 * k := dvd_mul_of_dvd_left (by norm_num) k
    have hmin : ∀ d : ℕ, 1 < d → d ∣ 30 * k → d < 5 → d = 2 ∨ d = 3 := by
      intro d hd hdvd hlt
      interval_cases d
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hdvd h4
    rw [T_eq_sum_div (by omega : 0 < 30 * k) (by norm_num) (by norm_num) (by norm_num)
      h2 h3 h5 hmin]
    omega

/-- If `6 ∣ n`, `4 ∤ n` and `5 ∤ n` the three largest proper divisors of `n` are
`n/2, n/3, n/6`, so their sum is `n`. -/
theorem T_eq_of_dvd_6 {n : ℕ} (h6 : 6 ∣ n) (h4 : ¬ 4 ∣ n) (h5 : ¬ 5 ∣ n) :
    (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum = n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [Nat.properDivisors_zero]
  · obtain ⟨k, rfl⟩ := h6
    have hk : 0 < k := by omega
    have h2 : 2 ∣ 6 * k := dvd_mul_of_dvd_left (by norm_num) k
    have h3 : 3 ∣ 6 * k := dvd_mul_of_dvd_left (by norm_num) k
    have h6' : 6 ∣ 6 * k := dvd_mul_right 6 k
    have hmin : ∀ d : ℕ, 1 < d → d ∣ 6 * k → d < 6 → d = 2 ∨ d = 3 := by
      intro d hd hdvd hlt
      interval_cases d
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hdvd h4
      · exact absurd hdvd h5
    rw [T_eq_sum_div (by omega : 0 < 6 * k) (by norm_num) (by norm_num) (by norm_num)
      h2 h3 h6' hmin]
    omega

end Submission.Lib.Top3
