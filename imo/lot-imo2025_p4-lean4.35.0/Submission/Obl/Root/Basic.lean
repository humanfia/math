import ChallengeDeps
import Submission.Helpers

open Finset

namespace Submission.Obl.Root

/-! ## The sum of the three largest proper divisors -/

/-- The next term of the sequence: the sum of the three largest proper divisors. -/
def f (n : ℕ) : ℕ := (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum

lemma reverse_sort_le (s : Finset ℕ) :
    (s.sort (· ≤ ·)).reverse = s.sort (· ≥ ·) := by
  have hp : List.Perm (s.sort (· ≤ ·)) (s.sort (· ≥ ·)) :=
    (Finset.sort_perm_toList (s := s) (r := (· ≤ ·))).trans
      (Finset.sort_perm_toList (s := s) (r := (· ≥ ·))).symm
  have h1 : (s.sort (· ≤ ·)).SortedLE := (Finset.sortedLT_sort s).sortedLE
  have h2 : (s.sort (· ≥ ·)).SortedGE := (Finset.sortedGT_sort s).sortedGE
  have h := List.Perm.eq_reverse_of_sortedLE_of_sortedGE hp h1 h2
  rw [h, List.reverse_reverse]

/-- `TopThree n d1 d2 d3` says that `d1 > d2 > d3` are the three largest
proper divisors of `n`. -/
def TopThree (n d1 d2 d3 : ℕ) : Prop :=
  d1 ∈ Nat.properDivisors n ∧ d2 ∈ Nat.properDivisors n ∧ d3 ∈ Nat.properDivisors n ∧
  d3 < d2 ∧ d2 < d1 ∧
  ∀ d ∈ Nat.properDivisors n, d ≠ d1 → d ≠ d2 → d ≠ d3 → d < d3

lemma f_eq_of_topThree {n d1 d2 d3 : ℕ} (h : TopThree n d1 d2 d3) :
    f n = d1 + d2 + d3 := by
  obtain ⟨hm1, hm2, hm3, h32, h21, hlt⟩ := h
  unfold f
  rw [reverse_sort_le]
  let P := Nat.properDivisors n
  let R := ((P.erase d1).erase d2).erase d3
  have hmemR : ∀ b, b ∈ R ↔ b ∈ P ∧ b ≠ d1 ∧ b ≠ d2 ∧ b ≠ d3 := by
    intro b; simp only [R, Finset.mem_erase]; tauto
  have hR1 : insert d3 R = (P.erase d1).erase d2 := by
    apply Finset.insert_erase
    exact Finset.mem_erase.mpr ⟨h32.ne, Finset.mem_erase.mpr ⟨(lt_trans h32 h21).ne, hm3⟩⟩
  have hR2 : insert d2 ((P.erase d1).erase d2) = P.erase d1 := by
    apply Finset.insert_erase
    exact Finset.mem_erase.mpr ⟨h21.ne, hm2⟩
  have hR3 : insert d1 (P.erase d1) = P := Finset.insert_erase hm1
  have hP : insert d1 (insert d2 (insert d3 R)) = P := by
    rw [hR1, hR2, hR3]
  have hP' : Nat.properDivisors n = insert d1 (insert d2 (insert d3 R)) := hP.symm
  rw [hP']
  rw [Finset.sort_insert]
  · rw [Finset.sort_insert]
    · rw [Finset.sort_insert]
      · simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]
        omega
      · -- ∀ b ∈ R, d3 ≥ b
        intro b hb
        obtain ⟨hbP, hb1, hb2, hb3⟩ := (hmemR b).mp hb
        exact le_of_lt (hlt b hbP hb1 hb2 hb3)
      · -- d3 ∉ R
        intro hd
        exact (hmemR d3).mp hd |>.2.2.2 rfl
    · -- ∀ b ∈ insert d3 R, d2 ≥ b
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbR
      · exact le_of_lt h32
      · obtain ⟨hbP, hb1, hb2, hb3⟩ := (hmemR b).mp hbR
        exact le_of_lt (lt_trans (hlt b hbP hb1 hb2 hb3) h32)
    · -- d2 ∉ insert d3 R
      intro hd
      rcases Finset.mem_insert.mp hd with h | h
      · exact h32.ne' h
      · exact (hmemR d2).mp h |>.2.2.1 rfl
  · -- ∀ b ∈ insert d2 (insert d3 R), d1 ≥ b
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_of_lt h21
    · rcases Finset.mem_insert.mp hb with rfl | hbR
      · exact le_of_lt (lt_trans h32 h21)
      · obtain ⟨hbP, hb1, hb2, hb3⟩ := (hmemR b).mp hbR
        exact le_of_lt (lt_trans (hlt b hbP hb1 hb2 hb3) (lt_trans h32 h21))
  · -- d1 ∉ insert d2 (insert d3 R)
    intro hd
    rcases Finset.mem_insert.mp hd with h | h
    · exact h21.ne' h
    · rcases Finset.mem_insert.mp h with h | h
      · exact (lt_trans h32 h21).ne' h
      · exact (hmemR d1).mp h |>.2.1 rfl

/-! ## Divisor basics -/

lemma dvd_of_mem_properDivisors {n d : ℕ} (hd : d ∈ Nat.properDivisors n) : d ∣ n :=
  (Nat.mem_properDivisors.mp hd).1

lemma lt_of_mem_properDivisors {n d : ℕ} (hd : d ∈ Nat.properDivisors n) : d < n :=
  (Nat.mem_properDivisors.mp hd).2

lemma pos_of_mem_properDivisors {n d : ℕ} (hd : d ∈ Nat.properDivisors n) : 0 < d := by
  have := lt_of_mem_properDivisors hd
  have := dvd_of_mem_properDivisors hd
  rcases Nat.eq_zero_or_pos d with rfl | h
  · rw [Nat.zero_dvd] at this
    omega
  · exact h

lemma div_mem_properDivisors {n k : ℕ} (hn : 0 < n) (hk : 1 < k) (hkd : k ∣ n) :
    n / k ∈ Nat.properDivisors n := by
  rw [Nat.mem_properDivisors]
  exact ⟨Nat.div_dvd_of_dvd hkd, Nat.div_lt_self hn hk⟩

lemma div_quot_mem {n d : ℕ} (hn : 0 < n) (hd : d ∈ Nat.properDivisors n) :
    n / d ∣ n ∧ 1 < n / d ∧ n / (n / d) = d := by
  have hdvd : d ∣ n := dvd_of_mem_properDivisors hd
  have hlt : d < n := lt_of_mem_properDivisors hd
  refine ⟨Nat.div_dvd_of_dvd hdvd, ?_, Nat.div_div_self hdvd hn.ne'⟩
  rw [Nat.lt_div_iff_mul_lt' hdvd, Nat.mul_one]
  exact hlt

/-- If `d` is a proper divisor of `n` with `d = n / k` and `k > m` (and `m ∣ n`,
`d > 0`), then `d < n / m`. -/
lemma lt_div_of_quot_gt {n d k m : ℕ} (hm : 0 < m) (hmk : m < k) (hkd : k ∣ n)
    (hd : d = n / k) (hdpos : 0 < d) (hmdvd : m ∣ n) : d < n / m := by
  rw [Nat.lt_div_iff_mul_lt' hmdvd]
  have hkd' : k * d = n := by
    rw [hd]
    exact Nat.mul_div_cancel' hkd
  calc m * d < (m + 1) * d := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) hdpos
    _ ≤ k * d := Nat.mul_le_mul_right d hmk
    _ = n := hkd'


/-! ## The three largest proper divisors and the three smallest divisors above one -/

lemma topThree_quot {n d1 d2 d3 : ℕ} (hn : 0 < n) (h : TopThree n d1 d2 d3) :
    n / d1 ∣ n ∧ n / d2 ∣ n ∧ n / d3 ∣ n ∧
    1 < n / d1 ∧ 1 < n / d2 ∧ 1 < n / d3 ∧
    n / d1 < n / d2 ∧ n / d2 < n / d3 ∧
    n / (n / d1) = d1 ∧ n / (n / d2) = d2 ∧ n / (n / d3) = d3 ∧
    (∀ k, k ∣ n → 1 < k → k ≠ n / d1 → k ≠ n / d2 → k ≠ n / d3 → n / d3 < k) := by
  obtain ⟨hm1, hm2, hm3, h32, h21, hlt⟩ := h
  have hd1 : d1 ∣ n := dvd_of_mem_properDivisors hm1
  have hd2 : d2 ∣ n := dvd_of_mem_properDivisors hm2
  have hd3 : d3 ∣ n := dvd_of_mem_properDivisors hm3
  have hl1 : d1 < n := lt_of_mem_properDivisors hm1
  have hl2 : d2 < n := lt_of_mem_properDivisors hm2
  have hl3 : d3 < n := lt_of_mem_properDivisors hm3
  have hne : n ≠ 0 := hn.ne'
  refine ⟨Nat.div_dvd_of_dvd hd1, Nat.div_dvd_of_dvd hd2, Nat.div_dvd_of_dvd hd3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.lt_div_iff_mul_lt' hd1, Nat.mul_one]; exact hl1
  · rw [Nat.lt_div_iff_mul_lt' hd2, Nat.mul_one]; exact hl2
  · rw [Nat.lt_div_iff_mul_lt' hd3, Nat.mul_one]; exact hl3
  · exact (Nat.div_lt_div_left hne hd1 hd2).mpr h21
  · exact (Nat.div_lt_div_left hne hd2 hd3).mpr h32
  · exact Nat.div_div_self hd1 hne
  · exact Nat.div_div_self hd2 hne
  · exact Nat.div_div_self hd3 hne
  · intro k hkn hk hk1 hk2 hk3
    have hdP : n / k ∈ Nat.properDivisors n := div_mem_properDivisors hn hk hkn
    have hnk : n / (n / k) = k := Nat.div_div_self hkn hne
    have hne1 : n / k ≠ d1 := by
      intro hE; apply hk1; rw [← hnk, hE]
    have hne2 : n / k ≠ d2 := by
      intro hE; apply hk2; rw [← hnk, hE]
    have hne3 : n / k ≠ d3 := by
      intro hE; apply hk3; rw [← hnk, hE]
    have hdk : n / k < d3 := hlt (n / k) hdP hne1 hne2 hne3
    have := (Nat.div_lt_div_left hne hd3 (dvd_of_mem_properDivisors hdP)).mpr hdk
    rwa [hnk] at this

/-- If `d` is a proper divisor of odd `n`, then `d ≤ n / 3`. -/
lemma properDivisor_le_third {n d : ℕ} (hodd : n % 2 = 1)
    (hd : d ∈ Nat.properDivisors n) : d ≤ n / 3 := by
  have hdvd : d ∣ n := dvd_of_mem_properDivisors hd
  have hk1 : 1 < n / d := (div_quot_mem (by omega) hd).2.1
  have hk3 : 3 ≤ n / d := by
    rcases Nat.lt_or_ge (n / d) 3 with h | h
    · have h2 : n / d = 2 := by omega
      have hdvd2 : 2 ∣ n := h2 ▸ Nat.div_dvd_of_dvd hdvd
      have : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd2
      omega
    · exact h
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
  calc d * 3 = 3 * d := by ring
    _ ≤ (n / d) * d := Nat.mul_le_mul_right d hk3
    _ = d * (n / d) := by ring
    _ = n := Nat.mul_div_cancel' hdvd

/-- If `d` is a proper divisor of `n`, then `d ≤ n / 2`. -/
lemma properDivisor_le_half {n d : ℕ} (hn : 0 < n) (hd : d ∈ Nat.properDivisors n) :
    d ≤ n / 2 := by
  have hdvd : d ∣ n := dvd_of_mem_properDivisors hd
  have hlt : d < n := lt_of_mem_properDivisors hd
  have hdpos : 0 < d := pos_of_mem_properDivisors hd
  have hk2 : 2 ≤ n / d := by
    have hk1 : 1 < n / d := (div_quot_mem hn hd).2.1
    omega
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  calc d * 2 = 2 * d := by ring
    _ ≤ (n / d) * d := Nat.mul_le_mul_right d hk2
    _ = d * (n / d) := by ring
    _ = n := Nat.mul_div_cancel' hdvd


/-! ## Existence of the three largest proper divisors -/

lemma exists_topThree {n : ℕ} (hn : 0 < n) (hcard : 3 ≤ (Nat.properDivisors n).card) :
    ∃ d1 d2 d3, TopThree n d1 d2 d3 ∧ f n = d1 + d2 + d3 := by
  let P := Nat.properDivisors n
  have hlen : 3 ≤ (P.sort (· ≥ ·)).length := by
    rw [Finset.length_sort]; exact hcard
  obtain ⟨d1, d2, d3, rest, hL⟩ : ∃ d1 d2 d3 rest, P.sort (· ≥ ·) = d1 :: d2 :: d3 :: rest := by
    match h : P.sort (· ≥ ·) with
    | [] => rw [h] at hlen; simp at hlen
    | [_] => rw [h] at hlen; simp at hlen
    | [_, _] => rw [h] at hlen; simp at hlen
    | d1 :: d2 :: d3 :: rest => exact ⟨d1, d2, d3, rest, rfl⟩
  have hs : (d1 :: d2 :: d3 :: rest).Pairwise (· > ·) := by
    have h := Finset.sortedGT_sort P
    rw [hL] at h
    exact List.sortedGT_iff_pairwise.mp h
  have memP : ∀ x, x ∈ P ↔ x ∈ (d1 :: d2 :: d3 :: rest) := by
    intro x
    rw [← hL]
    exact (Finset.mem_sort (s := P) (r := (· ≥ ·))).symm
  have h21 : d2 < d1 := by
    have := (List.pairwise_cons.mp hs).1 d2 (by simp)
    simpa using this
  have h32 : d3 < d2 := by
    have h1 := (List.pairwise_cons.mp hs).2
    have := (List.pairwise_cons.mp h1).1 d3 (by simp)
    simpa using this
  have hrest : ∀ x ∈ rest, x < d3 := by
    intro x hx
    have h1 := (List.pairwise_cons.mp hs).2
    have h2 := (List.pairwise_cons.mp h1).2
    have := (List.pairwise_cons.mp h2).1 x hx
    simpa using this
  have hlt : ∀ d ∈ P, d ≠ d1 → d ≠ d2 → d ≠ d3 → d < d3 := by
    intro d hd h1 h2 h3
    have hdL : d ∈ d1 :: d2 :: d3 :: rest := (memP d).mp hd
    rcases List.mem_cons.mp hdL with rfl | hdL
    · exact absurd rfl h1
    rcases List.mem_cons.mp hdL with rfl | hdL
    · exact absurd rfl h2
    rcases List.mem_cons.mp hdL with rfl | hdL
    · exact absurd rfl h3
    exact hrest d hdL
  have hd1P : d1 ∈ P := (memP d1).mpr (by simp)
  have hd2P : d2 ∈ P := (memP d2).mpr (by simp)
  have hd3P : d3 ∈ P := (memP d3).mpr (by simp)
  refine ⟨d1, d2, d3, ⟨hd1P, hd2P, hd3P, h32, h21, hlt⟩, ?_⟩
  unfold f
  rw [reverse_sort_le, hL]
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]
  omega

/-! ## Identifying the largest proper divisors -/

lemma top_d1_eq {n d1 d2 d3 a : ℕ} (h : TopThree n d1 d2 d3)
    (ha : a ∈ Nat.properDivisors n)
    (hmax : ∀ d ∈ Nat.properDivisors n, d ≤ a) : d1 = a := by
  obtain ⟨hm1, hm2, hm3, h32, h21, hlt⟩ := h
  refine le_antisymm (hmax d1 hm1) ?_
  by_cases h1 : a = d1
  · exact le_of_eq h1
  by_cases h2 : a = d2
  · exact le_of_lt (by omega)
  by_cases h3 : a = d3
  · rw [h3]; exact le_of_lt (lt_trans h32 h21)
  · exact le_of_lt (lt_trans (hlt a ha h1 h2 h3) (lt_trans h32 h21))

lemma top_d2_eq {n d1 d2 d3 a : ℕ} (h : TopThree n d1 d2 d3)
    (ha : a ∈ Nat.properDivisors n)
    (hle : ∀ d ∈ Nat.properDivisors n, d ≠ d1 → d ≤ a)
    (hne : a ≠ d1) : d2 = a := by
  obtain ⟨hm1, hm2, hm3, h32, h21, hlt⟩ := h
  refine le_antisymm (hle d2 hm2 (by omega)) ?_
  by_cases h2 : a = d2
  · exact le_of_eq h2
  by_cases h3 : a = d3
  · rw [h3]; exact le_of_lt h32
  · exact le_of_lt (lt_trans (hlt a ha hne h2 h3) h32)

lemma top_d3_eq {n d1 d2 d3 a : ℕ} (h : TopThree n d1 d2 d3)
    (ha : a ∈ Nat.properDivisors n)
    (hle : ∀ d ∈ Nat.properDivisors n, d ≠ d1 → d ≠ d2 → d ≤ a)
    (hne1 : a ≠ d1) (hne2 : a ≠ d2) : d3 = a := by
  obtain ⟨hm1, hm2, hm3, h32, h21, hlt⟩ := h
  refine le_antisymm (hle d3 hm3 (by omega) (by omega)) ?_
  by_cases h3 : a = d3
  · exact le_of_eq h3
  · exact le_of_lt (hlt a ha hne1 hne2 h3)

/-- The quotients `n/d1 > n/d2 > n/d3` are the three smallest divisors of `n` above one. -/
lemma topThree_kmin {n d1 d2 d3 : ℕ} (hn : 0 < n) (h : TopThree n d1 d2 d3) :
    (∀ k, k ∣ n → 1 < k → n / d1 ≤ k) ∧
    (∀ k, k ∣ n → 1 < k → n / d1 < k → n / d2 ≤ k) ∧
    (∀ k, k ∣ n → 1 < k → n / d2 < k → n / d3 ≤ k) := by
  obtain ⟨hkd1, hkd2, hkd3, hk1g, hk2g, hk3g, hk12, hk23, hr1, hr2, hr3, hmin⟩ :=
    topThree_quot hn h
  refine ⟨?_, ?_, ?_⟩
  · intro k hkn hk
    by_contra hcon
    have hlt : k < n / d1 := by omega
    have hne1 : k ≠ n / d1 := by omega
    have hne2 : k ≠ n / d2 := by omega
    have hne3 : k ≠ n / d3 := by omega
    have := hmin k hkn hk hne1 hne2 hne3
    omega
  · intro k hkn hk hkgt
    by_contra hcon
    have hlt : k < n / d2 := by omega
    have hne1 : k ≠ n / d1 := by omega
    have hne2 : k ≠ n / d2 := by omega
    have hne3 : k ≠ n / d3 := by omega
    have := hmin k hkn hk hne1 hne2 hne3
    omega
  · intro k hkn hk hkgt
    by_contra hcon
    have hlt : k < n / d3 := by omega
    have hne1 : k ≠ n / d1 := by omega
    have hne2 : k ≠ n / d2 := by omega
    have hne3 : k ≠ n / d3 := by omega
    have := hmin k hkn hk hne1 hne2 hne3
    omega

/-! ## The three concrete shapes of the top three divisors -/

lemma topThree_12 {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) (h4 : 4 ∣ n) :
    TopThree n (n / 2) (n / 3) (n / 4) := by
  have h2 : 2 ∣ n := dvd_trans (by norm_num : 2 ∣ 4) h4
  refine ⟨div_mem_properDivisors hn (by norm_num) h2,
          div_mem_properDivisors hn (by norm_num) h3,
          div_mem_properDivisors hn (by norm_num) h4,
          (Nat.div_lt_div_left hn.ne' h4 h3).mpr (by norm_num),
          (Nat.div_lt_div_left hn.ne' h3 h2).mpr (by norm_num), ?_⟩
  intro d hd hd1 hd2 hd3
  have hddvd : d ∣ n := dvd_of_mem_properDivisors hd
  have hdpos : 0 < d := pos_of_mem_properDivisors hd
  have hkdvd : n / d ∣ n := Nat.div_dvd_of_dvd hddvd
  have hk1 : 1 < n / d := (div_quot_mem hn hd).2.1
  have hdq : d = n / (n / d) := ((div_quot_mem hn hd).2.2).symm
  have hkgt : 4 < n / d := by
    rcases Nat.lt_or_ge (n / d) 5 with h | h
    · have hcases : n / d = 2 ∨ n / d = 3 ∨ n / d = 4 := by omega
      rcases hcases with h2' | h3' | h4'
      · exact absurd (by rw [hdq, h2']) hd1
      · exact absurd (by rw [hdq, h3']) hd2
      · exact absurd (by rw [hdq, h4']) hd3
    · omega
  exact lt_div_of_quot_gt (by norm_num) hkgt hkdvd hdq hdpos h4

lemma topThree_6 {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (h4 : ¬ 4 ∣ n) (h5 : ¬ 5 ∣ n) :
    TopThree n (n / 2) (n / 3) (n / 6) := by
  have h2 : 2 ∣ n := dvd_trans (by norm_num : 2 ∣ 6) h6
  have h3 : 3 ∣ n := dvd_trans (by norm_num : 3 ∣ 6) h6
  refine ⟨div_mem_properDivisors hn (by norm_num) h2,
          div_mem_properDivisors hn (by norm_num) h3,
          div_mem_properDivisors hn (by norm_num) h6,
          (Nat.div_lt_div_left hn.ne' h6 h3).mpr (by norm_num),
          (Nat.div_lt_div_left hn.ne' h3 h2).mpr (by norm_num), ?_⟩
  intro d hd hd1 hd2 hd3
  have hddvd : d ∣ n := dvd_of_mem_properDivisors hd
  have hdpos : 0 < d := pos_of_mem_properDivisors hd
  have hkdvd : n / d ∣ n := Nat.div_dvd_of_dvd hddvd
  have hk1 : 1 < n / d := (div_quot_mem hn hd).2.1
  have hdq : d = n / (n / d) := ((div_quot_mem hn hd).2.2).symm
  have hkgt : 6 < n / d := by
    rcases Nat.lt_or_ge (n / d) 7 with h | h
    · have hcases : n / d = 2 ∨ n / d = 3 ∨ n / d = 4 ∨ n / d = 5 ∨ n / d = 6 := by omega
      rcases hcases with h2' | h3' | h4' | h5' | h6'
      · exact absurd (by rw [hdq, h2']) hd1
      · exact absurd (by rw [hdq, h3']) hd2
      · exact absurd (h4' ▸ hkdvd) h4
      · exact absurd (h5' ▸ hkdvd) h5
      · exact absurd (by rw [hdq, h6']) hd3
    · omega
  exact lt_div_of_quot_gt (by norm_num) hkgt hkdvd hdq hdpos h6

lemma topThree_30 {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    TopThree n (n / 2) (n / 3) (n / 5) := by
  refine ⟨div_mem_properDivisors hn (by norm_num) h2,
          div_mem_properDivisors hn (by norm_num) h3,
          div_mem_properDivisors hn (by norm_num) h5,
          (Nat.div_lt_div_left hn.ne' h5 h3).mpr (by norm_num),
          (Nat.div_lt_div_left hn.ne' h3 h2).mpr (by norm_num), ?_⟩
  intro d hd hd1 hd2 hd3
  have hddvd : d ∣ n := dvd_of_mem_properDivisors hd
  have hdpos : 0 < d := pos_of_mem_properDivisors hd
  have hkdvd : n / d ∣ n := Nat.div_dvd_of_dvd hddvd
  have hk1 : 1 < n / d := (div_quot_mem hn hd).2.1
  have hdq : d = n / (n / d) := ((div_quot_mem hn hd).2.2).symm
  have hkgt : 5 < n / d := by
    rcases Nat.lt_or_ge (n / d) 6 with h | h
    · have hcases : n / d = 2 ∨ n / d = 3 ∨ n / d = 4 ∨ n / d = 5 := by omega
      rcases hcases with h2' | h3' | h4' | h5'
      · exact absurd (by rw [hdq, h2']) hd1
      · exact absurd (by rw [hdq, h3']) hd2
      · exact absurd (h4' ▸ hkdvd) h4
      · exact absurd (by rw [hdq, h5']) hd3
    · omega
  exact lt_div_of_quot_gt (by norm_num) hkgt hkdvd hdq hdpos h5

/-! ## The value of `f` in the three shapes -/

lemma f_eq_13 {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) (h4 : 4 ∣ n) : f n = 13 * (n / 12) := by
  rw [f_eq_of_topThree (topThree_12 hn h3 h4)]
  have h12 : 12 ∣ n := by
    simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 4) h3 h4
  omega

lemma f_eq_self {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (h4 : ¬ 4 ∣ n) (h5 : ¬ 5 ∣ n) :
    f n = n := by
  rw [f_eq_of_topThree (topThree_6 hn h6 h4 h5)]
  omega

lemma f_eq_31 {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    f n = 31 * (n / 30) := by
  rw [f_eq_of_topThree (topThree_30 hn h2 h4 h3 h5)]
  have h6 : 6 ∣ n := by
    simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2 h3
  have h30 : 30 ∣ n := by
    simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 6 5) h6 h5
  omega

end Submission.Obl.Root
