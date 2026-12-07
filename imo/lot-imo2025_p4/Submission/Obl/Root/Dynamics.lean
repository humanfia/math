import ChallengeDeps
import Submission.Helpers
import Submission.Obl.Root.Basic

open Finset

namespace Submission.Obl.Root

lemma factorization_twelve_two : (12 : ℕ).factorization 2 = 2 := by
  have h : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num)]
  have h1 : (2 ^ 2 : ℕ).factorization 2 = 2 := by
    rw [Nat.factorization_pow]
    simp [Pi.smul_apply, Nat.Prime.factorization_self (by norm_num : Nat.Prime 2)]
  have h2 : (3 : ℕ).factorization 2 = 0 := by
    rw [Nat.factorization_eq_zero_of_not_dvd]
    norm_num
  show (2 ^ 2 : ℕ).factorization 2 + (3 : ℕ).factorization 2 = 2
  rw [h1, h2]

/-! ## Parity and divisibility helpers -/

lemma odd_of_dvd_odd {n k : ℕ} (h : Odd n) (hk : k ∣ n) : Odd k := by
  obtain ⟨c, rfl⟩ := hk
  exact Nat.Odd.of_mul_left h

lemma odd_div_two {n : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) : Odd (n / 2) := by
  by_contra hcon
  obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hcon
  apply h4
  refine ⟨t, ?_⟩
  have h : n = 2 * (n / 2) := (Nat.mul_div_cancel' h2).symm
  rw [h, ht]; ring

lemma odd_dvd_div_two {n k : ℕ} (h2 : 2 ∣ n) (hk : k ∣ n) (hko : Odd k) : k ∣ n / 2 := by
  obtain ⟨m, rfl⟩ := h2
  have hkm : k ∣ m := by
    have h1 : k ∣ m * 2 := by rwa [Nat.mul_comm]
    exact (Nat.Coprime.dvd_mul_right hko.coprime_two_right).mp h1
  rwa [Nat.mul_div_right m (by norm_num : 0 < 2)]

/-- For odd `k` dividing `n` with `2 ∣ n`, `n / k = 2 * (n / 2 / k)`. -/
lemma div_odd_eq {n k : ℕ} (h2 : 2 ∣ n) (hk : k ∣ n) (hko : Odd k) :
    n / k = 2 * (n / 2 / k) := by
  obtain ⟨m, rfl⟩ := h2
  have hkm : k ∣ m := by
    have h1 : k ∣ m * 2 := by rwa [Nat.mul_comm]
    exact (Nat.Coprime.dvd_mul_right hko.coprime_two_right).mp h1
  rw [Nat.mul_div_right m (by norm_num : 0 < 2)]
  exact Nat.mul_div_assoc 2 hkm

/-- For odd `k` dividing `n` with `2 ∣ n`, twice `n / (2 * k)` is `n / k`. -/
lemma two_mul_div_two_mul {n k : ℕ} (h2 : 2 ∣ n) (hk : k ∣ n) (hko : Odd k) :
    2 * (n / (2 * k)) = n / k := by
  obtain ⟨m, rfl⟩ := h2
  have hkm : k ∣ m := by
    have h1 : k ∣ m * 2 := by rwa [Nat.mul_comm]
    exact (Nat.Coprime.dvd_mul_right hko.coprime_two_right).mp h1
  rw [Nat.mul_div_mul_left m k (by norm_num : 0 < 2)]
  exact (Nat.mul_div_assoc 2 hkm).symm

lemma three_le_card_properDivisors {N : ℕ} (hN : 0 < N) (h6 : 6 ∣ N) :
    3 ≤ (Nat.properDivisors N).card := by
  have h2 : 2 ∣ N := dvd_trans (by norm_num : 2 ∣ 6) h6
  have h3 : 3 ∣ N := dvd_trans (by norm_num : 3 ∣ 6) h6
  have hsub : ({N / 2, N / 3, N / 6} : Finset ℕ) ⊆ Nat.properDivisors N := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact div_mem_properDivisors hN (by norm_num) h2
    · exact div_mem_properDivisors hN (by norm_num) h3
    · exact div_mem_properDivisors hN (by norm_num) h6
  have hcard : ({N / 2, N / 3, N / 6} : Finset ℕ).card = 3 := by
    have h1 : N / 2 ≠ N / 3 := by omega
    have h2 : N / 2 ≠ N / 6 := by omega
    have h3 : N / 3 ≠ N / 6 := by omega
    rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h3),
        Finset.card_singleton]
  calc 3 = ({N / 2, N / 3, N / 6} : Finset ℕ).card := hcard.symm
    _ ≤ (Nat.properDivisors N).card := Finset.card_le_card hsub

/-! ## Behaviour of `f` on odd numbers -/

lemma f_lt_of_odd {n : ℕ} (hn : 0 < n) (hcard : 3 ≤ (Nat.properDivisors n).card)
    (hodd : Odd n) : f n < n ∧ Odd (f n) := by
  obtain ⟨d1, d2, d3, ⟨hm1, hm2, hm3, h32, h21, hlt⟩, hf⟩ := exists_topThree hn hcard
  obtain ⟨hkd1, hkd2, hkd3, hk1g, hk2g, hk3g, hk12, hk23, hr1, hr2, hr3, hmin⟩ :=
    topThree_quot hn ⟨hm1, hm2, hm3, h32, h21, hlt⟩
  have hd1odd : Odd d1 := odd_of_dvd_odd hodd (dvd_of_mem_properDivisors hm1)
  have hd2odd : Odd d2 := odd_of_dvd_odd hodd (dvd_of_mem_properDivisors hm2)
  have hd3odd : Odd d3 := odd_of_dvd_odd hodd (dvd_of_mem_properDivisors hm3)
  have hk1odd : Odd (n / d1) := odd_of_dvd_odd hodd hkd1
  have hk2odd : Odd (n / d2) := odd_of_dvd_odd hodd hkd2
  have hk3odd : Odd (n / d3) := odd_of_dvd_odd hodd hkd3
  have hk1ge : 3 ≤ n / d1 := by
    obtain ⟨t, ht⟩ := hk1odd
    omega
  have hk2ge : 5 ≤ n / d2 := by
    obtain ⟨t, ht⟩ := hk2odd
    omega
  have hk3ge : 7 ≤ n / d3 := by
    obtain ⟨t, ht⟩ := hk3odd
    omega
  have hd1le : d1 ≤ n / 3 := by
    have h := Nat.div_le_div_left (a := n) (b := n / d1) (c := 3) hk1ge (by norm_num)
    rwa [hr1] at h
  have hd2le : d2 ≤ n / 5 := by
    have h := Nat.div_le_div_left (a := n) (b := n / d2) (c := 5) hk2ge (by norm_num)
    rwa [hr2] at h
  have hd3le : d3 ≤ n / 7 := by
    have h := Nat.div_le_div_left (a := n) (b := n / d3) (c := 7) hk3ge (by norm_num)
    rwa [hr3] at h
  refine ⟨?_, ?_⟩
  · rw [hf]; omega
  · rw [hf]
    exact (Odd.add_odd hd1odd hd2odd).add_odd hd3odd


/-! ## Behaviour of `f` on even numbers not divisible by three -/

lemma f_even_not3_v2one {n : ℕ} (hn : 0 < n) (hcard : 3 ≤ (Nat.properDivisors n).card)
    (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) (h3 : ¬ 3 ∣ n) :
    f n < n ∧ (Odd (f n) ∨ ¬ 3 ∣ f n) := by
  obtain ⟨d1, d2, d3, ⟨hm1, hm2, hm3, h32, h21, hlt⟩, hf⟩ := exists_topThree hn hcard
  obtain ⟨hkd1, hkd2, hkd3, hk1g, hk2g, hk3g, hk12, hk23, hr1, hr2, hr3, hmin⟩ :=
    topThree_quot hn ⟨hm1, hm2, hm3, h32, h21, hlt⟩
  obtain ⟨hmin1, hmin2, hmin3⟩ := topThree_kmin hn ⟨hm1, hm2, hm3, h32, h21, hlt⟩
  have hk1eq : n / d1 = 2 := by
    have := hmin1 2 h2 (by norm_num)
    omega
  have hd1eq : d1 = n / 2 := by rw [← hr1, hk1eq]
  have hk2odd : Odd (n / d2) := by
    by_contra hcon
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hcon
    have htdvd : t ∣ n := by
      have h1 : t ∣ t + t := dvd_add (dvd_refl t) (dvd_refl t)
      exact dvd_trans h1 (ht ▸ hkd2)
    have htpos : 1 < t := by omega
    have htlt : t < n / d2 := by omega
    have htne2 : t ≠ 2 := by
      intro ht2
      apply h4
      have hk : n / d2 = 4 := by omega
      exact hk ▸ hkd2
    have hk1lt : n / d1 < t := by omega
    have hge := hmin2 t htdvd htpos hk1lt
    omega
  have hk2ge : 5 ≤ n / d2 := by
    by_contra hcon
    have hcases : n / d2 = 3 ∨ n / d2 = 4 := by omega
    rcases hcases with h3' | h4'
    · exact absurd (h3' ▸ hkd2) h3
    · exact absurd (h4' ▸ hkd2) h4
  have hk3ge : 6 ≤ n / d3 := by
    have := hk23
    omega
  have hd2le : d2 ≤ n / 5 := by
    have h := Nat.div_le_div_left (a := n) (b := n / d2) (c := 5) hk2ge (by norm_num)
    rwa [hr2] at h
  have hd3le : d3 ≤ n / 6 := by
    have h := Nat.div_le_div_left (a := n) (b := n / d3) (c := 6) hk3ge (by norm_num)
    rwa [hr3] at h
  have hflt : f n < n := by rw [hf]; omega
  refine ⟨hflt, ?_⟩
  rcases Nat.even_or_odd (f n) with hfe | hfo
  · right
    -- if `n / d3` were odd then `f n` would be odd
    have hk3even : Even (n / d3) := by
      by_contra hcon
      have hk3odd : Odd (n / d3) := Nat.not_even_iff_odd.mp hcon
      have he2 : Even d2 := by
        rw [← hr2, div_odd_eq h2 hkd2 hk2odd]
        exact even_two_mul _
      have he3 : Even d3 := by
        rw [← hr3, div_odd_eq h2 hkd3 hk3odd]
        exact even_two_mul _
      have ho : Odd d1 := by rw [hd1eq]; exact odd_div_two h2 h4
      have hodd : Odd (f n) := by
        rw [hf]
        exact (ho.add_even he2).add_even he3
      exact (Nat.not_even_iff_odd.mpr hodd) hfe
    obtain ⟨t, ht⟩ := hk3even
    have htdvd : t ∣ n := by
      have h1 : t ∣ t + t := dvd_add (dvd_refl t) (dvd_refl t)
      exact dvd_trans h1 (ht ▸ hkd3)
    have htpos : 1 < t := by omega
    have htne2 : t ≠ 2 := by
      intro ht2
      apply h4
      have hk : n / d3 = 4 := by omega
      exact hk ▸ hkd3
    have hk1lt : n / d1 < t := by omega
    have htge : n / d2 ≤ t := hmin2 t htdvd htpos hk1lt
    have htle : t ≤ n / d2 := by
      by_contra hcon
      have hlt : n / d2 < t := by omega
      have := hmin3 t htdvd htpos hlt
      omega
    have hk3eq : n / d3 = 2 * (n / d2) := by omega
    have h3' : 2 * d3 = d2 := by
      rw [← hr3, hk3eq, two_mul_div_two_mul h2 hkd2 hk2odd]
      exact hr2
    have h2f : 2 * f n = n + 3 * d2 := by
      have h1 : 2 * d1 = n := by rw [hd1eq]; exact Nat.mul_div_cancel' h2
      rw [hf]
      calc 2 * (d1 + d2 + d3) = 2 * d1 + 2 * d2 + 2 * d3 := by ring
        _ = n + 2 * d2 + d2 := by rw [h1, h3']
        _ = n + 3 * d2 := by ring
    intro h3f
    have h3_2f : 3 ∣ 2 * f n := dvd_mul_of_dvd_right h3f 2
    rw [h2f] at h3_2f
    have h3n : 3 ∣ n := by
      have hcomm : 3 ∣ 3 * d2 + n := by rwa [Nat.add_comm] at h3_2f
      exact (Nat.dvd_add_iff_right (k := 3) (m := 3 * d2) ⟨d2, rfl⟩).mpr hcomm
    exact h3 h3n
  · exact Or.inl hfo

lemma f_even_not3_four {n : ℕ} (hn : 0 < n) (hcard : 3 ≤ (Nat.properDivisors n).card)
    (h4 : 4 ∣ n) (h3 : ¬ 3 ∣ n) :
    f n < n ∧ (Odd (f n) ∨ ¬ 3 ∣ f n) := by
  obtain ⟨d1, d2, d3, ⟨hm1, hm2, hm3, h32, h21, hlt⟩, hf⟩ := exists_topThree hn hcard
  obtain ⟨hkd1, hkd2, hkd3, hk1g, hk2g, hk3g, hk12, hk23, hr1, hr2, hr3, hmin⟩ :=
    topThree_quot hn ⟨hm1, hm2, hm3, h32, h21, hlt⟩
  obtain ⟨hmin1, hmin2, hmin3⟩ := topThree_kmin hn ⟨hm1, hm2, hm3, h32, h21, hlt⟩
  have h2 : 2 ∣ n := dvd_trans (by norm_num : 2 ∣ 4) h4
  have hk1eq : n / d1 = 2 := by
    have := hmin1 2 h2 (by norm_num)
    omega
  have hd1eq : d1 = n / 2 := by rw [← hr1, hk1eq]
  have hk2eq : n / d2 = 4 := by
    have hle : n / d2 ≤ 4 := hmin2 4 h4 (by norm_num) (by omega)
    have hgt : 2 < n / d2 := by omega
    by_contra hcon
    have hk : n / d2 = 3 := by omega
    exact absurd (hk ▸ hkd2) h3
  have hd2eq : d2 = n / 4 := by rw [← hr2, hk2eq]
  have hk3ge : 5 ≤ n / d3 := by
    have := hk23
    omega
  have hd3le : d3 ≤ n / 5 := by
    have h := Nat.div_le_div_left (a := n) (b := n / d3) (c := 5) hk3ge (by norm_num)
    rwa [hr3] at h
  have hflt : f n < n := by rw [hf, hd1eq, hd2eq]; omega
  refine ⟨hflt, Or.inr ?_⟩
  have h4f : 4 * f n = 3 * n + 4 * d3 := by
    have h1 : 4 * d1 = 2 * n := by
      calc 4 * d1 = 4 * (n / 2) := by rw [hd1eq]
        _ = 2 * (2 * (n / 2)) := by ring
        _ = 2 * n := by rw [Nat.mul_div_cancel' h2]
    have h2' : 4 * d2 = n := by rw [hd2eq]; exact Nat.mul_div_cancel' h4
    rw [hf]
    calc 4 * (d1 + d2 + d3) = 4 * d1 + 4 * d2 + 4 * d3 := by ring
      _ = 2 * n + n + 4 * d3 := by rw [h1, h2']
      _ = 3 * n + 4 * d3 := by ring
  intro h3f
  have h3_4f : 3 ∣ 4 * f n := dvd_mul_of_dvd_right h3f 4
  rw [h4f] at h3_4f
  have h34 : 3 ∣ 4 * d3 :=
    (Nat.dvd_add_iff_right (k := 3) (m := 3 * n) ⟨n, rfl⟩).mpr h3_4f
  have h3k : 3 ∣ d3 := by
    have h := (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h34
    rcases h with h | h
    · exact absurd h (by norm_num)
    · exact h
  exact h3 (dvd_trans h3k (dvd_of_mem_properDivisors hm3))

/-- One step of the process, under the invariant "odd, or even and not divisible by 3". -/
lemma f_step_of_P {n : ℕ} (hn : 0 < n) (hcard : 3 ≤ (Nat.properDivisors n).card)
    (hP : Odd n ∨ (Even n ∧ ¬ 3 ∣ n)) :
    f n < n ∧ (Odd (f n) ∨ (Even (f n) ∧ ¬ 3 ∣ f n)) := by
  rcases hP with ho | ⟨he, h3⟩
  · obtain ⟨hlt, hof⟩ := f_lt_of_odd hn hcard ho
    exact ⟨hlt, Or.inl hof⟩
  · have h2 : 2 ∣ n := even_iff_two_dvd.mp he
    by_cases h4 : 4 ∣ n
    · obtain ⟨hlt, hd⟩ := f_even_not3_four hn hcard h4 h3
      rcases hd with hof | h3f
      · exact ⟨hlt, Or.inl hof⟩
      · rcases Nat.even_or_odd (f n) with hef | hof
        · exact ⟨hlt, Or.inr ⟨hef, h3f⟩⟩
        · exact ⟨hlt, Or.inl hof⟩
    · obtain ⟨hlt, hd⟩ := f_even_not3_v2one hn hcard h2 h4 h3
      rcases hd with hof | h3f
      · exact ⟨hlt, Or.inl hof⟩
      · rcases Nat.even_or_odd (f n) with hef | hof
        · exact ⟨hlt, Or.inr ⟨hef, h3f⟩⟩
        · exact ⟨hlt, Or.inl hof⟩


/-! ## Infinite sequences -/

def InfSeq (n : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, a 0 = n ∧
    ∀ i, 0 < a i ∧ 3 ≤ (Nat.properDivisors (a i)).card ∧ a (i + 1) = f (a i)

lemma InfSeq.tail {n : ℕ} (h : InfSeq n) : InfSeq (f n) := by
  obtain ⟨a, ha0, ha⟩ := h
  refine ⟨fun i => a (i + 1), ?_, ?_⟩
  · simpa [ha0] using (ha 0).2.2
  · intro i
    exact ha (i + 1)

lemma no_inf_desc {a : ℕ → ℕ} (hdec : ∀ i, a (i + 1) < a i) : False := by
  have hle : ∀ i, a i + i ≤ a 0 := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
        have := hdec k
        omega
  have := hle (a 0 + 1)
  omega

lemma not_infSeq_of_P {n : ℕ} (hinf : InfSeq n)
    (hP : Odd n ∨ (Even n ∧ ¬ 3 ∣ n)) : False := by
  obtain ⟨a, ha0, ha⟩ := hinf
  have hPall : ∀ i, Odd (a i) ∨ (Even (a i) ∧ ¬ 3 ∣ a i) := by
    intro i
    induction i with
    | zero => rwa [ha0]
    | succ k ih =>
        have hstep := f_step_of_P (ha k).1 (ha k).2.1 ih
        simpa [(ha k).2.2] using hstep.2
  have hdec : ∀ i, a (i + 1) < a i := by
    intro i
    have hstep := f_step_of_P (ha i).1 (ha i).2.1 (hPall i)
    simpa [(ha i).2.2] using hstep.1
  exact no_inf_desc hdec

/-! ## Numbers of the answer shape -/

def Good (n : ℕ) : Prop := ∃ e l, n = 12 ^ e * 6 * l ∧ l.Coprime 10

lemma odd_div30 {n : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    Odd (n / 30) := by
  have h6 : 6 ∣ n := by
    simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2 h3
  have h30 : 30 ∣ n := by
    simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 6 5) h6 h5
  by_contra hcon
  obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hcon
  apply h4
  refine ⟨15 * t, ?_⟩
  have h : n = 30 * (n / 30) := (Nat.mul_div_cancel' h30).symm
  rw [h, ht]
  ring

lemma good_of_six {N : ℕ} (h6 : 6 ∣ N) (h4 : ¬ 4 ∣ N) (h5 : ¬ 5 ∣ N) : Good N := by
  have h2l : ¬ 2 ∣ N / 6 := by
    intro h
    apply h4
    obtain ⟨t, ht⟩ := h
    refine ⟨3 * t, ?_⟩
    have hN6 : N = 6 * (N / 6) := (Nat.mul_div_cancel' h6).symm
    rw [hN6, ht]
    ring
  have h5l : ¬ 5 ∣ N / 6 := by
    intro h
    apply h5
    have hN6 : N = (N / 6) * 6 := by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' h6).symm
    rw [hN6]
    exact dvd_mul_of_dvd_left h 6
  refine ⟨0, N / 6, ?_, ?_⟩
  · rw [pow_zero, one_mul]
    exact (Nat.mul_div_cancel' h6).symm
  · have hc2 : (N / 6).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2l).symm
    have hc5 : (N / 6).Coprime 5 :=
      ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5l).symm
    have h := (Nat.coprime_mul_iff_right (k := N / 6) (m := 2) (n := 5)).mpr ⟨hc2, hc5⟩
    simpa using h

lemma good13 {m : ℕ} (hm : 0 < m) (h3 : 3 ∣ m) (h4 : 4 ∣ m) (hg : Good (f m)) : Good m := by
  obtain ⟨e, l, hfl, hcl⟩ := hg
  have hfm : f m = 13 * (m / 12) := f_eq_13 hm h3 h4
  have hm12 : 12 ∣ m := by
    simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 4) h3 h4
  have h13fm : 13 ∣ f m := ⟨m / 12, hfm⟩
  have h13l : 13 ∣ l := by
    have h : 13 ∣ 12 ^ e * 6 * l := by rw [← hfl]; exact h13fm
    have hc : Nat.Coprime 13 (12 ^ e * 6) := by
      have h12 : Nat.Coprime 13 12 := by norm_num
      have h6 : Nat.Coprime 13 6 := by norm_num
      exact (Nat.coprime_mul_iff_right (k := 13) (m := 12 ^ e) (n := 6)).mpr
        ⟨h12.pow_right e, h6⟩
    exact (hc.dvd_mul_left).mp h
  obtain ⟨l', rfl⟩ := h13l
  refine ⟨e + 1, l', ?_, ?_⟩
  · have h1 : m / 12 = f m / 13 := by
      rw [hfm, Nat.mul_div_right (m / 12) (by norm_num : 0 < 13)]
    have h2 : f m / 13 = 12 ^ e * 6 * l' := by
      rw [hfl]
      have hr : 12 ^ e * 6 * (13 * l') = 13 * (12 ^ e * 6 * l') := by ring
      rw [hr, Nat.mul_div_right (12 ^ e * 6 * l') (by norm_num : 0 < 13)]
    calc m = 12 * (m / 12) := (Nat.mul_div_cancel' hm12).symm
      _ = 12 * (f m / 13) := by rw [h1]
      _ = 12 * (12 ^ e * 6 * l') := by rw [h2]
      _ = 12 ^ (e + 1) * 6 * l' := by rw [pow_succ]; ring
  · exact Nat.Coprime.coprime_dvd_left ⟨13, by ring⟩ hcl

/-- Strong induction on the $2$-adic valuation for the case `4 ∣ n`, `3 ∣ n`. -/
lemma good_of_four {n : ℕ} (hinf : InfSeq n) (h4 : 4 ∣ n) (h3 : 3 ∣ n) (hn : 0 < n) :
    Good n := by
  have key : ∀ a, ∀ m : ℕ, m.factorization 2 = a → 4 ∣ m → 3 ∣ m → InfSeq m → Good m := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro m hfac hm4 hm3 hinfm
      have hm0 : 0 < m := by
        obtain ⟨s, hs0, hs⟩ := hinfm
        rw [← hs0]
        exact (hs 0).1
      have ha2 : 2 ≤ a := by
        have h : 2 ^ 2 ∣ m := by simpa using hm4
        have h2le := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hm0.ne').mp h
        omega
      have hm12 : 12 ∣ m := by
        simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 4) hm3 hm4
      have hm12ne : m / 12 ≠ 0 := by
        intro h
        have hh := Nat.mul_div_cancel' hm12
        rw [h, Nat.mul_zero] at hh
        exact hm0.ne' hh.symm
      have hfac12 : (12 : ℕ).factorization 2 = 2 := factorization_twelve_two
      have hfacm : m.factorization 2 = 2 + (m / 12).factorization 2 := by
        conv_lhs => rw [← Nat.mul_div_cancel' hm12]
        rw [Nat.factorization_mul (by norm_num : (12 : ℕ) ≠ 0) hm12ne]
        show (12 : ℕ).factorization 2 + (m / 12).factorization 2
            = 2 + (m / 12).factorization 2
        rw [hfac12]
      have hfm : f m = 13 * (m / 12) := f_eq_13 hm0 hm3 hm4
      have hfac13 : (13 : ℕ).factorization 2 = 0 := by
        rw [Nat.factorization_eq_zero_of_not_dvd]
        norm_num
      have hm1fac : (f m).factorization 2 = a - 2 := by
        rw [hfm, Nat.factorization_mul (by norm_num : (13 : ℕ) ≠ 0) hm12ne]
        show (13 : ℕ).factorization 2 + (m / 12).factorization 2 = a - 2
        rw [hfac13, Nat.zero_add]
        omega
      have ha_lt : a - 2 < a := by omega
      by_cases hcase : 4 ∣ f m ∧ 3 ∣ f m
      · exact good13 hm0 hm3 hm4
          (ih (a - 2) ha_lt (f m) hm1fac hcase.1 hcase.2 (InfSeq.tail hinfm))
      · by_cases h4fm : 4 ∣ f m
        · have h3fm : ¬ 3 ∣ f m := fun h => hcase ⟨h4fm, h⟩
          have hefm : Even (f m) := even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 4) h4fm)
          exact False.elim (not_infSeq_of_P (InfSeq.tail hinfm) (Or.inr ⟨hefm, h3fm⟩))
        · by_cases h3fm : 3 ∣ f m
          · rcases Nat.even_or_odd (f m) with hefm | hofm
            · have h2fm : 2 ∣ f m := even_iff_two_dvd.mp hefm
              have hposfm : 0 < f m := by
                obtain ⟨s, hs0, hs⟩ := InfSeq.tail hinfm
                rw [← hs0]
                exact (hs 0).1
              by_cases h5fm : 5 ∣ f m
              · have hodd : Odd (f (f m)) := by
                  have h31 : f (f m) = 31 * (f m / 30) :=
                    f_eq_31 hposfm h2fm h4fm h3fm h5fm
                  rw [h31]
                  exact Odd.mul (by norm_num : Odd 31) (odd_div30 h2fm h4fm h3fm h5fm)
                exact False.elim
                  (not_infSeq_of_P (InfSeq.tail (InfSeq.tail hinfm)) (Or.inl hodd))
              · have h6fm : 6 ∣ f m := by
                  simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd
                    (by norm_num : Nat.Coprime 2 3) h2fm h3fm
                exact good13 hm0 hm3 hm4 (good_of_six h6fm h4fm h5fm)
            · exact False.elim (not_infSeq_of_P (InfSeq.tail hinfm) (Or.inl hofm))
          · rcases Nat.even_or_odd (f m) with hefm | hofm
            · exact False.elim (not_infSeq_of_P (InfSeq.tail hinfm) (Or.inr ⟨hefm, h3fm⟩))
            · exact False.elim (not_infSeq_of_P (InfSeq.tail hinfm) (Or.inl hofm))
  exact key (n.factorization 2) n rfl h4 h3 hinf

lemma good_of_infSeq {n : ℕ} (hinf : InfSeq n) : Good n := by
  have hn : 0 < n := by
    obtain ⟨a, ha0, ha⟩ := hinf
    rw [← ha0]
    exact (ha 0).1
  have hcard : 3 ≤ (Nat.properDivisors n).card := by
    obtain ⟨a, ha0, ha⟩ := hinf
    rw [← ha0]
    exact (ha 0).2.1
  have hnotP : ¬ (Odd n ∨ (Even n ∧ ¬ 3 ∣ n)) := fun hP => not_infSeq_of_P hinf hP
  have heven : Even n := by
    by_contra h
    exact hnotP (Or.inl (Nat.not_even_iff_odd.mp h))
  have h3 : 3 ∣ n := by
    by_contra h
    exact hnotP (Or.inr ⟨heven, h⟩)
  have h2 : 2 ∣ n := even_iff_two_dvd.mp heven
  by_cases h4 : 4 ∣ n
  · exact good_of_four hinf h4 h3 hn
  · have h6 : 6 ∣ n := by
      simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2 h3
    by_cases h5 : 5 ∣ n
    · have hodd : Odd (f n) := by
        have h31 : f n = 31 * (n / 30) := f_eq_31 hn h2 h4 h3 h5
        rw [h31]
        exact Odd.mul (by norm_num : Odd 31) (odd_div30 h2 h4 h3 h5)
      exact False.elim (not_infSeq_of_P (InfSeq.tail hinf) (Or.inl hodd))
    · exact good_of_six h6 h4 h5

lemma good_has_infSeq {n : ℕ} (hg : Good n) : InfSeq n := by
  obtain ⟨e0, l0, hn, hcop⟩ := hg
  let a : ℕ → ℕ := fun i => Nat.rec n (fun _ x => f x) i
  have ha0 : a 0 = n := rfl
  have hstep : ∀ i, a (i + 1) = f (a i) := fun i => rfl
  have hcop0 : Nat.Coprime l0 10 := hcop
  have hinv : ∀ i, ∃ e l, a i = 12 ^ e * 6 * l ∧ l.Coprime 10 := by
    intro i
    induction i with
    | zero => exact ⟨e0, l0, hn, hcop0⟩
    | succ k ih =>
      obtain ⟨e, l, hae, hcl⟩ := ih
      by_cases he : e = 0
      · subst he
        have h6 : 6 ∣ a k := by rw [hae]; exact dvd_mul_right 6 l
        have hlpos : 0 < l := by
          rcases Nat.eq_zero_or_pos l with h0 | h
          · subst h0; simp [Nat.coprime_zero_left] at hcl
          · exact h
        have hpos : 0 < a k := by
          rw [hae]
          exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by norm_num)) hlpos
        have h4 : ¬ 4 ∣ a k := by
          rw [hae]
          intro h
          have h2l : 2 ∣ l := by
            obtain ⟨t, ht⟩ := h
            have ht' : 6 * l = 4 * t := by simpa using ht
            have h3' : 2 ∣ 3 * l := by
              refine ⟨t, ?_⟩
              have hEq : 2 * (3 * l) = 2 * (2 * t) := by
                rw [show 2 * (3 * l) = 6 * l by ring,
                  show 2 * (2 * t) = 4 * t by ring, ht']
              exact Nat.mul_left_cancel (by norm_num : 0 < 2) hEq
            exact (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 2 3)).mp h3'
          have hc : Nat.Coprime l 2 := hcl.coprime_dvd_right (by norm_num : 2 ∣ 10)
          exact (Nat.prime_two.coprime_iff_not_dvd.mp hc.symm) h2l
        have h5 : ¬ 5 ∣ a k := by
          rw [hae]
          intro h
          have h5l : 5 ∣ l := by
            have h' : 5 ∣ l * 6 := by rwa [Nat.mul_comm]
            exact (Nat.Coprime.dvd_mul_right (by norm_num : Nat.Coprime 5 6)).mp h'
          have hc : Nat.Coprime l 5 := hcl.coprime_dvd_right (by norm_num : 5 ∣ 10)
          exact ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mp hc.symm) h5l
        have hfix : f (a k) = a k := f_eq_self hpos h6 h4 h5
        exact ⟨0, l, by rw [hstep, hfix, hae], hcl⟩
      · have hepos : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he
        have h4 : 4 ∣ a k := by
          rw [hae]
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left
              (dvd_trans (by norm_num : (4 : ℕ) ∣ 12) (dvd_pow_self 12 he)) 6) l
        have h3 : 3 ∣ a k := by
          rw [hae]
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left
              (dvd_trans (by norm_num : (3 : ℕ) ∣ 12) (dvd_pow_self 12 he)) 6) l
        have hlpos : 0 < l := by
          rcases Nat.eq_zero_or_pos l with h0 | h
          · subst h0; simp [Nat.coprime_zero_left] at hcl
          · exact h
        have hpos : 0 < a k := by
          rw [hae]
          exact Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) e) (by norm_num)) hlpos
        have hf : f (a k) = 13 * (a k / 12) := f_eq_13 hpos h3 h4
        refine ⟨e - 1, 13 * l, ?_, ?_⟩
        · rw [hstep, hf, hae]
          have hdiv : (12 ^ e * 6 * l) / 12 = 12 ^ (e - 1) * 6 * l := by
            have hpow : 12 ^ e = 12 * 12 ^ (e - 1) := by
              cases e with
              | zero => omega
              | succ d =>
                  rw [pow_succ, show d + 1 - 1 = d by omega]
                  ring
            rw [hpow]
            rw [show 12 * 12 ^ (e - 1) * 6 * l = 12 * (12 ^ (e - 1) * 6 * l) by ring]
            rw [Nat.mul_div_right (12 ^ (e - 1) * 6 * l) (by norm_num : 0 < 12)]
          rw [hdiv]
          ring
        · exact Nat.Coprime.mul_left (by norm_num : Nat.Coprime 13 10) hcl
  refine ⟨a, ha0, ?_⟩
  intro i
  obtain ⟨e, l, hae, hcl⟩ := hinv i
  have hlpos : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h0 | h
    · subst h0; simp [Nat.coprime_zero_left] at hcl
    · exact h
  have hpos : 0 < a i := by
    rw [hae]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) e) (by norm_num)) hlpos
  have h6 : 6 ∣ a i := by
    rw [hae]
    rw [show 12 ^ e * 6 * l = 6 * (12 ^ e * l) by ring]
    exact dvd_mul_right 6 _
  exact ⟨hpos, three_le_card_properDivisors hpos h6, hstep i⟩

end Submission.Obl.Root
