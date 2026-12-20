import ChallengeDeps

namespace Submission

open Finset
open scoped BigOperators

lemma b_zero : b 0 = 0 := b.eq_1

lemma b_succ (n : ℕ) : b (n + 1) = 2 * (b n) ^ 2 + b n + 1 := b.eq_2 n

/-- Congruence of products: if `M` divides every difference `a i - c i`, it divides
the difference of the products. -/
lemma dvd_prod_sub_prod {s : Finset ℕ} {M : ℤ} {a c : ℕ → ℤ}
    (h : ∀ i ∈ s, M ∣ a i - c i) : M ∣ (∏ i ∈ s, a i) - (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have h1 : M ∣ a i - c i := h i (mem_insert_self i s)
    have h2 : M ∣ (∏ j ∈ s, a j) - (∏ j ∈ s, c j) :=
      ih (fun j hj => h j (mem_insert_of_mem hj))
    have key : a i * (∏ j ∈ s, a j) - c i * (∏ j ∈ s, c j)
        = a i * ((∏ j ∈ s, a j) - (∏ j ∈ s, c j)) + (a i - c i) * (∏ j ∈ s, c j) := by
      ring
    rw [key]
    exact dvd_add (h2.mul_left _) (h1.mul_right _)

/-- Factorization: `b (n+m) - b n = b m * ∏_{l<n} (2 b (m+l) + 2 b l + 1)`. -/
lemma b_add_sub (n m : ℕ) :
    b (n + m) - b n = b m * ∏ l ∈ range n, (2 * b (m + l) + 2 * b l + 1) := by
  induction n with
  | zero => simp [b_zero]
  | succ n ih =>
    have h1 : b (n + 1 + m) = 2 * (b (m + n)) ^ 2 + b (m + n) + 1 := by
      rw [show n + 1 + m = (m + n) + 1 by omega, b_succ]
    have ih' : b (m + n) - b n = b m * ∏ l ∈ range n, (2 * b (m + l) + 2 * b l + 1) := by
      rw [Nat.add_comm m n]
      exact ih
    have key : 2 * (b (m + n)) ^ 2 + b (m + n) + 1 - (2 * (b n) ^ 2 + b n + 1)
        = (b (m + n) - b n) * (2 * (b (m + n) + b n) + 1) := by
      ring
    rw [h1, b_succ n, key, ih', prod_range_succ]
    ring

/-- Telescoping: `b n = 2 * ∑_{j<n} (b j)^2 + n`. -/
lemma b_eq_sum (n : ℕ) : b n = 2 * (∑ j ∈ range n, (b j) ^ 2) + n := by
  induction n with
  | zero => simp [b_zero]
  | succ n ih =>
    rw [b_succ n, sum_range_succ, ih]
    push_cast
    ring

/-- Exact 2-adic valuation: `x = 2^n * u` with `u` odd. -/
def V (n : ℕ) (x : ℤ) : Prop := ∃ u : ℤ, x = 2 ^ n * u ∧ Odd u

lemma V.dvd {n : ℕ} {x : ℤ} (h : V n x) : (2 : ℤ) ^ n ∣ x := by
  obtain ⟨u, hu, _⟩ := h
  exact ⟨u, hu⟩

lemma V.not_dvd {n : ℕ} {x : ℤ} (h : V n x) : ¬((2 : ℤ) ^ (n + 1) ∣ x) := by
  obtain ⟨u, hu, huo⟩ := h
  intro hd
  rw [hu, pow_succ] at hd
  have h2 : (2 : ℤ) ∣ u :=
    (mul_dvd_mul_iff_left (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0))).mp hd
  obtain ⟨k, hk⟩ := huo
  obtain ⟨m, hm⟩ := h2
  omega

lemma V.mul {a b : ℕ} {x y : ℤ} (hx : V a x) (hy : V b y) : V (a + b) (x * y) := by
  obtain ⟨u, hu, huo⟩ := hx
  obtain ⟨v, hv, hvo⟩ := hy
  refine ⟨u * v, ?_, huo.mul hvo⟩
  rw [hu, hv, pow_add]
  ring

lemma V.of_dvd_not_dvd {n : ℕ} {x : ℤ} (h1 : (2 : ℤ) ^ n ∣ x)
    (h2 : ¬((2 : ℤ) ^ (n + 1) ∣ x)) : V n x := by
  obtain ⟨u, hu⟩ := h1
  refine ⟨u, hu, ?_⟩
  rw [hu, pow_succ] at h2
  by_contra hodd
  rw [Int.not_odd_iff_even] at hodd
  exact h2 (mul_dvd_mul_left _ (even_iff_two_dvd.mp hodd))

lemma dvd_two_mul_of_dvd {n : ℕ} {x : ℤ} (h : (2 : ℤ) ^ n ∣ x) :
    (2 : ℤ) ^ (n + 1) ∣ 2 * x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, by rw [hw, pow_succ]; ring⟩

lemma dvd_sq_of_dvd {n : ℕ} {x : ℤ} (h : (2 : ℤ) ^ n ∣ x) : (2 : ℤ) ^ n ∣ x ^ 2 := by
  obtain ⟨w, hw⟩ := h
  exact ⟨(2 : ℤ) ^ n * w ^ 2, by rw [hw, mul_pow]; ring⟩

/-- `δ_l = b (2^(j+1) + l) - b l` is divisible by `2^(j+2)` when `b (2^(j+1))` is. -/
lemma b_sub_dvd (j : ℕ) {u : ℤ} (hu : b (2 ^ (j + 1)) = (2 : ℤ) ^ (j + 2) * u) (l : ℕ) :
    (2 : ℤ) ^ (j + 2) ∣ b (2 ^ (j + 1) + l) - b l := by
  have hfac := b_add_sub l (2 ^ (j + 1))
  rw [Nat.add_comm (2 ^ (j + 1)) l, hfac, hu]
  exact ⟨u * ∏ l' ∈ range l, (2 * b (2 ^ (j + 1) + l') + 2 * b l' + 1), by ring⟩

/-- The simultaneous induction statement at level `j+1`: `b (2^(j+1))` has exact
2-adic valuation `j+2`, and `∑_{i<2^(j+1)} (b i)^2 ≡ 2^j` modulo `2^(j+2)`. -/
def Good (j : ℕ) : Prop :=
  V (j + 2) (b (2 ^ (j + 1))) ∧
    (2 : ℤ) ^ (j + 2) ∣ (∑ i ∈ range (2 ^ (j + 1)), (b i) ^ 2) - 2 ^ j

lemma good_zero : Good 0 := by
  constructor
  · refine ⟨1, ?_, ⟨0, by norm_num⟩⟩
    norm_num [b_succ, b_zero]
  · norm_num [Finset.sum_range_succ, b_zero, b_succ]

lemma good_succ (j : ℕ) (hj : Good j) : Good (j + 1) := by
  obtain ⟨⟨u, hu, huo⟩, hQ⟩ := hj
  have hδ : ∀ l : ℕ, (2 : ℤ) ^ (j + 2) ∣ b (2 ^ (j + 1) + l) - b l := fun l =>
    b_sub_dvd j hu l
  have hQ2 : (∑ i ∈ range (2 ^ (j + 2)), (b i) ^ 2)
      = 2 * (∑ i ∈ range (2 ^ (j + 1)), (b i) ^ 2)
        + ∑ l ∈ range (2 ^ (j + 1)),
            (2 * b l * (b (2 ^ (j + 1) + l) - b l) + (b (2 ^ (j + 1) + l) - b l) ^ 2) := by
    have h2 : (2 : ℕ) ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
      ring
    have hsplit : (∑ i ∈ range (2 ^ (j + 1)), (b (2 ^ (j + 1) + i)) ^ 2)
        = (∑ i ∈ range (2 ^ (j + 1)), (b i) ^ 2)
          + ∑ i ∈ range (2 ^ (j + 1)),
              (2 * b i * (b (2 ^ (j + 1) + i) - b i) + (b (2 ^ (j + 1) + i) - b i) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h2, Finset.sum_range_add, hsplit]
    ring
  have hT : (2 : ℤ) ^ (j + 3)
      ∣ ∑ l ∈ range (2 ^ (j + 1)),
          (2 * b l * (b (2 ^ (j + 1) + l) - b l) + (b (2 ^ (j + 1) + l) - b l) ^ 2) := by
    apply Finset.dvd_sum
    intro l _
    have hq : (2 : ℤ) ^ (j + 3) = 2 * 2 ^ (j + 2) := by
      rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
      ring
    have h1 : (2 : ℤ) ^ (j + 3) ∣ 2 * b l * (b (2 ^ (j + 1) + l) - b l) := by
      obtain ⟨w, hw⟩ := hδ l
      refine ⟨b l * w, ?_⟩
      rw [hw, hq]
      ring
    have h2 : (2 : ℤ) ^ (j + 3) ∣ (b (2 ^ (j + 1) + l) - b l) ^ 2 := by
      obtain ⟨w, hw⟩ := hδ l
      refine ⟨2 ^ (j + 1) * w ^ 2, ?_⟩
      have hp : ((2 : ℤ) ^ (j + 2)) ^ 2 = (2 : ℤ) ^ (j + 3) * 2 ^ (j + 1) := by
        rw [← pow_mul, show (j + 2) * 2 = (j + 3) + (j + 1) by omega, pow_add]
      rw [hw, mul_pow, hp]
      ring
    exact dvd_add h1 h2
  have hQ' : (2 : ℤ) ^ (j + 3) ∣ (∑ i ∈ range (2 ^ (j + 2)), (b i) ^ 2) - 2 ^ (j + 1) := by
    obtain ⟨w, hw⟩ := hQ
    have hp : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have hq : (2 : ℤ) ^ (j + 3) = 2 * 2 ^ (j + 2) := by
      rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
      ring
    have e : 2 * (∑ i ∈ range (2 ^ (j + 1)), (b i) ^ 2) - (2 : ℤ) ^ (j + 1)
        = (2 : ℤ) ^ (j + 3) * w := by
      calc 2 * (∑ i ∈ range (2 ^ (j + 1)), (b i) ^ 2) - (2 : ℤ) ^ (j + 1)
          = 2 * ((∑ i ∈ range (2 ^ (j + 1)), (b i) ^ 2) - 2 ^ j) := by rw [hp]; ring
        _ = 2 * ((2 : ℤ) ^ (j + 2) * w) := by rw [hw]
        _ = (2 : ℤ) ^ (j + 3) * w := by rw [hq]; ring
    rw [hQ2]
    have hrw : 2 * (∑ i ∈ range (2 ^ (j + 1)), (b i) ^ 2)
          + (∑ l ∈ range (2 ^ (j + 1)),
              (2 * b l * (b (2 ^ (j + 1) + l) - b l) + (b (2 ^ (j + 1) + l) - b l) ^ 2))
          - (2 : ℤ) ^ (j + 1)
        = (2 * (∑ i ∈ range (2 ^ (j + 1)), (b i) ^ 2) - (2 : ℤ) ^ (j + 1))
          + (∑ l ∈ range (2 ^ (j + 1)),
              (2 * b l * (b (2 ^ (j + 1) + l) - b l) + (b (2 ^ (j + 1) + l) - b l) ^ 2)) := by
      ring
    rw [hrw]
    exact dvd_add ⟨w, e⟩ hT
  constructor
  · obtain ⟨t, ht⟩ := hQ'
    have ht' : (∑ i ∈ range (2 ^ (j + 2)), (b i) ^ 2) = 2 ^ (j + 1) + (2 : ℤ) ^ (j + 3) * t := by
      linarith [ht]
    refine ⟨1 + 2 * t, ?_, ⟨t, by ring⟩⟩
    have hb := b_eq_sum (2 ^ (j + 2))
    have hq : (2 : ℤ) ^ (j + 3) = 2 * 2 ^ (j + 2) := by
      rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
      ring
    have hq2 : (2 : ℤ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
    rw [hb, ht', hq, hq2]
    push_cast
    ring
  · exact hQ'

lemma good_all (j : ℕ) : Good j := by
  induction j with
  | zero => exact good_zero
  | succ j ih => exact good_succ j ih

/-- `δ_l = b (2^(j+1) + l) - b l` is divisible by `2^(j+2)`. -/
lemma delta_dvd (j l : ℕ) : (2 : ℤ) ^ (j + 2) ∣ b (2 ^ (j + 1) + l) - b l := by
  obtain ⟨u, hu, _⟩ := (good_all j).1
  exact b_sub_dvd j hu l

/-- The product `∏_{i<2^(j+1)} (1 + 4 b i)` is `1 + 2^(j+2)` modulo `2^(j+3)`. -/
def GoodP (j : ℕ) : Prop :=
  (2 : ℤ) ^ (j + 3) ∣ (∏ i ∈ range (2 ^ (j + 1)), (1 + 4 * b i)) - 1 - 2 ^ (j + 2)

lemma goodP_zero : GoodP 0 := by
  have h : (∏ i ∈ range (2 ^ (0 + 1)), (1 + 4 * b i)) = 5 := by
    norm_num [Finset.prod_range_succ, b_zero, b_succ]
  unfold GoodP
  rw [h]
  norm_num

lemma goodP_succ (j : ℕ) (hp : GoodP j) : GoodP (j + 1) := by
  obtain ⟨c, hc⟩ := hp
  set P : ℤ := ∏ i ∈ range (2 ^ (j + 1)), (1 + 4 * b i) with hPdef
  have hPe : P = 1 + 2 ^ (j + 2) + (2 : ℤ) ^ (j + 3) * c := by
    rw [hPdef]
    linarith [hc]
  have hprod : (∏ i ∈ range (2 ^ (j + 2)), (1 + 4 * b i))
      = P * ∏ l ∈ range (2 ^ (j + 1)), (1 + 4 * b (2 ^ (j + 1) + l)) := by
    have h2 : (2 : ℕ) ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
      ring
    rw [h2, Finset.prod_range_add, ← hPdef]
  have hcong : (2 : ℤ) ^ (j + 4)
      ∣ (∏ l ∈ range (2 ^ (j + 1)), (1 + 4 * b (2 ^ (j + 1) + l))) - P := by
    rw [hPdef]
    apply dvd_prod_sub_prod
    intro l _
    obtain ⟨w, hw⟩ := delta_dvd j l
    refine ⟨w, ?_⟩
    have h4 : (2 : ℤ) ^ (j + 4) = 4 * 2 ^ (j + 2) := by
      rw [show j + 4 = (j + 2) + 2 by omega, pow_add]
      norm_num
      ring
    have hw' : b (2 ^ (j + 1) + l) = b l + 2 ^ (j + 2) * w := by linarith [hw]
    rw [hw', h4]
    ring
  have hsq : (2 : ℤ) ^ (j + 4) ∣ (∏ i ∈ range (2 ^ (j + 2)), (1 + 4 * b i)) - P ^ 2 := by
    rw [hprod]
    have hrw : P * (∏ l ∈ range (2 ^ (j + 1)), (1 + 4 * b (2 ^ (j + 1) + l))) - P ^ 2
        = P * ((∏ l ∈ range (2 ^ (j + 1)), (1 + 4 * b (2 ^ (j + 1) + l))) - P) := by
      ring
    rw [hrw]
    exact Dvd.dvd.mul_left hcong P
  have hA : (2 : ℤ) ^ (j + 4) ∣ (1 + (2 : ℤ) ^ (j + 2)) ^ 2 - 1 - (2 : ℤ) ^ (j + 3) := by
    have e1 : (1 + (2 : ℤ) ^ (j + 2)) ^ 2 - 1 - (2 : ℤ) ^ (j + 3) = (2 : ℤ) ^ (2 * j + 4) := by
      have h1 : (2 : ℤ) ^ (j + 3) = 2 * 2 ^ (j + 2) := by rw [pow_succ]; ring
      have h2 : (2 : ℤ) ^ (2 * j + 4) = (2 : ℤ) ^ (j + 2) * 2 ^ (j + 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h1, h2]
      ring
    rw [e1]
    exact pow_dvd_pow 2 (by omega)
  have hB : (2 : ℤ) ^ (j + 4) ∣ 2 * (1 + (2 : ℤ) ^ (j + 2)) * (2 : ℤ) ^ (j + 3) * c := by
    refine ⟨(1 + (2 : ℤ) ^ (j + 2)) * c, ?_⟩
    have h1 : (2 : ℤ) ^ (j + 4) = 2 * 2 ^ (j + 3) := by
      rw [show j + 4 = (j + 3) + 1 by omega, pow_succ]
      ring
    rw [h1]
    ring
  have hC : (2 : ℤ) ^ (j + 4) ∣ (2 : ℤ) ^ (2 * j + 6) * c ^ 2 := by
    have h1 : (2 : ℤ) ^ (2 * j + 6) = (2 : ℤ) ^ (j + 4) * 2 ^ (j + 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1]
    exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
  have hP2 : (2 : ℤ) ^ (j + 4) ∣ P ^ 2 - 1 - 2 ^ (j + 3) := by
    rw [hPe]
    have key : (1 + (2 : ℤ) ^ (j + 2) + (2 : ℤ) ^ (j + 3) * c) ^ 2 - 1 - (2 : ℤ) ^ (j + 3)
        = ((1 + (2 : ℤ) ^ (j + 2)) ^ 2 - 1 - (2 : ℤ) ^ (j + 3))
          + (2 * (1 + (2 : ℤ) ^ (j + 2)) * (2 : ℤ) ^ (j + 3) * c
              + (2 : ℤ) ^ (2 * j + 6) * c ^ 2) := by
      have h2 : (2 : ℤ) ^ (2 * j + 6) = ((2 : ℤ) ^ (j + 3)) ^ 2 := by
        rw [← pow_mul]
        congr 1
        omega
      rw [h2]
      ring
    rw [key]
    exact dvd_add hA (dvd_add hB hC)
  have hfin : (2 : ℤ) ^ (j + 4)
      ∣ (∏ i ∈ range (2 ^ (j + 2)), (1 + 4 * b i)) - 1 - 2 ^ (j + 3) := by
    have hrw : (∏ i ∈ range (2 ^ (j + 2)), (1 + 4 * b i)) - 1 - 2 ^ (j + 3)
        = ((∏ i ∈ range (2 ^ (j + 2)), (1 + 4 * b i)) - P ^ 2) + (P ^ 2 - 1 - 2 ^ (j + 3)) := by
      ring
    rw [hrw]
    exact dvd_add hsq hP2
  exact hfin

lemma goodP_all (j : ℕ) : GoodP j := by
  induction j with
  | zero => exact goodP_zero
  | succ j ih => exact goodP_succ j ih

/-- The product over the shifted range is congruent to the unshifted product modulo `2^(j+3)`. -/
lemma Pi_congr (j : ℕ) :
    (2 : ℤ) ^ (j + 3)
      ∣ (∏ l ∈ range (2 ^ (j + 1)), (2 * b (2 ^ (j + 1) + l) + 2 * b l + 1))
        - (∏ i ∈ range (2 ^ (j + 1)), (1 + 4 * b i)) := by
  apply dvd_prod_sub_prod
  intro l _
  obtain ⟨w, hw⟩ := delta_dvd j l
  refine ⟨w, ?_⟩
  have h2 : (2 : ℤ) ^ (j + 3) = 2 * 2 ^ (j + 2) := by
    rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
    ring
  have hw' : b (2 ^ (j + 1) + l) = b l + 2 ^ (j + 2) * w := by linarith [hw]
  rw [hw', h2]
  ring

/-- `∏_{l<2^(j+1)} (2 b (2^(j+1)+l) + 2 b l + 1) - 1` has exact 2-adic valuation `j+2`. -/
lemma Pi_val (j : ℕ) :
    V (j + 2) ((∏ l ∈ range (2 ^ (j + 1)), (2 * b (2 ^ (j + 1) + l) + 2 * b l + 1)) - 1) := by
  obtain ⟨c, hc⟩ := goodP_all j
  obtain ⟨c', hc'⟩ := Pi_congr j
  have e1 : (∏ i ∈ range (2 ^ (j + 1)), (1 + 4 * b i)) = 1 + 2 ^ (j + 2) + (2 : ℤ) ^ (j + 3) * c := by
    linarith [hc]
  have e2 : (∏ l ∈ range (2 ^ (j + 1)), (2 * b (2 ^ (j + 1) + l) + 2 * b l + 1))
      = (∏ i ∈ range (2 ^ (j + 1)), (1 + 4 * b i)) + (2 : ℤ) ^ (j + 3) * c' := by
    linarith [hc']
  refine ⟨1 + 2 * (c + c'), ?_, ⟨c + c', by ring⟩⟩
  rw [e2, e1]
  have h2 : (2 : ℤ) ^ (j + 3) = 2 * 2 ^ (j + 2) := by
    rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
    ring
  rw [h2]
  ring

end Submission
