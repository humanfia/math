import Mathlib

namespace Submission.Obl.hs304_escape_products

variable {G : Type*} [Group G]

/-- The finite-product bound and the escape-window interface imply linear escape
for powers whose intermediate values stay in a fixed small gauge ball. -/
theorem power_bound_of_product_bound (K : Set G) (q : G → ℝ) (A : ℝ)
    (hA : 1 ≤ A) (hq : ∀ x, 0 ≤ q x)
    (hwindow : ∀ (x : G) (n : ℕ),
      (∀ i : ℕ, i ≤ n → x ^ i ∈ K) ↔ ((n : ℝ) + 1) * q x ≤ 1)
    (hprod : ∀ L : List G, q L.prod ≤ A * (L.map q).sum) :
    ∀ (x : G) (n : ℕ),
      (∀ i : ℕ, i ≤ n → q (x ^ i) < 1 / (4 * A)) →
      (n : ℝ) * q x ≤ (4 * A) * q (x ^ n) := by
  classical
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hsmall : 1 / (4 * A) ≤ 1 / 2 := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A) (by norm_num)).2
    linarith
  have hmem (y : G) (hy : q y < 1 / (4 * A)) : y ∈ K := by
    have h := (hwindow y 1).2 (by norm_num; linarith [hsmall])
    simpa using h 1 le_rfl
  intro x n hn
  by_cases hqx : q x = 0
  · rw [hqx, mul_zero]
    exact mul_nonneg (by positivity) (hq _)
  have hqxpos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
  by_cases hnzero : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (hq _)
  have hnpos : 0 < n := Nat.pos_of_ne_zero hnzero
  have hexit : ∃ m : ℕ, x ^ m ∉ K := by
    by_contra! h
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / q x)
    have hm' : 1 < (m : ℝ) * q x := (div_lt_iff₀ hqxpos).1 hm
    have hw := (hwindow x m).1 (fun i _ => h i)
    nlinarith
  let e := Nat.find hexit
  have heout : x ^ e ∉ K := Nat.find_spec hexit
  have hemin : ∀ i < e, x ^ i ∈ K := by
    intro i hi
    exact not_not.mp (Nat.find_min hexit hi)
  have hne : n < e := by
    by_contra! he
    exact heout (hmem _ (hn e he))
  have hepos : 0 < e := lt_trans hnpos hne
  have heq : (e : ℝ) * q x ≤ 1 := by
    have hw := (hwindow x (e - 1)).1 (fun i hi =>
      hemin i (by omega))
    have hecast : ((e - 1 : ℕ) : ℝ) + 1 = (e : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hepos)
    rwa [hecast] at hw
  have hhalf : 1 / 2 < q (x ^ e) := by
    by_contra! h
    have hw := (hwindow (x ^ e) 1).2 (by norm_num; linarith)
    exact heout (by simpa using hw 1 le_rfl)
  let k := e / n
  let j := e % n
  have hjlt : j < n := Nat.mod_lt e hnpos
  have hdecomp : n * k + j = e := Nat.div_add_mod e n
  have hkj : (k : ℝ) * (n : ℝ) * q x ≤ 1 := by
    have hkn : k * n ≤ e := by rw [Nat.mul_comm]; omega
    have hkn' : (k : ℝ) * (n : ℝ) ≤ (e : ℝ) := by exact_mod_cast hkn
    exact le_trans (mul_le_mul_of_nonneg_right hkn' (hq x)) heq
  have hprod' : q (x ^ e) ≤ A * ((k : ℝ) * q (x ^ n) + q (x ^ j)) := by
    have h := hprod (List.replicate k (x ^ n) ++ [x ^ j])
    have hp : (List.replicate k (x ^ n) ++ [x ^ j]).prod = x ^ e := by
      simp only [List.prod_append, List.prod_replicate, List.prod_singleton]
      rw [← pow_mul, ← pow_add, hdecomp]
    simpa [hp, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul] using h
  have hrem : A * q (x ^ j) < 1 / 4 := by
    have h := (mul_lt_mul_iff_right₀ hApos).2 (hn j hjlt.le)
    have hid : A * (1 / (4 * A)) = (1 : ℝ) / 4 := by field_simp
    rw [hid] at h
    simpa [mul_comm] using h
  have hklower : 1 < (4 * A) * (k : ℝ) * q (x ^ n) := by
    nlinarith
  have hknonzero : k ≠ 0 := by
    intro hk
    simp [hk] at hklower
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hknonzero
  have hscaled : (k : ℝ) * ((n : ℝ) * q x) ≤
      (k : ℝ) * ((4 * A) * q (x ^ n)) := by
    nlinarith [hkj]
  exact (mul_le_mul_iff_right₀ hkpos).1 hscaled

end Submission.Obl.hs304_escape_products
