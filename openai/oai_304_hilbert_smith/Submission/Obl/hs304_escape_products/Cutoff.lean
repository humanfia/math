import Mathlib

namespace Submission.Obl.hs304_escape_products

variable {G : Type*} [Group G]

/-- A uniform bound on the translation differences of a real function controls
its difference across any finite word. -/
theorem cutoff_list_difference (f q : G → ℝ) (D : ℝ)
    (hdiff : ∀ x y, |f (x * y) - f y| ≤ D * q x) (L : List G) (y : G) :
    |f (L.prod * y) - f y| ≤ D * (L.map q).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    calc
      |f ((a :: L).prod * y) - f y| = |f (a * (L.prod * y)) - f y| := by
        rw [List.prod_cons, mul_assoc]
      _ ≤ |f (a * (L.prod * y)) - f (L.prod * y)| + |f (L.prod * y) - f y| :=
        abs_sub_le _ _ _
      _ ≤ D * q a + D * (L.map q).sum := add_le_add (hdiff a _) ih
      _ = D * ((a :: L).map q).sum := by simp; ring

/-- Telescoping a single translation gives linear growth of its displacement. -/
theorem cutoff_power_difference (f : G → ℝ) (z : G) (B : ℝ)
    (hdiff : ∀ y, |f (z * y) - f y| ≤ B) (m : ℕ) (y : G) :
    |f (z ^ m * y) - f y| ≤ (m : ℝ) * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      |f (z ^ (m + 1) * y) - f y| = |f (z * (z ^ m * y)) - f y| := by
        rw [pow_succ', mul_assoc]
      _ ≤ |f (z * (z ^ m * y)) - f (z ^ m * y)| + |f (z ^ m * y) - f y| :=
        abs_sub_le _ _ _
      _ ≤ B + (m : ℝ) * B := add_le_add (hdiff _) ih
      _ = ((m + 1 : ℕ) : ℝ) * B := by push_cast; ring

/-- A cutoff supported in the escape set and Lipschitz for the escape gauge
supplies the finite-product estimate, with the same constant. -/
theorem product_bound_of_cutoff (K : Set G) (q f : G → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hq : ∀ x, 0 ≤ q x)
    (hwindow : ∀ (x : G) (n : ℕ),
      (∀ i : ℕ, i ≤ n → x ^ i ∈ K) ↔ ((n : ℝ) + 1) * q x ≤ 1)
    (hf1 : f 1 = 1) (hfsupp : ∀ x ∉ K, f x = 0)
    (hdiff : ∀ x y, |f (x * y) - f y| ≤ D * q x) :
    ∀ L : List G, q L.prod ≤ D * (L.map q).sum := by
  classical
  intro L
  let z := L.prod
  let B := D * (L.map q).sum
  have hB : 0 ≤ B := mul_nonneg hD (List.sum_nonneg (fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact hq a))
  by_cases hz : q z = 0
  · simpa only [← hz] using hB
  have hzpos : 0 < q z := lt_of_le_of_ne (hq z) (Ne.symm hz)
  have hexit : ∃ m : ℕ, z ^ m ∉ K := by
    by_contra! h
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / q z)
    have hm' : 1 < (m : ℝ) * q z := (div_lt_iff₀ hzpos).1 hm
    have hw := (hwindow z m).1 (fun i _ => h i)
    nlinarith
  let e := Nat.find hexit
  have heout : z ^ e ∉ K := Nat.find_spec hexit
  have hemin : ∀ i < e, z ^ i ∈ K := by
    intro i hi
    exact not_not.mp (Nat.find_min hexit hi)
  have hone : (1 : G) ∈ K := by
    by_contra h1
    exact one_ne_zero (hf1.symm.trans (hfsupp 1 h1))
  have hepos : 0 < e := by
    by_contra! he
    have hezero : e = 0 := Nat.eq_zero_of_le_zero he
    exact heout (by simpa [hezero] using hone)
  have heq : (e : ℝ) * q z ≤ 1 := by
    have hw := (hwindow z (e - 1)).1 (fun i hi => hemin i (by omega))
    have hecast : ((e - 1 : ℕ) : ℝ) + 1 = (e : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hepos)
    rwa [hecast] at hw
  have hdisp : ∀ y, |f (z * y) - f y| ≤ B :=
    fun y => cutoff_list_difference f q D hdiff L y
  have heB : 1 ≤ (e : ℝ) * B := by
    have h := cutoff_power_difference f z B hdisp e 1
    simpa [mul_one, hfsupp _ heout, hf1] using h
  have hepos' : (0 : ℝ) < e := by exact_mod_cast hepos
  exact (mul_le_mul_iff_right₀ hepos').1 (heq.trans heB)

/-- A first-difference estimate stated using finite power windows is uniform
over all gauges with the same window characterization. The factor two accounts
for the freedom in choosing a value between successive reciprocal integers. -/
theorem cutoff_difference_of_window_decay (K : Set G) (q f : G → ℝ) (D : ℝ)
    (hK1 : (1 : G) ∈ K) (hD : 0 ≤ D) (hq : ∀ x, 0 ≤ q x)
    (hwindow : ∀ (x : G) (n : ℕ),
      (∀ i : ℕ, i ≤ n → x ^ i ∈ K) ↔ ((n : ℝ) + 1) * q x ≤ 1)
    (hdecay : ∀ (x y : G) (n : ℕ),
      (∀ i : ℕ, i ≤ n → x ^ i ∈ K) →
        ((n : ℝ) + 1) * |f (x * y) - f y| ≤ D) :
    ∀ x y, |f (x * y) - f y| ≤ (2 * D) * q x := by
  classical
  intro x y
  by_cases hqx : q x = 0
  · rw [hqx, mul_zero]
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (D / |f (x * y) - f y|)
    have hn' := (div_lt_iff₀ hpos).1 hn
    have hd := hdecay x y n ((hwindow x n).2 (by simp [hqx]))
    nlinarith
  have hqxpos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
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
  have hepos : 0 < e := by
    by_contra! he
    have hezero : e = 0 := Nat.eq_zero_of_le_zero he
    exact heout (by simpa [hezero] using hK1)
  have hepos' : (0 : ℝ) < e := by exact_mod_cast hepos
  have heone : (1 : ℝ) ≤ e := by exact_mod_cast hepos
  have hdiff : (e : ℝ) * |f (x * y) - f y| ≤ D := by
    have hd := hdecay x y (e - 1) (fun i hi => hemin i (by omega))
    have hecast : ((e - 1 : ℕ) : ℝ) + 1 = (e : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hepos)
    rwa [hecast] at hd
  have hlast : 1 < ((e : ℝ) + 1) * q x := by
    by_contra! hle
    exact heout ((hwindow x e).2 hle e le_rfl)
  have hratio : (1 : ℝ) / e ≤ 2 * q x := by
    apply (div_le_iff₀ hepos').2
    nlinarith [mul_le_mul_of_nonneg_right heone (hq x)]
  calc
    |f (x * y) - f y| ≤ D / e := (le_div_iff₀ hepos').2 (by
      simpa [mul_comm] using hdiff)
    _ = D * (1 / e) := by ring
    _ ≤ D * (2 * q x) := mul_le_mul_of_nonneg_left hratio hD
    _ = (2 * D) * q x := by ring

end Submission.Obl.hs304_escape_products
