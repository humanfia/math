import Mathlib

open Set Function Metric

private lemma putnam_1998_b6_bad_residue (a b c : ZMod 4) :
    ∃ r : ZMod 4,
      (r^3 + a * r^2 + b * r + c ≠ 0) ∧
      (r^3 + a * r^2 + b * r + c ≠ 1) := by
  revert a b c
  decide

private lemma putnam_1998_b6_square_mod4 (x : ZMod 4) :
    x^2 = 0 ∨ x^2 = 1 := by
  revert x
  decide

private lemma putnam_1998_b6_cubic_pos {a b c n : ℤ} (hn : 0 < n)
    (ha : |a| < n) (hb : |b| < n) (hc : |c| < n) :
    0 < n^3 + a * n^2 + b * n + c := by
  have ha1 : |a| ≤ n - 1 := by omega
  have hb1 : |b| ≤ n - 1 := by omega
  have hc1 : |c| ≤ n - 1 := by omega
  have ha_low : -(n - 1) ≤ a := by
    have h := neg_abs_le a
    linarith
  have hb_low : -(n - 1) ≤ b := by
    have h := neg_abs_le b
    linarith
  have hc_low : -(n - 1) ≤ c := by
    have h := neg_abs_le c
    linarith
  have hn_nonneg : 0 ≤ n := le_of_lt hn
  have hn2_nonneg : 0 ≤ n^2 := sq_nonneg n
  have ha_term : -(n - 1) * n^2 ≤ a * n^2 :=
    mul_le_mul_of_nonneg_right ha_low hn2_nonneg
  have hb_term : -(n - 1) * n ≤ b * n :=
    mul_le_mul_of_nonneg_right hb_low hn_nonneg
  have hbase : 0 < n^3 + (-(n - 1)) * n^2 + (-(n - 1)) * n + (-(n - 1)) := by
    nlinarith [hn]
  nlinarith

/--
Prove that, for any integers $a, b, c$, there exists a positive integer $n$ such that $\sqrt{n^3+an^2+bn+c}$ is not an integer.
-/
theorem putnam_1998_b6
: ∀ a b c : ℤ, ∃ n : ℤ, n > 0 ∧ ¬(∃ k : ℤ, k = Real.sqrt (n^3 + a * n^2 + b * n + c)) :=
by
  intro a b c
  rcases putnam_1998_b6_bad_residue (a : ZMod 4) (b : ZMod 4) (c : ZMod 4) with
    ⟨r, hr0, hr1⟩
  let M : ℤ := |a| + |b| + |c| + 1
  let n : ℤ := (r.val : ℤ) + 4 * M
  have ha_nonneg : 0 ≤ |a| := abs_nonneg a
  have hb_nonneg : 0 ≤ |b| := abs_nonneg b
  have hc_nonneg : 0 ≤ |c| := abs_nonneg c
  have hr_nonneg : 0 ≤ (r.val : ℤ) := by exact_mod_cast Nat.zero_le r.val
  have hnpos : 0 < n := by
    dsimp [n, M]
    omega
  have ha_lt_n : |a| < n := by
    dsimp [n, M]
    omega
  have hb_lt_n : |b| < n := by
    dsimp [n, M]
    omega
  have hc_lt_n : |c| < n := by
    dsimp [n, M]
    omega
  refine ⟨n, hnpos, ?_⟩
  intro hk
  rcases hk with ⟨k, hk⟩
  let f : ℤ := n^3 + a * n^2 + b * n + c
  have hfpos : 0 < f := by
    dsimp [f]
    exact putnam_1998_b6_cubic_pos hnpos ha_lt_n hb_lt_n hc_lt_n
  have hpoly_cast :
      ((n : ℝ)^3 + (a : ℝ) * (n : ℝ)^2 + (b : ℝ) * (n : ℝ) + (c : ℝ)) =
        (f : ℝ) := by
    dsimp [f]
    norm_num
  have hk_sq_real : (k : ℝ)^2 = (f : ℝ) := by
    calc
      (k : ℝ)^2 =
          (Real.sqrt ((n : ℝ)^3 + (a : ℝ) * (n : ℝ)^2 + (b : ℝ) * (n : ℝ) +
            (c : ℝ)))^2 := by
        rw [hk]
      _ = (Real.sqrt (f : ℝ))^2 := by rw [hpoly_cast]
      _ = (f : ℝ) := Real.sq_sqrt (by exact_mod_cast (le_of_lt hfpos))
  have hk_sq_int : k^2 = f := by
    apply Int.cast_injective (α := ℝ)
    calc
      ((k^2 : ℤ) : ℝ) = (k : ℝ)^2 := by norm_num [pow_two]
      _ = (f : ℝ) := hk_sq_real
  have hnmod : ((n : ℤ) : ZMod 4) = r := by
    have hval : ((r.val : ℤ) : ZMod 4) = r := by
      exact_mod_cast (ZMod.natCast_zmod_val r)
    have h4 : ((4 : ℤ) : ZMod 4) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨1, by norm_num⟩
    calc
      ((n : ℤ) : ZMod 4) = ((r.val : ℤ) + 4 * M : ℤ) := by rfl
      _ = ((r.val : ℤ) : ZMod 4) + ((4 : ℤ) : ZMod 4) * (M : ZMod 4) := by
        norm_num
      _ = r := by rw [h4, zero_mul, add_zero, hval]
  have hfmod :
      (f : ZMod 4) =
        r^3 + (a : ZMod 4) * r^2 + (b : ZMod 4) * r + (c : ZMod 4) := by
    dsimp [f]
    calc
      ((n^3 + a * n^2 + b * n + c : ℤ) : ZMod 4) =
          (n : ZMod 4)^3 + (a : ZMod 4) * (n : ZMod 4)^2 +
            (b : ZMod 4) * (n : ZMod 4) + (c : ZMod 4) := by
        norm_num
      _ = r^3 + (a : ZMod 4) * r^2 + (b : ZMod 4) * r + (c : ZMod 4) := by
        rw [hnmod]
  have hsquare_mod : (f : ZMod 4) = (k : ZMod 4)^2 := by
    rw [← hk_sq_int]
    norm_num [pow_two]
  rcases putnam_1998_b6_square_mod4 (k : ZMod 4) with h0 | h1
  · rw [← hsquare_mod, hfmod] at h0
    exact hr0 h0
  · rw [← hsquare_mod, hfmod] at h1
    exact hr1 h1
