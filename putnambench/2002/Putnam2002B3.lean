import Mathlib

open Nat Set Topology Filter

private lemma putnam_2002_b3_nat
    (k : ℕ) (hk : 2 ≤ k) :
    1 / (2 * (k : ℝ) * Real.exp 1) <
        1 / Real.exp 1 - (1 - 1 / (k : ℝ)) ^ k ∧
      1 / Real.exp 1 - (1 - 1 / (k : ℝ)) ^ k <
        1 / ((k : ℝ) * Real.exp 1) := by
  let K : ℝ := k
  let b : ℝ := 1 - 1 / K
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hkRne : (k : ℝ) ≠ 0 := by
    exact_mod_cast hkpos.ne'
  have hK2 : (2 : ℝ) ≤ K := by
    simpa [K] using (show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
  have hKpos : 0 < K := by nlinarith
  have hKm1pos : 0 < K - 1 := by nlinarith
  have hdenpos : 0 < 2 * K - 1 := by nlinarith
  have hbpos : 0 < b := by
    unfold b
    field_simp [hKpos.ne']
    nlinarith
  have hhpos : 0 < 1 - 1 / (2 * K) := by
    field_simp [hKpos.ne']
    nlinarith
  have hlogb :
      Real.log b = -Real.log (1 + 1 / (K - 1)) := by
    have hbeq : b = (1 + 1 / (K - 1))⁻¹ := by
      unfold b
      field_simp [hKpos.ne', hKm1pos.ne']
      ring
    rw [hbeq, Real.log_inv]
  have hloghalf :
      Real.log (1 - 1 / (2 * K)) =
        -Real.log ((2 * K) / (2 * K - 1)) := by
    have hheq : 1 - 1 / (2 * K) = ((2 * K) / (2 * K - 1))⁻¹ := by
      field_simp [hKpos.ne', hdenpos.ne']
    rw [hheq, Real.log_inv]
  have hlog_one_add_upper :
      (K - 1) * Real.log (1 + 1 / (K - 1)) < 1 := by
    have hxpos : 0 < 1 + 1 / (K - 1) := by positivity
    have hxne : 1 + 1 / (K - 1) ≠ 1 := by
      intro hx
      apply one_div_ne_zero hKm1pos.ne'
      linarith
    have hlog := Real.log_lt_sub_one_of_pos hxpos hxne
    have hlog' : Real.log (1 + 1 / (K - 1)) < 1 / (K - 1) := by
      linarith
    calc
      (K - 1) * Real.log (1 + 1 / (K - 1))
          < (K - 1) * (1 / (K - 1)) :=
            mul_lt_mul_of_pos_left hlog' hKm1pos
      _ = 1 := by field_simp [hKm1pos.ne']
  have hlog_one_add_lower :
      2 / (2 * K - 1) < Real.log (1 + 1 / (K - 1)) := by
    have h := Real.lt_log_one_add_of_pos (one_div_pos.mpr hKm1pos)
    convert h using 1
    field_simp [hKm1pos.ne']
    ring
  have hlog_ratio_upper :
      Real.log ((2 * K) / (2 * K - 1)) < 1 / (2 * K - 1) := by
    have hxpos : 0 < (2 * K) / (2 * K - 1) := by positivity
    have hxne : (2 * K) / (2 * K - 1) ≠ 1 := by
      intro hx
      have hx' := congrArg (fun x : ℝ => x * (2 * K - 1)) hx
      field_simp [hdenpos.ne'] at hx'
      nlinarith
    have hlog := Real.log_lt_sub_one_of_pos hxpos hxne
    convert hlog using 1
    field_simp [hdenpos.ne']
    ring
  have hlogprod_gt :
      Real.log b < 1 + K * Real.log b := by
    rw [hlogb]
    nlinarith [hlog_one_add_upper]
  have hKu_lower :
      2 * K / (2 * K - 1) <
        K * Real.log (1 + 1 / (K - 1)) := by
    calc
      2 * K / (2 * K - 1) = K * (2 / (2 * K - 1)) := by ring
      _ < K * Real.log (1 + 1 / (K - 1)) :=
        mul_lt_mul_of_pos_left hlog_one_add_lower hKpos
  have h1v_upper :
      1 + Real.log ((2 * K) / (2 * K - 1)) <
        2 * K / (2 * K - 1) := by
    calc
      1 + Real.log ((2 * K) / (2 * K - 1))
          < 1 + 1 / (2 * K - 1) :=
            by linarith
      _ = 2 * K / (2 * K - 1) := by
        field_simp [hdenpos.ne']
        ring
  have hlogprod_lt :
      1 + K * Real.log b < Real.log (1 - 1 / (2 * K)) := by
    rw [hlogb, hloghalf]
    nlinarith [hKu_lower, h1v_upper]
  have hprod_eq :
      Real.exp (1 + K * Real.log b) = Real.exp 1 * b ^ k := by
    unfold K
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hbpos]
  have hprod_gt_b : b < Real.exp 1 * b ^ k := by
    calc
      b = Real.exp (Real.log b) := (Real.exp_log hbpos).symm
      _ < Real.exp (1 + K * Real.log b) :=
        Real.exp_strictMono hlogprod_gt
      _ = Real.exp 1 * b ^ k := hprod_eq
  have hprod_lt_half : Real.exp 1 * b ^ k < 1 - 1 / (2 * K) := by
    calc
      Real.exp 1 * b ^ k = Real.exp (1 + K * Real.log b) := hprod_eq.symm
      _ < Real.exp (Real.log (1 - 1 / (2 * K))) :=
        Real.exp_strictMono hlogprod_lt
      _ = 1 - 1 / (2 * K) := Real.exp_log hhpos
  have hleft_scaled : 1 / (2 * K) < 1 - Real.exp 1 * b ^ k := by
    linarith
  have hright_scaled : 1 - Real.exp 1 * b ^ k < 1 / K := by
    unfold b at hprod_gt_b
    linarith
  have hEpos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · have hdiv := div_lt_div_of_pos_right hleft_scaled hEpos
    convert hdiv using 1
    · unfold K
      field_simp [hEpos.ne']
    · field_simp [hEpos.ne']
      unfold b K
      field_simp [hkRne]
  · have hdiv := div_lt_div_of_pos_right hright_scaled hEpos
    convert hdiv using 1
    · field_simp [hEpos.ne']
      unfold b K
      field_simp [hkRne]
    · unfold K
      field_simp [hEpos.ne']

/--
Show that, for all integers $n > 1$,
\[
\frac{1}{2ne} < \frac{1}{e} - \left( 1 - \frac{1}{n} \right)^n
< \frac{1}{ne}.
\]
-/
theorem putnam_2002_b3
(e : ℝ)
(he : e = Real.exp 1)
(f : ℤ → ℝ)
(hf : f = fun n : ℤ => 1/e - (1 - 1/n)^n)
: ∀ n : ℤ, n > 1 → 1/(2*n*e) < f n ∧ f n < 1/(n*e) :=
by
  subst f
  subst e
  intro n hn
  have hn_nonneg : 0 ≤ n := by omega
  let k : ℕ := n.toNat
  have hk_int : (k : ℤ) = n := by
    simpa [k] using Int.toNat_of_nonneg hn_nonneg
  have hk_two : 2 ≤ k := by
    omega
  have h := putnam_2002_b3_nat k hk_two
  have hn_real : (n : ℝ) = (k : ℝ) := by
    exact_mod_cast hk_int.symm
  simpa [hn_real, ← hk_int, zpow_natCast] using h
