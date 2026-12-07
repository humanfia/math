import Mathlib

set_option maxRecDepth 100000

open Topology Filter Nat Function Polynomial

private lemma putnam_1992_b4_iteratedDeriv_inv_sub (n : ℕ) (a : ℝ) :
    iteratedDeriv n (fun x : ℝ => (x - a)⁻¹) =
      fun x : ℝ => (-1 : ℝ) ^ n * n.factorial * (x - a) ^ (-1 - (n : ℤ) : ℤ) := by
  rw [iteratedDeriv_eq_iterate]
  simpa using (iter_deriv_inv_linear_sub (𝕜 := ℝ) n 1 a)

private lemma putnam_1992_b4_iteratedDeriv_inv_add (n : ℕ) (a : ℝ) :
    iteratedDeriv n (fun x : ℝ => (x + a)⁻¹) =
      fun x : ℝ => (-1 : ℝ) ^ n * n.factorial * (x + a) ^ (-1 - (n : ℤ) : ℤ) := by
  rw [iteratedDeriv_eq_iterate]
  simpa [sub_eq_add_neg] using (iter_deriv_inv_linear (𝕜 := ℝ) n 1 a)

private lemma polynomial_cross_eq_of_ratfun_eq_on
    {P Q R S : Polynomial ℝ} (hQ : Q ≠ 0) (hS : S ≠ 0)
    (h : ∀ x : ℝ, Q.eval x ≠ 0 → S.eval x ≠ 0 →
      P.eval x / Q.eval x = R.eval x / S.eval x) :
    P * S = R * Q := by
  classical
  let bad : Set ℝ := {x | Q.eval x = 0} ∪ {x | S.eval x = 0}
  have hbad_fin : bad.Finite := by
    have hQfin : ({x : ℝ | Q.eval x = 0}).Finite := by
      simpa [Polynomial.IsRoot.def] using (Polynomial.finite_setOf_isRoot (R := ℝ) hQ)
    have hSfin : ({x : ℝ | S.eval x = 0}).Finite := by
      simpa [Polynomial.IsRoot.def] using (Polynomial.finite_setOf_isRoot (R := ℝ) hS)
    exact hQfin.union hSfin
  have hgood_inf : badᶜ.Infinite := hbad_fin.infinite_compl
  have hroot : Set.Infinite {x : ℝ | (P * S - R * Q).IsRoot x} := by
    refine hgood_inf.mono ?_
    intro x hx
    simp only [bad, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or] at hx
    rcases hx with ⟨hQx, hSx⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul]
    have hxeq := h x hQx hSx
    field_simp [hQx, hSx] at hxeq
    change P.eval x * S.eval x - R.eval x * Q.eval x = 0
    rw [sub_eq_zero, mul_comm (R.eval x) (Q.eval x)]
    exact hxeq
  have hzero : P * S - R * Q = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ hroot
  exact sub_eq_zero.mp hzero

private lemma polynomial_dvd_left_of_cross_eq_of_isCoprime
    {P Q R S : Polynomial ℝ} (hcop : IsCoprime P Q) (hcross : P * S = R * Q) :
    P ∣ R := by
  exact hcop.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right P S)

private lemma polynomial_dvd_left_of_ratfun_eq_on_den
    {P Q R S : Polynomial ℝ} (hQ : Q ≠ 0) (hP : P ≠ 0) (hcop : IsCoprime P Q)
    (h : ∀ x : ℝ, Q.eval x ≠ 0 → P.eval x / Q.eval x = R.eval x / S.eval x) :
    P ∣ R := by
  by_cases hS : S = 0
  · have hQfin : ({x : ℝ | Q.eval x = 0}).Finite := by
      simpa [Polynomial.IsRoot.def] using (Polynomial.finite_setOf_isRoot (R := ℝ) hQ)
    have hgood : ({x : ℝ | Q.eval x = 0}ᶜ).Infinite := hQfin.infinite_compl
    have hroot : Set.Infinite {x : ℝ | P.IsRoot x} := by
      refine hgood.mono ?_
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hx
      simp only [Polynomial.IsRoot.def]
      have hxeq := h x hx
      rw [hS, Polynomial.eval_zero, div_zero] at hxeq
      field_simp [hx] at hxeq
      simpa using hxeq
    exact False.elim (hP (Polynomial.eq_zero_of_infinite_isRoot P hroot))
  · exact polynomial_dvd_left_of_cross_eq_of_isCoprime hcop
      (polynomial_cross_eq_of_ratfun_eq_on hQ hS (fun x hQx _hSx => h x hQx))

private lemma polynomial_isCoprime_X_sub_C_of_eval_ne_zero
    {p : Polynomial ℝ} {a : ℝ} (h : p.eval a ≠ 0) :
    IsCoprime p (X - C a) := by
  let q := p /ₘ (X - C a)
  refine ⟨C (p.eval a)⁻¹, -C (p.eval a)⁻¹ * q, ?_⟩
  have hdiv : C (p.eval a) + (X - C a) * q = p := by
    have h := Polynomial.modByMonic_add_div p (X - C a)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
    exact h
  calc
    C (p.eval a)⁻¹ * p + (-C (p.eval a)⁻¹ * q) * (X - C a)
        = C (p.eval a)⁻¹ * (C (p.eval a) + (X - C a) * q) +
            (-C (p.eval a)⁻¹ * q) * (X - C a) := by rw [hdiv]
    _ = C (p.eval a)⁻¹ * C (p.eval a) := by ring
    _ = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ h, Polynomial.C_1]

private lemma polynomial_isCoprime_X_sub_C_pow_of_eval_ne_zero
    {p : Polynomial ℝ} {a : ℝ} (n : ℕ) (h : p.eval a ≠ 0) :
    IsCoprime p ((X - C a) ^ n) :=
  (polynomial_isCoprime_X_sub_C_of_eval_ne_zero h).pow_right

private abbrev putnam_1992_b4_n : ℕ := 1992
private abbrev putnam_1992_b4_m : ℕ := 1993

private noncomputable def putnam_1992_b4_t0 : Polynomial ℝ :=
  Polynomial.expand ℝ 2 ((X + C (-1 : ℝ)) ^ putnam_1992_b4_m)

private noncomputable def putnam_1992_b4_tp : Polynomial ℝ :=
  X ^ putnam_1992_b4_m * (X + C (1 : ℝ)) ^ putnam_1992_b4_m

private noncomputable def putnam_1992_b4_tm : Polynomial ℝ :=
  X ^ putnam_1992_b4_m * (X + C (-1 : ℝ)) ^ putnam_1992_b4_m

private noncomputable def putnam_1992_b4_den : Polynomial ℝ :=
  X ^ putnam_1992_b4_m * (X - C (1 : ℝ)) ^ putnam_1992_b4_m *
    (X + C (1 : ℝ)) ^ putnam_1992_b4_m

private noncomputable def putnam_1992_b4_num (a b c : ℝ) : Polynomial ℝ :=
  C ((putnam_1992_b4_n.factorial : ℕ) : ℝ) *
    (C a * putnam_1992_b4_t0 + C b * putnam_1992_b4_tp + C c * putnam_1992_b4_tm)

private lemma putnam_1992_b4_choose_1993_1991_real :
    (((1993 : ℕ).choose 1991 : ℕ) : ℝ) = (1993 : ℝ) * 996 := by
  have hnat : (1993 : ℕ).choose 1991 = 1985028 := by
    have hsym : (1993 : ℕ).choose 1991 = (1993 : ℕ).choose 2 := by
      rw [← Nat.choose_symm (n := 1993) (k := 1991) (by norm_num)]
    rw [hsym, Nat.choose_two_right]
  rw [hnat]
  norm_num

private lemma putnam_1992_b4_t0_coeff_3986 :
    putnam_1992_b4_t0.coeff 3986 = 1 := by
  unfold putnam_1992_b4_t0 putnam_1992_b4_m
  rw [Polynomial.coeff_expand (R := ℝ) (p := 2) (by norm_num)]
  norm_num only [Nat.reduceDvd, ↓reduceIte, Nat.reduceDiv]
  rw [Polynomial.coeff_X_add_C_pow]
  norm_num

private lemma putnam_1992_b4_t0_coeff_3985 :
    putnam_1992_b4_t0.coeff 3985 = 0 := by
  unfold putnam_1992_b4_t0 putnam_1992_b4_m
  rw [Polynomial.coeff_expand (R := ℝ) (p := 2) (by norm_num)]
  norm_num

private lemma putnam_1992_b4_t0_coeff_3984 :
    putnam_1992_b4_t0.coeff 3984 = -1993 := by
  unfold putnam_1992_b4_t0 putnam_1992_b4_m
  rw [Polynomial.coeff_expand (R := ℝ) (p := 2) (by norm_num)]
  norm_num only [Nat.reduceDvd, ↓reduceIte, Nat.reduceDiv]
  rw [Polynomial.coeff_X_add_C_pow]
  norm_num only [show 1993 - 1992 = 1 by norm_num, pow_one, Nat.cast_id]
  norm_num

private lemma putnam_1992_b4_tp_coeff_3986 :
    putnam_1992_b4_tp.coeff 3986 = 1 := by
  unfold putnam_1992_b4_tp putnam_1992_b4_m
  rw [show 3986 = 1993 + 1993 by norm_num, Polynomial.coeff_X_pow_mul]
  rw [Polynomial.coeff_X_add_C_pow]
  norm_num

private lemma putnam_1992_b4_tp_coeff_3985 :
    putnam_1992_b4_tp.coeff 3985 = 1993 := by
  unfold putnam_1992_b4_tp putnam_1992_b4_m
  rw [show 3985 = 1992 + 1993 by norm_num, Polynomial.coeff_X_pow_mul]
  rw [Polynomial.coeff_X_add_C_pow]
  norm_num

private lemma putnam_1992_b4_tp_coeff_3984 :
    putnam_1992_b4_tp.coeff 3984 = (1993 : ℝ) * 996 := by
  unfold putnam_1992_b4_tp putnam_1992_b4_m
  rw [show 3984 = 1991 + 1993 by norm_num, Polynomial.coeff_X_pow_mul]
  rw [Polynomial.coeff_X_add_C_pow]
  norm_num only [show 1993 - 1991 = 2 by norm_num, one_pow, one_mul, Nat.cast_id]
  rw [putnam_1992_b4_choose_1993_1991_real]
  norm_num

private lemma putnam_1992_b4_tm_coeff_3986 :
    putnam_1992_b4_tm.coeff 3986 = 1 := by
  unfold putnam_1992_b4_tm putnam_1992_b4_m
  rw [show 3986 = 1993 + 1993 by norm_num, Polynomial.coeff_X_pow_mul]
  rw [Polynomial.coeff_X_add_C_pow]
  norm_num

private lemma putnam_1992_b4_tm_coeff_3985 :
    putnam_1992_b4_tm.coeff 3985 = -1993 := by
  unfold putnam_1992_b4_tm putnam_1992_b4_m
  rw [show 3985 = 1992 + 1993 by norm_num, Polynomial.coeff_X_pow_mul]
  rw [Polynomial.coeff_X_add_C_pow]
  norm_num

private lemma putnam_1992_b4_tm_coeff_3984 :
    putnam_1992_b4_tm.coeff 3984 = (1993 : ℝ) * 996 := by
  unfold putnam_1992_b4_tm putnam_1992_b4_m
  rw [show 3984 = 1991 + 1993 by norm_num, Polynomial.coeff_X_pow_mul]
  rw [Polynomial.coeff_X_add_C_pow]
  norm_num only [show 1993 - 1991 = 2 by norm_num, pow_two, neg_mul, one_mul, Nat.cast_id]
  rw [putnam_1992_b4_choose_1993_1991_real]
  norm_num

private lemma putnam_1992_b4_factorial_ne_zero :
    (((putnam_1992_b4_n.factorial : ℕ) : ℝ) ≠ 0) := by
  norm_num [putnam_1992_b4_n]

private lemma putnam_1992_b4_num_coeff_3986 (a b c : ℝ) :
    (putnam_1992_b4_num a b c).coeff 3986 =
      ((putnam_1992_b4_n.factorial : ℕ) : ℝ) * (a + b + c) := by
  unfold putnam_1992_b4_num
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    putnam_1992_b4_t0_coeff_3986, putnam_1992_b4_tp_coeff_3986,
    putnam_1992_b4_tm_coeff_3986]
  ring

private lemma putnam_1992_b4_num_coeff_3985 (a b c : ℝ) :
    (putnam_1992_b4_num a b c).coeff 3985 =
      ((putnam_1992_b4_n.factorial : ℕ) : ℝ) * ((1993 : ℝ) * (b - c)) := by
  unfold putnam_1992_b4_num
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    putnam_1992_b4_t0_coeff_3985, putnam_1992_b4_tp_coeff_3985,
    putnam_1992_b4_tm_coeff_3985]
  ring

private lemma putnam_1992_b4_num_coeff_3984 (a b c : ℝ) :
    (putnam_1992_b4_num a b c).coeff 3984 =
      ((putnam_1992_b4_n.factorial : ℕ) : ℝ) *
        (-(1993 : ℝ) * a + ((1993 : ℝ) * 996) * b + ((1993 : ℝ) * 996) * c) := by
  unfold putnam_1992_b4_num
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    putnam_1992_b4_t0_coeff_3984, putnam_1992_b4_tp_coeff_3984,
    putnam_1992_b4_tm_coeff_3984]
  ring

private lemma putnam_1992_b4_num_natDegree_ge_3984 {a b c : ℝ} (hb : b ≠ 0) :
    3984 ≤ (putnam_1992_b4_num a b c).natDegree := by
  by_cases htop : a + b + c = 0
  · by_cases hmid : b - c = 0
    · have hc : c = b := by linarith
      have ha : a = -2 * b := by linarith
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [putnam_1992_b4_num_coeff_3984, ha, hc]
      apply mul_ne_zero putnam_1992_b4_factorial_ne_zero
      ring_nf
      exact mul_ne_zero hb (by norm_num)
    · refine (show 3985 ≤ (putnam_1992_b4_num a b c).natDegree from
        Polynomial.le_natDegree_of_ne_zero ?_).trans' (by norm_num)
      rw [putnam_1992_b4_num_coeff_3985]
      exact mul_ne_zero putnam_1992_b4_factorial_ne_zero (mul_ne_zero (by norm_num) hmid)
  · refine (show 3986 ≤ (putnam_1992_b4_num a b c).natDegree from
      Polynomial.le_natDegree_of_ne_zero ?_).trans' (by norm_num)
    rw [putnam_1992_b4_num_coeff_3986]
    exact mul_ne_zero putnam_1992_b4_factorial_ne_zero htop

private lemma putnam_1992_b4_eval_ne_zero_of_isCoprime
    {p : Polynomial ℝ} {x : ℝ} (hx : x ^ 3 - x = 0)
    (hcop : IsCoprime p (X ^ 3 - X)) : p.eval x ≠ 0 := by
  rintro hpx
  rcases hcop with ⟨u, v, huv⟩
  have h := congr_arg (fun q : Polynomial ℝ => q.eval x) huv
  have hden : (X ^ 3 - X : Polynomial ℝ).eval x = 0 := by
    simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] using hx
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at h
  rw [hpx, hden] at h
  norm_num at h

private lemma putnam_1992_b4_pfrac_iteratedDeriv_away
    (a b c x : ℝ) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hxm : x + 1 ≠ 0) :
    iteratedDeriv putnam_1992_b4_n
        (fun y : ℝ => a * y⁻¹ + b * (y - 1)⁻¹ + c * (y + 1)⁻¹) x =
      ((putnam_1992_b4_n.factorial : ℕ) : ℝ) *
        (a * x ^ (-1993 : ℤ) + b * (x - 1) ^ (-1993 : ℤ) +
          c * (x + 1) ^ (-1993 : ℤ)) := by
  have h0 : ContDiffAt ℝ (putnam_1992_b4_n : ℕ) (fun y : ℝ => y⁻¹) x := by
    fun_prop (disch := assumption)
  have h1 : ContDiffAt ℝ (putnam_1992_b4_n : ℕ) (fun y : ℝ => (y - 1)⁻¹) x := by
    fun_prop (disch := assumption)
  have hm : ContDiffAt ℝ (putnam_1992_b4_n : ℕ) (fun y : ℝ => (y + 1)⁻¹) x := by
    fun_prop (disch := assumption)
  have h0d :
      iteratedDeriv putnam_1992_b4_n (fun y : ℝ => y⁻¹) x =
        ((putnam_1992_b4_n.factorial : ℕ) : ℝ) * x ^ (-1993 : ℤ) := by
    have h := congrFun (putnam_1992_b4_iteratedDeriv_inv_add putnam_1992_b4_n 0) x
    rw [show (-1 : ℝ) ^ putnam_1992_b4_n = 1 by norm_num [putnam_1992_b4_n],
      show ((-1 : ℤ) - ↑(putnam_1992_b4_n : ℕ) : ℤ) = -1993 by
        norm_num [putnam_1992_b4_n]] at h
    simpa only [one_mul, add_zero] using h
  have h1d :
      iteratedDeriv putnam_1992_b4_n (fun y : ℝ => (y - 1)⁻¹) x =
        ((putnam_1992_b4_n.factorial : ℕ) : ℝ) * (x - 1) ^ (-1993 : ℤ) := by
    have h := congrFun (putnam_1992_b4_iteratedDeriv_inv_sub putnam_1992_b4_n 1) x
    rw [show (-1 : ℝ) ^ putnam_1992_b4_n = 1 by norm_num [putnam_1992_b4_n],
      show ((-1 : ℤ) - ↑(putnam_1992_b4_n : ℕ) : ℤ) = -1993 by
        norm_num [putnam_1992_b4_n]] at h
    simpa only [one_mul] using h
  have hmd :
      iteratedDeriv putnam_1992_b4_n (fun y : ℝ => (y + 1)⁻¹) x =
        ((putnam_1992_b4_n.factorial : ℕ) : ℝ) * (x + 1) ^ (-1993 : ℤ) := by
    have h := congrFun (putnam_1992_b4_iteratedDeriv_inv_add putnam_1992_b4_n 1) x
    rw [show (-1 : ℝ) ^ putnam_1992_b4_n = 1 by norm_num [putnam_1992_b4_n],
      show ((-1 : ℤ) - ↑(putnam_1992_b4_n : ℕ) : ℤ) = -1993 by
        norm_num [putnam_1992_b4_n]] at h
    simpa only [one_mul] using h
  change iteratedDeriv putnam_1992_b4_n
      (((fun y : ℝ => a * y⁻¹) + (fun y : ℝ => b * (y - 1)⁻¹)) +
        (fun y : ℝ => c * (y + 1)⁻¹)) x = _
  rw [iteratedDeriv_add]
  · rw [iteratedDeriv_add]
    · rw [iteratedDeriv_const_mul _ h0, iteratedDeriv_const_mul _ h1,
        iteratedDeriv_const_mul _ hm]
      rw [h0d, h1d, hmd]
      ring
    · exact ContDiffAt.const_smul a h0
    · exact ContDiffAt.const_smul b h1
  · exact (ContDiffAt.const_smul a h0).add (ContDiffAt.const_smul b h1)
  · exact ContDiffAt.const_smul c hm

private lemma putnam_1992_b4_pfrac_iteratedDeriv_away_nat
    (N : ℕ) (a b c x : ℝ) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hxm : x + 1 ≠ 0) :
    iteratedDeriv N
        (fun y : ℝ => a * y⁻¹ + b * (y - 1)⁻¹ + c * (y + 1)⁻¹) x =
      (-1 : ℝ) ^ N * ((N.factorial : ℕ) : ℝ) *
        (a * x ^ ((-1 : ℤ) - (N : ℤ)) +
          b * (x - 1) ^ ((-1 : ℤ) - (N : ℤ)) +
          c * (x + 1) ^ ((-1 : ℤ) - (N : ℤ))) := by
  have h0 : ContDiffAt ℝ (N : ℕ) (fun y : ℝ => y⁻¹) x := by
    fun_prop (disch := assumption)
  have h1 : ContDiffAt ℝ (N : ℕ) (fun y : ℝ => (y - 1)⁻¹) x := by
    fun_prop (disch := assumption)
  have hm : ContDiffAt ℝ (N : ℕ) (fun y : ℝ => (y + 1)⁻¹) x := by
    fun_prop (disch := assumption)
  have h0d :
      iteratedDeriv N (fun y : ℝ => y⁻¹) x =
        (-1 : ℝ) ^ N * ((N.factorial : ℕ) : ℝ) *
          x ^ ((-1 : ℤ) - (N : ℤ)) := by
    have h := congrFun (putnam_1992_b4_iteratedDeriv_inv_add N 0) x
    simpa only [add_zero] using h
  have h1d :
      iteratedDeriv N (fun y : ℝ => (y - 1)⁻¹) x =
        (-1 : ℝ) ^ N * ((N.factorial : ℕ) : ℝ) *
          (x - 1) ^ ((-1 : ℤ) - (N : ℤ)) := by
    exact congrFun (putnam_1992_b4_iteratedDeriv_inv_sub N 1) x
  have hmd :
      iteratedDeriv N (fun y : ℝ => (y + 1)⁻¹) x =
        (-1 : ℝ) ^ N * ((N.factorial : ℕ) : ℝ) *
          (x + 1) ^ ((-1 : ℤ) - (N : ℤ)) := by
    exact congrFun (putnam_1992_b4_iteratedDeriv_inv_add N 1) x
  change iteratedDeriv N
      (((fun y : ℝ => a * y⁻¹) + (fun y : ℝ => b * (y - 1)⁻¹)) +
        (fun y : ℝ => c * (y + 1)⁻¹)) x = _
  rw [iteratedDeriv_add]
  · rw [iteratedDeriv_add]
    · rw [iteratedDeriv_const_mul _ h0, iteratedDeriv_const_mul _ h1,
        iteratedDeriv_const_mul _ hm]
      rw [h0d, h1d, hmd]
      ring
    · exact ContDiffAt.const_smul a h0
    · exact ContDiffAt.const_smul b h1
  · exact (ContDiffAt.const_smul a h0).add (ContDiffAt.const_smul b h1)
  · exact ContDiffAt.const_smul c hm

private lemma putnam_1992_b4_t0_eval (x : ℝ) :
    putnam_1992_b4_t0.eval x = (x ^ 2 - 1) ^ putnam_1992_b4_m := by
  unfold putnam_1992_b4_t0
  simp [Polynomial.expand_eq_comp_X_pow]
  congr 1

private lemma putnam_1992_b4_t0_eval_prod (x : ℝ) :
    putnam_1992_b4_t0.eval x = (x - 1) ^ putnam_1992_b4_m * (x + 1) ^ putnam_1992_b4_m := by
  rw [putnam_1992_b4_t0_eval]
  have hbase : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  rw [hbase, mul_pow]

private lemma putnam_1992_b4_tp_eval (x : ℝ) :
    putnam_1992_b4_tp.eval x = x ^ putnam_1992_b4_m * (x + 1) ^ putnam_1992_b4_m := by
  unfold putnam_1992_b4_tp
  simp

private lemma putnam_1992_b4_tm_eval (x : ℝ) :
    putnam_1992_b4_tm.eval x = x ^ putnam_1992_b4_m * (x - 1) ^ putnam_1992_b4_m := by
  unfold putnam_1992_b4_tm
  simp [sub_eq_add_neg]

private lemma putnam_1992_b4_den_eval (x : ℝ) :
    putnam_1992_b4_den.eval x =
      x ^ putnam_1992_b4_m * (x - 1) ^ putnam_1992_b4_m *
        (x + 1) ^ putnam_1992_b4_m := by
  unfold putnam_1992_b4_den
  simp [sub_eq_add_neg]

private lemma putnam_1992_b4_num_eval_zero (a b c : ℝ) :
    (putnam_1992_b4_num a b c).eval 0 =
      -((putnam_1992_b4_n.factorial : ℕ) : ℝ) * a := by
  unfold putnam_1992_b4_num
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_C, putnam_1992_b4_t0_eval_prod,
    putnam_1992_b4_tp_eval, putnam_1992_b4_tm_eval]
  norm_num [putnam_1992_b4_m]

set_option exponentiation.threshold 2000 in
private lemma putnam_1992_b4_num_eval_one (a b c : ℝ) :
    (putnam_1992_b4_num a b c).eval 1 =
      ((putnam_1992_b4_n.factorial : ℕ) : ℝ) * b * (2 ^ putnam_1992_b4_m : ℝ) := by
  unfold putnam_1992_b4_num
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_C, putnam_1992_b4_t0_eval_prod,
    putnam_1992_b4_tp_eval, putnam_1992_b4_tm_eval]
  norm_num [putnam_1992_b4_m]
  ring

private lemma putnam_1992_b4_num_eval_neg_one_ne_zero {a b c : ℝ} (hc : c ≠ 0) :
    (putnam_1992_b4_num a b c).eval (-1) ≠ 0 := by
  unfold putnam_1992_b4_num
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_C, putnam_1992_b4_t0_eval_prod,
    putnam_1992_b4_tp_eval, putnam_1992_b4_tm_eval]
  norm_num [putnam_1992_b4_m]
  exact hc

private lemma putnam_1992_b4_degree_ge_of_num_dvd
    {a b c : ℝ} {f : Polynomial ℝ} {k : ℕ}
    (hb : b ≠ 0) (hdiv : putnam_1992_b4_num a b c ∣ f)
    (hk : (k : WithBot ℕ) = f.degree) :
    3984 ≤ k := by
  have hnum_deg : 3984 ≤ (putnam_1992_b4_num a b c).natDegree :=
    putnam_1992_b4_num_natDegree_ge_3984 hb
  have hnum_ne : putnam_1992_b4_num a b c ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.natDegree_zero] at hnum_deg
    norm_num at hnum_deg
  have hf_ne : f ≠ 0 := by
    intro hf
    rw [hf, Polynomial.degree_zero] at hk
    exact WithBot.coe_ne_bot hk
  rcases hdiv with ⟨q, hqeq⟩
  have hq_ne : q ≠ 0 := by
    intro hq
    exact hf_ne (by rw [hqeq, hq, mul_zero])
  have hle : (putnam_1992_b4_num a b c).natDegree ≤
      f.natDegree := by
    rw [hqeq]
    rw [Polynomial.natDegree_mul hnum_ne hq_ne]
    omega
  have hk_nat : f.natDegree = k := by
    exact Polynomial.natDegree_eq_of_degree_eq_some hk.symm
  omega

private lemma putnam_1992_b4_t0_natDegree_le_3986 :
    putnam_1992_b4_t0.natDegree ≤ 3986 := by
  unfold putnam_1992_b4_t0 putnam_1992_b4_m
  rw [Polynomial.natDegree_expand]
  have hpow : ((X + C (-1 : ℝ)) ^ 1993 : Polynomial ℝ).natDegree ≤ 1993 := by
    calc
      ((X + C (-1 : ℝ)) ^ 1993 : Polynomial ℝ).natDegree
          ≤ 1993 * (X + C (-1 : ℝ) : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_pow_le
      _ = 1993 := by rw [Polynomial.natDegree_X_add_C]
  omega

private lemma putnam_1992_b4_tp_natDegree_le_3986 :
    putnam_1992_b4_tp.natDegree ≤ 3986 := by
  unfold putnam_1992_b4_tp putnam_1992_b4_m
  calc
    (X ^ 1993 * (X + C (1 : ℝ)) ^ 1993 : Polynomial ℝ).natDegree
        ≤ (X ^ 1993 : Polynomial ℝ).natDegree +
            ((X + C (1 : ℝ)) ^ 1993 : Polynomial ℝ).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 1993 + 1993 := by
          exact Nat.add_le_add (by rw [Polynomial.natDegree_X_pow])
            (by
              calc
                ((X + C (1 : ℝ)) ^ 1993 : Polynomial ℝ).natDegree
                    ≤ 1993 * (X + C (1 : ℝ) : Polynomial ℝ).natDegree :=
                      Polynomial.natDegree_pow_le
                _ = 1993 := by rw [Polynomial.natDegree_X_add_C])
    _ = 3986 := by norm_num

private lemma putnam_1992_b4_tm_natDegree_le_3986 :
    putnam_1992_b4_tm.natDegree ≤ 3986 := by
  unfold putnam_1992_b4_tm putnam_1992_b4_m
  calc
    (X ^ 1993 * (X + C (-1 : ℝ)) ^ 1993 : Polynomial ℝ).natDegree
        ≤ (X ^ 1993 : Polynomial ℝ).natDegree +
            ((X + C (-1 : ℝ)) ^ 1993 : Polynomial ℝ).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 1993 + 1993 := by
          exact Nat.add_le_add (by rw [Polynomial.natDegree_X_pow])
            (by
              calc
                ((X + C (-1 : ℝ)) ^ 1993 : Polynomial ℝ).natDegree
                    ≤ 1993 * (X + C (-1 : ℝ) : Polynomial ℝ).natDegree :=
                      Polynomial.natDegree_pow_le
                _ = 1993 := by rw [Polynomial.natDegree_X_add_C])
    _ = 3986 := by norm_num

private lemma putnam_1992_b4_num_natDegree_le_3986 (a b c : ℝ) :
    (putnam_1992_b4_num a b c).natDegree ≤ 3986 := by
  unfold putnam_1992_b4_num
  refine (Polynomial.natDegree_C_mul_le
    (((putnam_1992_b4_n.factorial : ℕ) : ℝ))
    (C a * putnam_1992_b4_t0 + C b * putnam_1992_b4_tp +
      C c * putnam_1992_b4_tm)).trans ?_
  exact Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le a putnam_1992_b4_t0).trans
        putnam_1992_b4_t0_natDegree_le_3986)
      ((Polynomial.natDegree_C_mul_le b putnam_1992_b4_tp).trans
        putnam_1992_b4_tp_natDegree_le_3986))
    ((Polynomial.natDegree_C_mul_le c putnam_1992_b4_tm).trans
      putnam_1992_b4_tm_natDegree_le_3986)

private lemma putnam_1992_b4_num_neg_two_one_one_natDegree_le_3984 :
    (putnam_1992_b4_num (-2) 1 1).natDegree ≤ 3984 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have hle : N ≤ 3986 ∨ 3986 < N := le_or_gt N 3986
  rcases hle with hle | hgt
  · have hcases : N = 3985 ∨ N = 3986 := by omega
    rcases hcases with rfl | rfl
    · rw [putnam_1992_b4_num_coeff_3985]
      ring
    · rw [putnam_1992_b4_num_coeff_3986]
      ring
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (putnam_1992_b4_num_natDegree_le_3986 (-2) 1 1) hgt)

private lemma putnam_1992_b4_num_neg_two_one_one_degree :
    (putnam_1992_b4_num (-2) 1 1).degree = (3984 : WithBot ℕ) := by
  have hcoeff : (putnam_1992_b4_num (-2) 1 1).coeff 3984 ≠ 0 := by
    rw [putnam_1992_b4_num_coeff_3984]
    apply mul_ne_zero putnam_1992_b4_factorial_ne_zero
    norm_num
  exact Polynomial.degree_eq_of_le_of_coeff_ne_zero
    (Polynomial.degree_le_of_natDegree_le
      putnam_1992_b4_num_neg_two_one_one_natDegree_le_3984)
    hcoeff

private lemma putnam_1992_b4_num_isCoprime_den {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsCoprime (putnam_1992_b4_num a b c) putnam_1992_b4_den := by
  have h0eval : (putnam_1992_b4_num a b c).eval 0 ≠ 0 := by
    rw [putnam_1992_b4_num_eval_zero]
    exact mul_ne_zero (neg_ne_zero.mpr putnam_1992_b4_factorial_ne_zero) ha
  have h1eval : (putnam_1992_b4_num a b c).eval 1 ≠ 0 := by
    rw [putnam_1992_b4_num_eval_one]
    exact mul_ne_zero
      (mul_ne_zero putnam_1992_b4_factorial_ne_zero hb)
      (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
  have hmeval : (putnam_1992_b4_num a b c).eval (-1) ≠ 0 :=
    putnam_1992_b4_num_eval_neg_one_ne_zero hc
  have hX : IsCoprime (putnam_1992_b4_num a b c) (X ^ putnam_1992_b4_m) := by
    simpa using
      (polynomial_isCoprime_X_sub_C_pow_of_eval_ne_zero
        (p := putnam_1992_b4_num a b c) (a := (0 : ℝ)) putnam_1992_b4_m h0eval)
  have hXp : IsCoprime (putnam_1992_b4_num a b c)
      ((X - C (1 : ℝ)) ^ putnam_1992_b4_m) :=
    polynomial_isCoprime_X_sub_C_pow_of_eval_ne_zero
      (p := putnam_1992_b4_num a b c) (a := (1 : ℝ)) putnam_1992_b4_m h1eval
  have hXm : IsCoprime (putnam_1992_b4_num a b c)
      ((X + C (1 : ℝ)) ^ putnam_1992_b4_m) := by
    simpa [sub_eq_add_neg] using
      (polynomial_isCoprime_X_sub_C_pow_of_eval_ne_zero
        (p := putnam_1992_b4_num a b c) (a := (-1 : ℝ)) putnam_1992_b4_m hmeval)
  have hXXp : IsCoprime (putnam_1992_b4_num a b c)
      (X ^ putnam_1992_b4_m * (X - C (1 : ℝ)) ^ putnam_1992_b4_m) :=
    @IsCoprime.mul_right (Polynomial ℝ) _ (putnam_1992_b4_num a b c)
      (X ^ putnam_1992_b4_m) ((X - C (1 : ℝ)) ^ putnam_1992_b4_m) hX hXp
  unfold putnam_1992_b4_den
  exact @IsCoprime.mul_right (Polynomial ℝ) _ (putnam_1992_b4_num a b c)
    (X ^ putnam_1992_b4_m * (X - C (1 : ℝ)) ^ putnam_1992_b4_m)
    ((X + C (1 : ℝ)) ^ putnam_1992_b4_m) hXXp hXm

private lemma putnam_1992_b4_den_ne_zero : putnam_1992_b4_den ≠ 0 := by
  intro hzero
  have hval : putnam_1992_b4_den.eval 2 ≠ 0 := by
    rw [putnam_1992_b4_den_eval]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
        (pow_ne_zero _ (by norm_num : (2 - 1 : ℝ) ≠ 0)))
      (pow_ne_zero _ (by norm_num : (2 + 1 : ℝ) ≠ 0))
  rw [hzero, Polynomial.eval_zero] at hval
  exact hval rfl

private lemma putnam_1992_b4_poles_of_den_eval_ne_zero {x : ℝ}
    (hden : putnam_1992_b4_den.eval x ≠ 0) :
    x ≠ 0 ∧ x - 1 ≠ 0 ∧ x + 1 ≠ 0 := by
  constructor
  · intro hx
    apply hden
    rw [putnam_1992_b4_den_eval, hx]
    simp
  constructor
  · intro hx
    apply hden
    rw [putnam_1992_b4_den_eval, hx]
    simp
  · intro hx
    apply hden
    rw [putnam_1992_b4_den_eval, hx]
    simp

private lemma putnam_1992_b4_iteratedDeriv_polynomial_eval
    (q : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => q.eval x) =
      fun x => ((Polynomial.derivative^[n] q).eval x) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      rw [ih]
      funext x
      rw [Polynomial.deriv]
      simp only [Function.iterate_succ_apply']

private lemma putnam_1992_b4_iteratedDeriv_polynomial_zero
    {q : Polynomial ℝ} (hdeg : q.degree < (putnam_1992_b4_n : WithBot ℕ)) :
    iteratedDeriv putnam_1992_b4_n (fun x : ℝ => q.eval x) = 0 := by
  rw [putnam_1992_b4_iteratedDeriv_polynomial_eval]
  rw [Polynomial.iterate_derivative_eq_zero_of_degree_lt hdeg]
  funext x
  simp

private lemma putnam_1992_b4_D_monic : Monic (X ^ 3 - X : Polynomial ℝ) := by
  have hfac : (X ^ 3 - X : Polynomial ℝ) =
      X * (X - C (1 : ℝ)) * (X + C (1 : ℝ)) := by
    simp only [C_1]
    ring
  rw [hfac]
  exact (monic_X.mul (monic_X_sub_C (1 : ℝ))).mul (monic_X_add_C (1 : ℝ))

private lemma putnam_1992_b4_D_degree :
    (X ^ 3 - X : Polynomial ℝ).degree = (3 : WithBot ℕ) := by
  have hfac : (X ^ 3 - X : Polynomial ℝ) =
      X * (X - C (1 : ℝ)) * (X + C (1 : ℝ)) := by
    simp only [C_1]
    ring
  rw [hfac]
  rw [Polynomial.degree_mul, Polynomial.degree_mul]
  rw [Polynomial.degree_X, Polynomial.degree_X_sub_C, Polynomial.degree_X_add_C]
  norm_num

private lemma putnam_1992_b4_quadratic_interp
    (r : Polynomial ℝ) (hdeg : r.degree < (3 : WithBot ℕ)) :
    r = C (-r.eval 0) * (X - C (1 : ℝ)) * (X + C (1 : ℝ)) +
        C (r.eval 1 / 2) * X * (X + C (1 : ℝ)) +
        C (r.eval (-1) / 2) * X * (X - C (1 : ℝ)) := by
  let I : Polynomial ℝ :=
    C (-r.eval 0) * (X - C (1 : ℝ)) * (X + C (1 : ℝ)) +
      C (r.eval 1 / 2) * X * (X + C (1 : ℝ)) +
      C (r.eval (-1) / 2) * X * (X - C (1 : ℝ))
  have hterm0 :
      (C (-r.eval 0) * (X - C (1 : ℝ)) * (X + C (1 : ℝ)) :
        Polynomial ℝ).natDegree ≤ 2 := by
    calc
      (C (-r.eval 0) * (X - C (1 : ℝ)) * (X + C (1 : ℝ)) :
          Polynomial ℝ).natDegree
          ≤ (C (-r.eval 0) * (X - C (1 : ℝ)) : Polynomial ℝ).natDegree +
              (X + C (1 : ℝ) : Polynomial ℝ).natDegree := natDegree_mul_le
      _ ≤ (X - C (1 : ℝ) : Polynomial ℝ).natDegree +
              (X + C (1 : ℝ) : Polynomial ℝ).natDegree := by
        exact Nat.add_le_add
          (natDegree_C_mul_le (-r.eval 0) (X - C (1 : ℝ) : Polynomial ℝ)) le_rfl
      _ ≤ 1 + 1 := by
        exact Nat.add_le_add (natDegree_X_sub_C_le (1 : ℝ)) (by rw [natDegree_X_add_C])
      _ = 2 := by norm_num
  have hterm1 :
      (C (r.eval 1 / 2) * X * (X + C (1 : ℝ)) : Polynomial ℝ).natDegree ≤ 2 := by
    calc
      (C (r.eval 1 / 2) * X * (X + C (1 : ℝ)) : Polynomial ℝ).natDegree
          ≤ (C (r.eval 1 / 2) * X : Polynomial ℝ).natDegree +
              (X + C (1 : ℝ) : Polynomial ℝ).natDegree := natDegree_mul_le
      _ ≤ (X : Polynomial ℝ).natDegree +
              (X + C (1 : ℝ) : Polynomial ℝ).natDegree := by
        exact Nat.add_le_add
          (natDegree_C_mul_le (r.eval 1 / 2) (X : Polynomial ℝ)) le_rfl
      _ ≤ 1 + 1 := by
        rw [natDegree_X, natDegree_X_add_C]
      _ = 2 := by norm_num
  have hterm2 :
      (C (r.eval (-1) / 2) * X * (X - C (1 : ℝ)) : Polynomial ℝ).natDegree ≤ 2 := by
    calc
      (C (r.eval (-1) / 2) * X * (X - C (1 : ℝ)) : Polynomial ℝ).natDegree
          ≤ (C (r.eval (-1) / 2) * X : Polynomial ℝ).natDegree +
              (X - C (1 : ℝ) : Polynomial ℝ).natDegree := natDegree_mul_le
      _ ≤ (X : Polynomial ℝ).natDegree +
              (X - C (1 : ℝ) : Polynomial ℝ).natDegree := by
        exact Nat.add_le_add
          (natDegree_C_mul_le (r.eval (-1) / 2) (X : Polynomial ℝ)) le_rfl
      _ ≤ 1 + 1 := by
        exact Nat.add_le_add (by rw [natDegree_X]) (natDegree_X_sub_C_le (1 : ℝ))
      _ = 2 := by norm_num
  have hIdeg : I.natDegree ≤ 2 := by
    unfold I
    exact natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le hterm0 hterm1) hterm2
  have hrdeg : r.natDegree ≤ 2 := by
    by_cases hr : r = 0
    · simp [hr]
    · have hrlt : r.natDegree < 3 := (natDegree_lt_iff_degree_lt hr).mpr hdeg
      omega
  have heval : ∀ x ∈ ({-1, 0, 1} : Finset ℝ), r.eval x = I.eval x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [I]
      ring
    · simp [I]
    · simp [I]
      ring
  have hcard : max r.natDegree I.natDegree <
      Finset.card ({-1, 0, 1} : Finset ℝ) := by
    rw [max_lt_iff]
    constructor
    · exact lt_of_le_of_lt hrdeg (by norm_num)
    · exact lt_of_le_of_lt hIdeg (by norm_num)
  exact Polynomial.eq_of_natDegree_lt_card_of_eval_eq' r I
    ({-1, 0, 1} : Finset ℝ) heval hcard

private lemma putnam_1992_b4_remainder_partial_fraction
    (r : Polynomial ℝ) (hdeg : r.degree < (3 : WithBot ℕ)) {x : ℝ}
    (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hxm : x + 1 ≠ 0) :
    r.eval x / (x ^ 3 - x) =
      (-r.eval 0) * x⁻¹ + (r.eval 1 / 2) * (x - 1)⁻¹ +
        (r.eval (-1) / 2) * (x + 1)⁻¹ := by
  have hfac : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
  have hx2 : x ^ 2 - 1 ≠ 0 := by
    intro h
    have hprod : (x - 1) * (x + 1) = 0 := by nlinarith
    exact (mul_ne_zero hx1 hxm) hprod
  have hden : x ^ 3 - x ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero hx0 hx1) hxm
  have hi := congrArg (fun P : Polynomial ℝ => P.eval x)
    (putnam_1992_b4_quadratic_interp r hdeg)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub] at hi
  rw [hi]
  field_simp [hden, hx0, hx1, hxm, hx2, hfac]
  ring

set_option maxHeartbeats 800000 in
private lemma putnam_1992_b4_num_div_den_eval_away
    (a b c x : ℝ) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hxm : x + 1 ≠ 0) :
    (putnam_1992_b4_num a b c).eval x / putnam_1992_b4_den.eval x =
      ((putnam_1992_b4_n.factorial : ℕ) : ℝ) *
        (a * x ^ (-1993 : ℤ) + b * (x - 1) ^ (-1993 : ℤ) +
          c * (x + 1) ^ (-1993 : ℤ)) := by
  unfold putnam_1992_b4_num
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_C, putnam_1992_b4_t0_eval_prod,
    putnam_1992_b4_tp_eval, putnam_1992_b4_tm_eval, putnam_1992_b4_den_eval]
  have hx0p : x ^ putnam_1992_b4_m ≠ 0 := pow_ne_zero _ hx0
  have hx1p : (x - 1) ^ putnam_1992_b4_m ≠ 0 := pow_ne_zero _ hx1
  have hxmp : (x + 1) ^ putnam_1992_b4_m ≠ 0 := pow_ne_zero _ hxm
  have hx0z : x ^ (-1993 : ℤ) = (x ^ putnam_1992_b4_m)⁻¹ := by
    change x ^ (-(1993 : ℤ)) = (x ^ 1993)⁻¹
    rw [zpow_neg]
    rfl
  have hx1z : (x - 1) ^ (-1993 : ℤ) = ((x - 1) ^ putnam_1992_b4_m)⁻¹ := by
    change (x - 1) ^ (-(1993 : ℤ)) = ((x - 1) ^ 1993)⁻¹
    rw [zpow_neg]
    rfl
  have hxmz : (x + 1) ^ (-1993 : ℤ) = ((x + 1) ^ putnam_1992_b4_m)⁻¹ := by
    change (x + 1) ^ (-(1993 : ℤ)) = ((x + 1) ^ 1993)⁻¹
    rw [zpow_neg]
    rfl
  rw [hx0z, hx1z, hxmz]
  field_simp [hx0p, hx1p, hxmp]

private lemma putnam_1992_b4_partial_fraction_away
    (p : Polynomial ℝ) {x : ℝ}
    (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hxm : x + 1 ≠ 0) :
    p.eval x / (x ^ 3 - x) =
      (p /ₘ (X ^ 3 - X : Polynomial ℝ)).eval x +
        (-p.eval 0) * x⁻¹ + (p.eval 1 / 2) * (x - 1)⁻¹ +
          (p.eval (-1) / 2) * (x + 1)⁻¹ := by
  let D : Polynomial ℝ := X ^ 3 - X
  let r : Polynomial ℝ := p %ₘ D
  let q : Polynomial ℝ := p /ₘ D
  have hDdeg : D.degree = (3 : WithBot ℕ) := by
    simpa [D] using putnam_1992_b4_D_degree
  have hrdeg : r.degree < (3 : WithBot ℕ) := by
    have h := Polynomial.degree_modByMonic_lt p (q := D) (by
      simpa [D] using putnam_1992_b4_D_monic)
    rw [hDdeg] at h
    exact h
  have hdiv : r + D * q = p := Polynomial.modByMonic_add_div p D
  have hdivx : r.eval x + (x ^ 3 - x) * q.eval x = p.eval x := by
    have h := congrArg (fun P : Polynomial ℝ => P.eval x) hdiv
    simpa [D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X] using h
  have hr0 : r.eval 0 = p.eval 0 := by
    have h := congrArg (fun P : Polynomial ℝ => P.eval 0) hdiv
    simpa [D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X] using h
  have hr1 : r.eval 1 = p.eval 1 := by
    have h := congrArg (fun P : Polynomial ℝ => P.eval 1) hdiv
    simpa [D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X] using h
  have hrm : r.eval (-1) = p.eval (-1) := by
    have h := congrArg (fun P : Polynomial ℝ => P.eval (-1)) hdiv
    norm_num [D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    exact h
  have hden : x ^ 3 - x ≠ 0 := by
    have hfac : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero hx0 hx1) hxm
  have hx2 : -1 + x ^ 2 ≠ 0 := by
    intro h
    have hprod : (x - 1) * (x + 1) = 0 := by nlinarith
    exact (mul_ne_zero hx1 hxm) hprod
  have hrfrac := putnam_1992_b4_remainder_partial_fraction r hrdeg hx0 hx1 hxm
  rw [hr0, hr1, hrm] at hrfrac
  calc
    p.eval x / (x ^ 3 - x)
        = (r.eval x + (x ^ 3 - x) * q.eval x) / (x ^ 3 - x) := by
          rw [hdivx]
    _ = q.eval x + r.eval x / (x ^ 3 - x) := by
          field_simp [hden, hx0, hx2]
          have hx2' : x ^ 2 - 1 ≠ 0 := by
            simpa [sub_eq_add_neg, add_comm] using hx2
          field_simp [hx2']
          ring
    _ = q.eval x +
        ((-p.eval 0) * x⁻¹ + (p.eval 1 / 2) * (x - 1)⁻¹ +
          (p.eval (-1) / 2) * (x + 1)⁻¹) := by
          rw [hrfrac]
    _ = q.eval x + (-p.eval 0) * x⁻¹ + (p.eval 1 / 2) * (x - 1)⁻¹ +
          (p.eval (-1) / 2) * (x + 1)⁻¹ := by
          ring

private lemma putnam_1992_b4_const_two_iteratedDeriv_away_1991
    {x : ℝ} (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hxm : x + 1 ≠ 0) :
    iteratedDeriv 1991
      (fun y : ℝ => (C (2 : ℝ) : Polynomial ℝ).eval y / (y ^ 3 - y)) x =
      (-1 : ℝ) ^ (1991 : ℕ) * (((1991 : ℕ).factorial : ℕ) : ℝ) *
        ((-2 : ℝ) * x ^ (-1992 : ℤ) +
          (x - 1) ^ (-1992 : ℤ) + (x + 1) ^ (-1992 : ℤ)) := by
  let pf : ℝ → ℝ := fun y : ℝ =>
    (-2 : ℝ) * y⁻¹ + (y - 1)⁻¹ + (y + 1)⁻¹
  have hqzero : (C (2 : ℝ) : Polynomial ℝ) /ₘ (X ^ 3 - X : Polynomial ℝ) = 0 := by
    rw [Polynomial.divByMonic_eq_zero_iff putnam_1992_b4_D_monic]
    rw [Polynomial.degree_C (by norm_num : (2 : ℝ) ≠ 0), putnam_1992_b4_D_degree]
    norm_num
  let s : Set ℝ := {y | y ≠ 0 ∧ y - 1 ≠ 0 ∧ y + 1 ≠ 0}
  have hs : IsOpen s := by
    have hs0 : IsOpen ({y : ℝ | y ≠ 0}) := isOpen_ne
    have hs1 : IsOpen ({y : ℝ | y - 1 ≠ 0}) := by
      simpa [sub_eq_zero] using (isOpen_ne : IsOpen ({y : ℝ | y ≠ 1}))
    have hsm : IsOpen ({y : ℝ | y + 1 ≠ 0}) := by
      simpa [add_eq_zero_iff_eq_neg] using (isOpen_ne : IsOpen ({y : ℝ | y ≠ -1}))
    exact hs0.inter (hs1.inter hsm)
  have hEq : Set.EqOn
      (fun y : ℝ => (C (2 : ℝ) : Polynomial ℝ).eval y / (y ^ 3 - y))
      pf s := by
    intro y hy
    rcases hy with ⟨hy0, hy1, hym⟩
    have h := putnam_1992_b4_partial_fraction_away
      (C (2 : ℝ) : Polynomial ℝ) hy0 hy1 hym
    change (C (2 : ℝ) : Polynomial ℝ).eval y / (y ^ 3 - y) = pf y
    rw [h]
    simp [pf, hqzero]
  have hxmem : x ∈ s := ⟨hx0, hx1, hxm⟩
  have hlocal :=
    (Set.EqOn.iteratedDeriv_of_isOpen hEq hs 1991) hxmem
  rw [hlocal]
  have hpf := putnam_1992_b4_pfrac_iteratedDeriv_away_nat
    1991 (-2 : ℝ) 1 1 x hx0 hx1 hxm
  simpa [pf, show ((-1 : ℤ) - ((1991 : ℕ) : ℤ)) = (-1992 : ℤ) by norm_num,
    one_mul] using hpf

private lemma putnam_1992_b4_const_two_iteratedDeriv_1992_one :
    iteratedDeriv 1992
      (fun y : ℝ => (C (2 : ℝ) : Polynomial ℝ).eval y / (y ^ 3 - y)) 1 = 0 := by
  let F : ℝ → ℝ := fun y : ℝ => (C (2 : ℝ) : Polynomial ℝ).eval y / (y ^ 3 - y)
  let H : ℝ → ℝ := iteratedDeriv 1991 F
  have hnot : ¬ DifferentiableAt ℝ H 1 := by
    intro hdiff
    have hcont : ContinuousAt H 1 := hdiff.continuousAt
    let K : ℝ := (-1 : ℝ) ^ (1991 : ℕ) * (((1991 : ℕ).factorial : ℕ) : ℝ)
    have hpow :
        Tendsto (fun y : ℝ => (y - 1) ^ (1992 : ℕ)) (𝓝[≠] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hsub :
          Tendsto (fun y : ℝ => y - 1) (𝓝[≠] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hsub_nhds :
            Tendsto (fun y : ℝ => y - 1) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa using
            ((continuous_id.tendsto (1 : ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ))))
        exact hsub_nhds.mono_left nhdsWithin_le_nhds
      simpa using hsub.pow 1992
    have hH : Tendsto H (𝓝[≠] (1 : ℝ)) (𝓝 (H 1)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 :
        Tendsto (fun y : ℝ => (y - 1) ^ (1992 : ℕ) * H y)
          (𝓝[≠] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpow.mul hH
    have hz0 :
        Tendsto (fun y : ℝ => y ^ (-1992 : ℤ)) (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hz :
          Tendsto (fun y : ℝ => y ^ (-1992 : ℤ)) (𝓝 (1 : ℝ))
            (𝓝 ((1 : ℝ) ^ (-1992 : ℤ))) :=
        (continuousAt_zpow₀ (1 : ℝ) (-1992 : ℤ) (Or.inl (by norm_num))).tendsto
      simpa using hz.mono_left nhdsWithin_le_nhds
    have hplus :
        Tendsto (fun y : ℝ => y + 1) (𝓝[≠] (1 : ℝ)) (𝓝 (2 : ℝ)) := by
      have hplus_nhds :
          Tendsto (fun y : ℝ => y + 1) (𝓝 (1 : ℝ)) (𝓝 (2 : ℝ)) := by
        convert
          ((continuous_id.tendsto (1 : ℝ)).add (tendsto_const_nhds (x := (1 : ℝ)))) using 1
        all_goals norm_num [id]
      exact hplus_nhds.mono_left nhdsWithin_le_nhds
    have hzplus :
        Tendsto (fun y : ℝ => (y + 1) ^ (-1992 : ℤ)) (𝓝[≠] (1 : ℝ))
          (𝓝 ((2 : ℝ) ^ (-1992 : ℤ))) := by
      exact (continuousAt_zpow₀ (2 : ℝ) (-1992 : ℤ) (Or.inl (by norm_num))).tendsto.comp
        hplus
    have hterm0 :
        Tendsto (fun y : ℝ => (y - 1) ^ (1992 : ℕ) * y ^ (-1992 : ℤ))
          (𝓝[≠] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpow.mul hz0
    have htermplus :
        Tendsto (fun y : ℝ => (y - 1) ^ (1992 : ℕ) * (y + 1) ^ (-1992 : ℤ))
          (𝓝[≠] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpow.mul hzplus
    have hrhs :
        Tendsto
          (fun y : ℝ =>
            K * ((-2 : ℝ) * ((y - 1) ^ (1992 : ℕ) * y ^ (-1992 : ℤ)) + 1 +
              ((y - 1) ^ (1992 : ℕ) * (y + 1) ^ (-1992 : ℤ))))
          (𝓝[≠] (1 : ℝ)) (𝓝 K) := by
      have hsum :
          Tendsto
            (fun y : ℝ =>
              (-2 : ℝ) * ((y - 1) ^ (1992 : ℕ) * y ^ (-1992 : ℤ)) + 1 +
                ((y - 1) ^ (1992 : ℕ) * (y + 1) ^ (-1992 : ℤ)))
            (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
        simpa using ((hterm0.const_mul (-2 : ℝ)).add tendsto_const_nhds).add htermplus
      simpa [K] using hsum.const_mul K
    have hnear0 : ∀ᶠ y in 𝓝[≠] (1 : ℝ), y ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds
        ((isOpen_ne : IsOpen ({y : ℝ | y ≠ 0})).mem_nhds
          (by norm_num : (1 : ℝ) ≠ 0))] with y hy
      exact hy
    have hnearm : ∀ᶠ y in 𝓝[≠] (1 : ℝ), y + 1 ≠ 0 := by
      have hopen : IsOpen ({y : ℝ | y + 1 ≠ 0}) := by
        simpa [add_eq_zero_iff_eq_neg] using (isOpen_ne : IsOpen ({y : ℝ | y ≠ -1}))
      filter_upwards [nhdsWithin_le_nhds
        (hopen.mem_nhds (by norm_num : (1 : ℝ) + 1 ≠ 0))] with y hy
      exact hy
    have hevent :
        (fun y : ℝ => (y - 1) ^ (1992 : ℕ) * H y) =ᶠ[𝓝[≠] (1 : ℝ)]
          (fun y : ℝ =>
            K * ((-2 : ℝ) * ((y - 1) ^ (1992 : ℕ) * y ^ (-1992 : ℤ)) + 1 +
              ((y - 1) ^ (1992 : ℕ) * (y + 1) ^ (-1992 : ℤ)))) := by
      filter_upwards [hnear0, self_mem_nhdsWithin, hnearm] with y hy0 hyne1 hym
      have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr hyne1
      have haway := putnam_1992_b4_const_two_iteratedDeriv_away_1991
        (x := y) hy0 hy1 hym
      dsimp [H, F]
      rw [haway]
      dsimp [K]
      field_simp [hy0, hy1, hym]
    have hlimK :
        Tendsto (fun y : ℝ => (y - 1) ^ (1992 : ℕ) * H y)
          (𝓝[≠] (1 : ℝ)) (𝓝 K) :=
      hrhs.congr' hevent.symm
    have hKzero : (0 : ℝ) = K := tendsto_nhds_unique hlim0 hlimK
    have hKne : K ≠ 0 := by
      dsimp [K]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (by norm_num)
    exact hKne hKzero.symm
  rw [show 1992 = Nat.succ 1991 by norm_num, iteratedDeriv_succ]
  change deriv H 1 = 0
  exact deriv_zero_of_not_differentiableAt hnot

set_option maxHeartbeats 800000 in
private lemma putnam_1992_b4_const_two_iteratedDeriv_1992_zero :
    iteratedDeriv 1992
      (fun y : ℝ => (C (2 : ℝ) : Polynomial ℝ).eval y / (y ^ 3 - y)) 0 = 0 := by
  let F : ℝ → ℝ := fun y : ℝ => (C (2 : ℝ) : Polynomial ℝ).eval y / (y ^ 3 - y)
  let H : ℝ → ℝ := iteratedDeriv 1991 F
  have hnot : ¬ DifferentiableAt ℝ H 0 := by
    intro hdiff
    have hcont : ContinuousAt H 0 := hdiff.continuousAt
    let K : ℝ := (-1 : ℝ) ^ (1991 : ℕ) * (((1991 : ℕ).factorial : ℕ) : ℝ)
    have hpow :
        Tendsto (fun y : ℝ => y ^ (1992 : ℕ)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).pow 1992
    have hH : Tendsto H (𝓝[≠] (0 : ℝ)) (𝓝 (H 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 :
        Tendsto (fun y : ℝ => y ^ (1992 : ℕ) * H y)
          (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpow.mul hH
    have hminus :
        Tendsto (fun y : ℝ => y - 1) (𝓝[≠] (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
      have hminus_nhds :
          Tendsto (fun y : ℝ => y - 1) (𝓝 (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
        convert
          ((continuous_id.tendsto (0 : ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)))) using 1
        all_goals norm_num [id]
      exact hminus_nhds.mono_left nhdsWithin_le_nhds
    have hzminus :
        Tendsto (fun y : ℝ => (y - 1) ^ (-1992 : ℤ)) (𝓝[≠] (0 : ℝ))
          (𝓝 ((-1 : ℝ) ^ (-1992 : ℤ))) := by
      exact (continuousAt_zpow₀ (-1 : ℝ) (-1992 : ℤ) (Or.inl (by norm_num))).tendsto.comp
        hminus
    have hplus :
        Tendsto (fun y : ℝ => y + 1) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hplus_nhds :
          Tendsto (fun y : ℝ => y + 1) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
        convert
          ((continuous_id.tendsto (0 : ℝ)).add (tendsto_const_nhds (x := (1 : ℝ)))) using 1
        all_goals norm_num [id]
      exact hplus_nhds.mono_left nhdsWithin_le_nhds
    have hzplus :
        Tendsto (fun y : ℝ => (y + 1) ^ (-1992 : ℤ)) (𝓝[≠] (0 : ℝ))
          (𝓝 (1 : ℝ)) := by
      have hz :
          Tendsto (fun y : ℝ => (y + 1) ^ (-1992 : ℤ)) (𝓝[≠] (0 : ℝ))
            (𝓝 ((1 : ℝ) ^ (-1992 : ℤ))) :=
        (continuousAt_zpow₀ (1 : ℝ) (-1992 : ℤ) (Or.inl (by norm_num))).tendsto.comp
          hplus
      simpa using hz
    have htermminus :
        Tendsto (fun y : ℝ => y ^ (1992 : ℕ) * (y - 1) ^ (-1992 : ℤ))
          (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpow.mul hzminus
    have htermplus :
        Tendsto (fun y : ℝ => y ^ (1992 : ℕ) * (y + 1) ^ (-1992 : ℤ))
          (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpow.mul hzplus
    have hrhs :
        Tendsto
          (fun y : ℝ =>
            K * ((-2 : ℝ) +
              (y ^ (1992 : ℕ) * (y - 1) ^ (-1992 : ℤ)) +
              (y ^ (1992 : ℕ) * (y + 1) ^ (-1992 : ℤ))))
          (𝓝[≠] (0 : ℝ)) (𝓝 (K * (-2 : ℝ))) := by
      have hsum :
          Tendsto
            (fun y : ℝ =>
              (-2 : ℝ) +
                (y ^ (1992 : ℕ) * (y - 1) ^ (-1992 : ℤ)) +
                (y ^ (1992 : ℕ) * (y + 1) ^ (-1992 : ℤ)))
            (𝓝[≠] (0 : ℝ)) (𝓝 (-2 : ℝ)) := by
        simpa using ((tendsto_const_nhds (x := (-2 : ℝ))).add htermminus).add htermplus
      simpa [mul_comm] using hsum.const_mul K
    have hnear1 : ∀ᶠ y in 𝓝[≠] (0 : ℝ), y - 1 ≠ 0 := by
      have hopen : IsOpen ({y : ℝ | y - 1 ≠ 0}) := by
        simpa [sub_eq_zero] using (isOpen_ne : IsOpen ({y : ℝ | y ≠ 1}))
      filter_upwards [nhdsWithin_le_nhds
        (hopen.mem_nhds (by norm_num : (0 : ℝ) - 1 ≠ 0))] with y hy
      exact hy
    have hnearm : ∀ᶠ y in 𝓝[≠] (0 : ℝ), y + 1 ≠ 0 := by
      have hopen : IsOpen ({y : ℝ | y + 1 ≠ 0}) := by
        simpa [add_eq_zero_iff_eq_neg] using (isOpen_ne : IsOpen ({y : ℝ | y ≠ -1}))
      filter_upwards [nhdsWithin_le_nhds
        (hopen.mem_nhds (by norm_num : (0 : ℝ) + 1 ≠ 0))] with y hy
      exact hy
    have hevent :
        (fun y : ℝ => y ^ (1992 : ℕ) * H y) =ᶠ[𝓝[≠] (0 : ℝ)]
          (fun y : ℝ =>
            K * ((-2 : ℝ) +
              (y ^ (1992 : ℕ) * (y - 1) ^ (-1992 : ℤ)) +
              (y ^ (1992 : ℕ) * (y + 1) ^ (-1992 : ℤ)))) := by
      filter_upwards [self_mem_nhdsWithin, hnear1, hnearm] with y hy0 hy1 hym
      have hy0' : y ≠ 0 := by simpa using hy0
      have haway := putnam_1992_b4_const_two_iteratedDeriv_away_1991
        (x := y) hy0' hy1 hym
      have hy0pow : y ^ (1992 : ℕ) ≠ 0 := pow_ne_zero _ hy0'
      have hy0z : y ^ (-1992 : ℤ) = (y ^ (1992 : ℕ))⁻¹ := by
        change y ^ (-(1992 : ℤ)) = (y ^ (1992 : ℕ))⁻¹
        rw [zpow_neg]
        rfl
      dsimp [H, F]
      rw [haway, hy0z]
      dsimp [K]
      field_simp [hy0pow]
    have hlimK :
        Tendsto (fun y : ℝ => y ^ (1992 : ℕ) * H y)
          (𝓝[≠] (0 : ℝ)) (𝓝 (K * (-2 : ℝ))) :=
      hrhs.congr' hevent.symm
    have hKzero : (0 : ℝ) = K * (-2 : ℝ) := tendsto_nhds_unique hlim0 hlimK
    have hKne : K * (-2 : ℝ) ≠ 0 := by
      dsimp [K]
      exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (by norm_num))
        (by norm_num)
    exact hKne hKzero.symm
  rw [show 1992 = Nat.succ 1991 by norm_num, iteratedDeriv_succ]
  change deriv H 0 = 0
  exact deriv_zero_of_not_differentiableAt hnot

private lemma putnam_1992_b4_const_two_iteratedDeriv_1992_neg_one :
    iteratedDeriv 1992
      (fun y : ℝ => (C (2 : ℝ) : Polynomial ℝ).eval y / (y ^ 3 - y)) (-1) = 0 := by
  let F : ℝ → ℝ := fun y : ℝ => (C (2 : ℝ) : Polynomial ℝ).eval y / (y ^ 3 - y)
  let H : ℝ → ℝ := iteratedDeriv 1991 F
  have hnot : ¬ DifferentiableAt ℝ H (-1) := by
    intro hdiff
    have hcont : ContinuousAt H (-1) := hdiff.continuousAt
    let K : ℝ := (-1 : ℝ) ^ (1991 : ℕ) * (((1991 : ℕ).factorial : ℕ) : ℝ)
    have hpow :
        Tendsto (fun y : ℝ => (y + 1) ^ (1992 : ℕ)) (𝓝[≠] (-1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hplus0 :
          Tendsto (fun y : ℝ => y + 1) (𝓝[≠] (-1 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hplus0_nhds :
            Tendsto (fun y : ℝ => y + 1) (𝓝 (-1 : ℝ)) (𝓝 (0 : ℝ)) := by
          convert
            ((continuous_id.tendsto (-1 : ℝ)).add (tendsto_const_nhds (x := (1 : ℝ)))) using 1
          all_goals norm_num [id]
        exact hplus0_nhds.mono_left nhdsWithin_le_nhds
      simpa using hplus0.pow 1992
    have hH : Tendsto H (𝓝[≠] (-1 : ℝ)) (𝓝 (H (-1))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 :
        Tendsto (fun y : ℝ => (y + 1) ^ (1992 : ℕ) * H y)
          (𝓝[≠] (-1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpow.mul hH
    have hz0 :
        Tendsto (fun y : ℝ => y ^ (-1992 : ℤ)) (𝓝[≠] (-1 : ℝ))
          (𝓝 ((-1 : ℝ) ^ (-1992 : ℤ))) := by
      exact (continuousAt_zpow₀ (-1 : ℝ) (-1992 : ℤ) (Or.inl (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hminus :
        Tendsto (fun y : ℝ => y - 1) (𝓝[≠] (-1 : ℝ)) (𝓝 (-2 : ℝ)) := by
      have hminus_nhds :
          Tendsto (fun y : ℝ => y - 1) (𝓝 (-1 : ℝ)) (𝓝 (-2 : ℝ)) := by
        convert
          ((continuous_id.tendsto (-1 : ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)))) using 1
        all_goals norm_num [id]
      exact hminus_nhds.mono_left nhdsWithin_le_nhds
    have hzminus :
        Tendsto (fun y : ℝ => (y - 1) ^ (-1992 : ℤ)) (𝓝[≠] (-1 : ℝ))
          (𝓝 ((-2 : ℝ) ^ (-1992 : ℤ))) := by
      exact (continuousAt_zpow₀ (-2 : ℝ) (-1992 : ℤ) (Or.inl (by norm_num))).tendsto.comp
        hminus
    have hterm0 :
        Tendsto (fun y : ℝ => (y + 1) ^ (1992 : ℕ) * y ^ (-1992 : ℤ))
          (𝓝[≠] (-1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpow.mul hz0
    have htermminus :
        Tendsto (fun y : ℝ => (y + 1) ^ (1992 : ℕ) * (y - 1) ^ (-1992 : ℤ))
          (𝓝[≠] (-1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpow.mul hzminus
    have hrhs :
        Tendsto
          (fun y : ℝ =>
            K * ((-2 : ℝ) * ((y + 1) ^ (1992 : ℕ) * y ^ (-1992 : ℤ)) +
              ((y + 1) ^ (1992 : ℕ) * (y - 1) ^ (-1992 : ℤ)) + 1))
          (𝓝[≠] (-1 : ℝ)) (𝓝 K) := by
      have hsum :
          Tendsto
            (fun y : ℝ =>
              (-2 : ℝ) * ((y + 1) ^ (1992 : ℕ) * y ^ (-1992 : ℤ)) +
                ((y + 1) ^ (1992 : ℕ) * (y - 1) ^ (-1992 : ℤ)) + 1)
            (𝓝[≠] (-1 : ℝ)) (𝓝 (1 : ℝ)) := by
        simpa using ((hterm0.const_mul (-2 : ℝ)).add htermminus).add tendsto_const_nhds
      simpa [K] using hsum.const_mul K
    have hnear0 : ∀ᶠ y in 𝓝[≠] (-1 : ℝ), y ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds
        ((isOpen_ne : IsOpen ({y : ℝ | y ≠ 0})).mem_nhds
          (by norm_num : (-1 : ℝ) ≠ 0))] with y hy
      exact hy
    have hnear1 : ∀ᶠ y in 𝓝[≠] (-1 : ℝ), y - 1 ≠ 0 := by
      have hopen : IsOpen ({y : ℝ | y - 1 ≠ 0}) := by
        simpa [sub_eq_zero] using (isOpen_ne : IsOpen ({y : ℝ | y ≠ 1}))
      filter_upwards [nhdsWithin_le_nhds
        (hopen.mem_nhds (by norm_num : (-1 : ℝ) - 1 ≠ 0))] with y hy
      exact hy
    have hevent :
        (fun y : ℝ => (y + 1) ^ (1992 : ℕ) * H y) =ᶠ[𝓝[≠] (-1 : ℝ)]
          (fun y : ℝ =>
            K * ((-2 : ℝ) * ((y + 1) ^ (1992 : ℕ) * y ^ (-1992 : ℤ)) +
              ((y + 1) ^ (1992 : ℕ) * (y - 1) ^ (-1992 : ℤ)) + 1)) := by
      filter_upwards [hnear0, hnear1, self_mem_nhdsWithin] with y hy0 hy1 hyne
      have hym : y + 1 ≠ 0 := by
        intro h
        have hyne' : y ≠ -1 := by simpa using hyne
        exact hyne' (by linarith)
      have haway := putnam_1992_b4_const_two_iteratedDeriv_away_1991
        (x := y) hy0 hy1 hym
      have hympow : (y + 1) ^ (1992 : ℕ) ≠ 0 := pow_ne_zero _ hym
      have hymz : (y + 1) ^ (-1992 : ℤ) = ((y + 1) ^ (1992 : ℕ))⁻¹ := by
        change (y + 1) ^ (-(1992 : ℤ)) = ((y + 1) ^ (1992 : ℕ))⁻¹
        rw [zpow_neg]
        rfl
      dsimp [H, F]
      rw [haway, hymz]
      dsimp [K]
      field_simp [hympow]
    have hlimK :
        Tendsto (fun y : ℝ => (y + 1) ^ (1992 : ℕ) * H y)
          (𝓝[≠] (-1 : ℝ)) (𝓝 K) :=
      hrhs.congr' hevent.symm
    have hKzero : (0 : ℝ) = K := tendsto_nhds_unique hlim0 hlimK
    have hKne : K ≠ 0 := by
      dsimp [K]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (by norm_num)
    exact hKne hKzero.symm
  rw [show 1992 = Nat.succ 1991 by norm_num, iteratedDeriv_succ]
  change deriv H (-1) = 0
  exact deriv_zero_of_not_differentiableAt hnot

private lemma putnam_1992_b4_derivative_formula_away
    (p : Polynomial ℝ) (hpdeg : p.degree < (putnam_1992_b4_n : WithBot ℕ))
    {x : ℝ} (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hxm : x + 1 ≠ 0) :
    iteratedDeriv putnam_1992_b4_n
      (fun y : ℝ => p.eval y / (y ^ 3 - y)) x =
    (putnam_1992_b4_num (-p.eval 0) (p.eval 1 / 2) (p.eval (-1) / 2)).eval x /
      putnam_1992_b4_den.eval x := by
  let D : Polynomial ℝ := X ^ 3 - X
  let q : Polynomial ℝ := p /ₘ D
  let a : ℝ := -p.eval 0
  let b : ℝ := p.eval 1 / 2
  let c : ℝ := p.eval (-1) / 2
  let pf : ℝ → ℝ := fun y : ℝ =>
    a * y⁻¹ + b * (y - 1)⁻¹ + c * (y + 1)⁻¹
  change iteratedDeriv putnam_1992_b4_n
      (fun y : ℝ => p.eval y / (y ^ 3 - y)) x =
    (putnam_1992_b4_num a b c).eval x / putnam_1992_b4_den.eval x
  have hqdeg : q.degree < (putnam_1992_b4_n : WithBot ℕ) := by
    exact lt_of_le_of_lt (Polynomial.degree_divByMonic_le p D) hpdeg
  let s : Set ℝ := {y | y ≠ 0 ∧ y - 1 ≠ 0 ∧ y + 1 ≠ 0}
  have hs : IsOpen s := by
    have hs0 : IsOpen ({y : ℝ | y ≠ 0}) := isOpen_ne
    have hs1 : IsOpen ({y : ℝ | y - 1 ≠ 0}) := by
      simpa [sub_eq_zero] using (isOpen_ne : IsOpen ({y : ℝ | y ≠ 1}))
    have hsm : IsOpen ({y : ℝ | y + 1 ≠ 0}) := by
      simpa [add_eq_zero_iff_eq_neg] using (isOpen_ne : IsOpen ({y : ℝ | y ≠ -1}))
    exact hs0.inter (hs1.inter hsm)
  have hEq : Set.EqOn
      (fun y : ℝ => p.eval y / (y ^ 3 - y))
      (fun y : ℝ => q.eval y + pf y) s := by
    intro y hy
    rcases hy with ⟨hy0, hy1, hym⟩
    have h := putnam_1992_b4_partial_fraction_away p hy0 hy1 hym
    change p.eval y / (y ^ 3 - y) = q.eval y + pf y
    rw [h]
    simp [q, D, pf, a, b, c]
    ring
  have hxmem : x ∈ s := ⟨hx0, hx1, hxm⟩
  have hlocal :=
    (Set.EqOn.iteratedDeriv_of_isOpen hEq hs putnam_1992_b4_n) hxmem
  rw [hlocal]
  have hpoly : ContDiffAt ℝ (putnam_1992_b4_n : ℕ) (fun y : ℝ => q.eval y) x := by
    simpa using
      (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) q
        (putnam_1992_b4_n : WithTop ℕ∞)).contDiffAt
  have hpfrac : ContDiffAt ℝ (putnam_1992_b4_n : ℕ)
      pf x := by
    have h0 : ContDiffAt ℝ (putnam_1992_b4_n : ℕ) (fun y : ℝ => y⁻¹) x := by
      fun_prop (disch := assumption)
    have h1 : ContDiffAt ℝ (putnam_1992_b4_n : ℕ) (fun y : ℝ => (y - 1)⁻¹) x := by
      fun_prop (disch := assumption)
    have hm : ContDiffAt ℝ (putnam_1992_b4_n : ℕ) (fun y : ℝ => (y + 1)⁻¹) x := by
      fun_prop (disch := assumption)
    simpa [pf, a, b, c, Pi.add_apply, smul_eq_mul] using
      (((ContDiffAt.const_smul (-p.eval 0) h0).add
        (ContDiffAt.const_smul (p.eval 1 / 2) h1)).add
        (ContDiffAt.const_smul (p.eval (-1) / 2) hm))
  have hsum :
      iteratedDeriv putnam_1992_b4_n (fun y : ℝ => q.eval y + pf y) x =
        iteratedDeriv putnam_1992_b4_n (fun y : ℝ => q.eval y) x +
          iteratedDeriv putnam_1992_b4_n pf x := by
    exact iteratedDeriv_fun_add hpoly hpfrac
  have hqzero :
      iteratedDeriv putnam_1992_b4_n (fun y : ℝ => q.eval y) x = 0 := by
    simpa using congrFun (putnam_1992_b4_iteratedDeriv_polynomial_zero hqdeg) x
  have hpfder :
      iteratedDeriv putnam_1992_b4_n pf x =
        ((putnam_1992_b4_n.factorial : ℕ) : ℝ) *
          (a * x ^ (-1993 : ℤ) + b * (x - 1) ^ (-1993 : ℤ) +
            c * (x + 1) ^ (-1993 : ℤ)) := by
    simpa [pf, a, b, c] using
      putnam_1992_b4_pfrac_iteratedDeriv_away a b c x hx0 hx1 hxm
  have hnumden :
      (putnam_1992_b4_num a b c).eval x / putnam_1992_b4_den.eval x =
        ((putnam_1992_b4_n.factorial : ℕ) : ℝ) *
          (a * x ^ (-1993 : ℤ) + b * (x - 1) ^ (-1993 : ℤ) +
            c * (x + 1) ^ (-1993 : ℤ)) :=
    putnam_1992_b4_num_div_den_eval_away a b c x hx0 hx1 hxm
  calc
    iteratedDeriv putnam_1992_b4_n (fun y : ℝ => q.eval y + pf y) x
        = iteratedDeriv putnam_1992_b4_n (fun y : ℝ => q.eval y) x +
            iteratedDeriv putnam_1992_b4_n pf x := hsum
    _ = ((putnam_1992_b4_n.factorial : ℕ) : ℝ) *
          (a * x ^ (-1993 : ℤ) + b * (x - 1) ^ (-1993 : ℤ) +
            c * (x + 1) ^ (-1993 : ℤ)) := by
          rw [hqzero, zero_add, hpfder]
    _ = (putnam_1992_b4_num a b c).eval x / putnam_1992_b4_den.eval x := hnumden.symm

private lemma putnam_1992_b4_lower_bound
    (IsValid : Polynomial ℝ → Prop)
    (pair : Polynomial ℝ → Polynomial ℝ → Prop)
    (IsValid_def : ∀ p, IsValid p ↔
      p ≠ 0 ∧ p.degree < 1992 ∧ IsCoprime p (X ^ 3 - X))
    (hpair : ∀ p f, pair p f ↔
      ∃ g : Polynomial ℝ,
        iteratedDeriv 1992 (fun x ↦ p.eval x / (x ^ 3 - x)) =
          fun x ↦ f.eval x / g.eval x)
    {k : ℕ}
    (hkmem : k ∈ {k : ℕ | ∃ p f, IsValid p ∧ pair p f ∧ k = f.degree}) :
    3984 ≤ k := by
  rcases hkmem with ⟨p, f, hpvalid, hpf, hkdeg⟩
  rcases (IsValid_def p).mp hpvalid with ⟨_hpne, hpdeg, hcop⟩
  let a : ℝ := -p.eval 0
  let b : ℝ := p.eval 1 / 2
  let c : ℝ := p.eval (-1) / 2
  have hpdeg' : p.degree < (putnam_1992_b4_n : WithBot ℕ) := by
    simpa [putnam_1992_b4_n] using hpdeg
  have hp0 : p.eval 0 ≠ 0 :=
    putnam_1992_b4_eval_ne_zero_of_isCoprime (by norm_num) hcop
  have hp1 : p.eval 1 ≠ 0 :=
    putnam_1992_b4_eval_ne_zero_of_isCoprime (by norm_num) hcop
  have hpm : p.eval (-1) ≠ 0 :=
    putnam_1992_b4_eval_ne_zero_of_isCoprime (by norm_num) hcop
  have ha : a ≠ 0 := by
    dsimp [a]
    exact neg_ne_zero.mpr hp0
  have hb : b ≠ 0 := by
    dsimp [b]
    exact div_ne_zero hp1 (by norm_num)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero hpm (by norm_num)
  have hnum_ne : putnam_1992_b4_num a b c ≠ 0 := by
    have hdeg := putnam_1992_b4_num_natDegree_ge_3984 (a := a) (b := b) (c := c) hb
    intro hzero
    rw [hzero, Polynomial.natDegree_zero] at hdeg
    norm_num at hdeg
  have hnumcop : IsCoprime (putnam_1992_b4_num a b c) putnam_1992_b4_den :=
    putnam_1992_b4_num_isCoprime_den ha hb hc
  rcases (hpair p f).mp hpf with ⟨g, hg⟩
  have hdiv : putnam_1992_b4_num a b c ∣ f := by
    refine polynomial_dvd_left_of_ratfun_eq_on_den
      (S := g)
      putnam_1992_b4_den_ne_zero hnum_ne hnumcop ?_
    intro x hdenx
    rcases putnam_1992_b4_poles_of_den_eval_ne_zero hdenx with ⟨hx0, hx1, hxm⟩
    have hder :=
      putnam_1992_b4_derivative_formula_away p hpdeg' hx0 hx1 hxm
    have hfun := congrFun hg x
    change iteratedDeriv putnam_1992_b4_n
        (fun y : ℝ => p.eval y / (y ^ 3 - y)) x =
      f.eval x / g.eval x at hfun
    rw [hder] at hfun
    simpa [a, b, c] using hfun
  exact putnam_1992_b4_degree_ge_of_num_dvd (a := a) (b := b) (c := c)
    (f := f) (k := k) hb hdiv hkdeg

abbrev putnam_1992_b4_solution : ℕ := 3984
-- 3984
/--
Let $p(x)$ be a nonzero polynomial of degree less than $1992$ having no nonconstant factor in common with $x^3 - x$. Let
\[
\frac{d^{1992}}{dx^{1992}} \left( \frac{p(x)}{x^3 - x} \right) = \frac{f(x)}{g(x)}
\]
for polynomials $f(x)$ and $g(x)$. Find the smallest possible degree of $f(x)$.
-/
theorem putnam_1992_b4
  (IsValid : Polynomial ℝ → Prop)
  (pair : Polynomial ℝ → Polynomial ℝ → Prop)
  (IsValid_def : ∀ p, IsValid p ↔ p ≠ 0 ∧ p.degree < 1992 ∧ IsCoprime p (X ^ 3 - X))
  (hpair : ∀ p f, pair p f ↔ ∃ g : Polynomial ℝ, iteratedDeriv 1992 (fun x ↦ p.eval x / (x ^ 3 - x)) = fun x ↦ f.eval x / g.eval x) :
  IsLeast {k : ℕ | ∃ p f, IsValid p ∧ pair p f ∧ k = f.degree} putnam_1992_b4_solution :=
by
  let p : Polynomial ℝ := C (2 : ℝ)
  let f : Polynomial ℝ := putnam_1992_b4_num (-2) 1 1
  have hpdeg : p.degree < (putnam_1992_b4_n : WithBot ℕ) := by
    dsimp [p, putnam_1992_b4_n]
    rw [Polynomial.degree_C (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hpvalid : IsValid p := by
    rw [IsValid_def]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [p]
      exact Polynomial.C_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)
    · dsimp [p]
      rw [Polynomial.degree_C (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    · dsimp [p]
      refine ⟨C ((2 : ℝ)⁻¹), 0, ?_⟩
      rw [zero_mul, add_zero, ← Polynomial.C_mul]
      norm_num
  have hpair_witness : pair p f := by
    rw [hpair]
    refine ⟨putnam_1992_b4_den, ?_⟩
    funext x
    by_cases hx0 : x = 0
    · subst x
      dsimp [p, f]
      rw [putnam_1992_b4_const_two_iteratedDeriv_1992_zero]
      rw [putnam_1992_b4_den_eval]
      simp
    · by_cases hx1 : x = 1
      · subst x
        dsimp [p, f]
        rw [putnam_1992_b4_const_two_iteratedDeriv_1992_one]
        rw [putnam_1992_b4_den_eval]
        simp
      · by_cases hxm : x = -1
        · subst x
          dsimp [p, f]
          rw [putnam_1992_b4_const_two_iteratedDeriv_1992_neg_one]
          rw [putnam_1992_b4_den_eval]
          simp
        · have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
          have hxm' : x + 1 ≠ 0 := by
            intro h
            exact hxm (by linarith)
          have hder := putnam_1992_b4_derivative_formula_away p hpdeg hx0 hx1' hxm'
          dsimp [p, f] at hder ⊢
          simpa using hder
  refine ⟨?_, ?_⟩
  · refine ⟨p, f, hpvalid, hpair_witness, ?_⟩
    unfold putnam_1992_b4_solution
    dsimp [f]
    exact putnam_1992_b4_num_neg_two_one_one_degree.symm
  · intro k hk
    exact putnam_1992_b4_lower_bound IsValid pair IsValid_def hpair hk
