import Mathlib

open Filter Topology Metric

private lemma putnam_1999_b4_iteratedDeriv_two_comp_neg (f : ℝ → ℝ) (a : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => f (-t)) (-a) = iteratedDeriv 2 f a := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ]
  simp only [iteratedDeriv_one]
  have hderivF : deriv (fun t : ℝ => f (-t)) = fun t => -deriv f (-t) := by
    funext t
    rw [deriv_comp_neg]
  rw [hderivF]
  change deriv (-(fun t : ℝ => deriv f (-t))) (-a) = iteratedDeriv (1 + 1) f a
  rw [deriv.neg]
  rw [deriv_comp_neg]
  simp only [neg_neg]
  rw [iteratedDeriv_succ]
  simp only [iteratedDeriv_one]

private lemma putnam_1999_b4_iteratedDeriv_three_comp_neg (f : ℝ → ℝ) (y : ℝ) :
    iteratedDeriv 3 (fun t : ℝ => f (-t)) y = -iteratedDeriv 3 f (-y) := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ]
  have htwo : iteratedDeriv 2 (fun t : ℝ => f (-t)) =
      fun t => iteratedDeriv 2 f (-t) := by
    funext t
    have h := putnam_1999_b4_iteratedDeriv_two_comp_neg f (-t)
    simpa using h
  rw [htwo]
  rw [deriv_comp_neg]
  simp only [iteratedDeriv_succ]

private lemma putnam_1999_b4_deriv_deriv_comp_neg (f : ℝ → ℝ) (a : ℝ) :
    deriv (fun t : ℝ => deriv f (-t)) (-a) = -iteratedDeriv 2 f a := by
  rw [deriv_comp_neg]
  ring_nf
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ]
  simp only [iteratedDeriv_one]

private lemma putnam_1999_b4_taylorWithinEval_two
    (F : ℝ → ℝ) (a h : ℝ) (hh : 0 < h) (hF : ContDiffAt ℝ 2 F a) :
    taylorWithinEval F 2 (Set.Icc a (a + h)) a (a + h) =
      F a + h * deriv F a + h ^ 2 / 2 * iteratedDeriv 2 F a := by
  have hI : UniqueDiffOn ℝ (Set.Icc a (a + h)) := uniqueDiffOn_Icc (by linarith)
  have ha : a ∈ Set.Icc a (a + h) := by constructor <;> linarith
  have hdw : derivWithin F (Set.Icc a (a + h)) a = deriv F a := by
    rw [derivWithin, deriv]
    rw [fderivWithin_eq_fderiv (hI.uniqueDiffWithinAt ha)
      (hF.differentiableAt (by norm_num))]
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ]
  rw [hdw]
  rw [iteratedDerivWithin_eq_iteratedDeriv (n := 2) hI hF ha]
  norm_num [iteratedDeriv_zero, iteratedDeriv_one]
  ring_nf
  simp

private lemma putnam_1999_b4_taylorWithinEval_one
    (F : ℝ → ℝ) (a h : ℝ) (hh : 0 < h) (hF : ContDiffAt ℝ 1 F a) :
    taylorWithinEval F 1 (Set.Icc a (a + h)) a (a + h) =
      F a + h * deriv F a := by
  have hI : UniqueDiffOn ℝ (Set.Icc a (a + h)) := uniqueDiffOn_Icc (by linarith)
  have ha : a ∈ Set.Icc a (a + h) := by constructor <;> linarith
  have hdw : derivWithin F (Set.Icc a (a + h)) a = deriv F a := by
    rw [derivWithin, deriv]
    rw [fderivWithin_eq_fderiv (hI.uniqueDiffWithinAt ha)
      (hF.differentiableAt (by norm_num))]
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ]
  rw [hdw]
  norm_num [iteratedDeriv_zero, iteratedDeriv_one]

private lemma putnam_1999_b4_lower_bound
    (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (hpos0 : ∀ x : ℝ, 0 < f x)
    (hpos3 : ∀ x : ℝ, 0 < iteratedDeriv 3 f x)
    (a h : ℝ) (hh : 0 < h) :
    2 * (h * deriv f a - f a) / h ^ 2 < iteratedDeriv 2 f a := by
  let F : ℝ → ℝ := fun t => f (-t)
  have hF : ContDiff ℝ 3 F := by
    simpa [F, Function.comp_def] using hf.comp (contDiff_neg (𝕜 := ℝ) (F := ℝ))
  have hx : -a < -a + h := by linarith
  obtain ⟨y, _hy, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := F) (x₀ := -a) (x := -a + h)
      (n := 2) hx.ne hF.contDiffOn
  rw [Set.uIcc_of_le hx.le] at hTaylor
  rw [Set.uIoo_of_lt hx] at _hy
  have hEval := putnam_1999_b4_taylorWithinEval_two F (-a) h hh
    ((hF.contDiffAt).of_le (by norm_num))
  have hrem_neg :
      iteratedDeriv 3 F y * ((-a + h) - (-a)) ^ (2 + 1) /
        ((2 + 1).factorial : ℝ) < 0 := by
    have hthird : iteratedDeriv 3 F y = -iteratedDeriv 3 f (-y) := by
      simpa [F] using putnam_1999_b4_iteratedDeriv_three_comp_neg f y
    have hthird_neg : iteratedDeriv 3 F y < 0 := by
      rw [hthird]
      exact neg_neg_of_pos (hpos3 (-y))
    have hhpow : 0 < ((-a + h) - (-a)) ^ (2 + 1) /
        ((2 + 1).factorial : ℝ) := by
      norm_num
      nlinarith [hh, sq_pos_of_pos hh]
    nlinarith
  have hlt_taylor : F (-a + h) < taylorWithinEval F 2 (Set.Icc (-a) (-a + h)) (-a) (-a + h) := by
    have hsub : F (-a + h) -
        taylorWithinEval F 2 (Set.Icc (-a) (-a + h)) (-a) (-a + h) < 0 := by
      rw [hTaylor]
      exact hrem_neg
    linarith
  have htaylor_pos : 0 < taylorWithinEval F 2 (Set.Icc (-a) (-a + h)) (-a) (-a + h) := by
    have hFx : 0 < F (-a + h) := by
      convert hpos0 (a - h) using 1
      simp [F]
      ring_nf
    exact lt_trans hFx hlt_taylor
  have hquad_pos : 0 < f a - h * deriv f a + h ^ 2 / 2 * iteratedDeriv 2 f a := by
    have htaylor_pos' := htaylor_pos
    rw [hEval] at htaylor_pos'
    have hderivF : deriv F (-a) = -deriv f a := by
      simp [F, deriv_comp_neg]
    have htwoF : iteratedDeriv 2 F (-a) = iteratedDeriv 2 f a := by
      simpa [F] using putnam_1999_b4_iteratedDeriv_two_comp_neg f a
    simp [F, hderivF, htwoF] at htaylor_pos'
    linarith
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  field_simp [hh2.ne']
  nlinarith

private lemma putnam_1999_b4_upper_bound
    (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (hderiv_pos : ∀ x : ℝ, 0 < deriv f x)
    (hle : ∀ x : ℝ, iteratedDeriv 3 f x ≤ f x)
    (hmono : Monotone f)
    (a k : ℝ) (hk : 0 < k) :
    iteratedDeriv 2 f a < deriv f a / k + k / 2 * f a := by
  let G : ℝ → ℝ := fun t => deriv f (-t)
  have hdf : ContDiff ℝ 2 (deriv f) := by
    simpa using (hf.deriv' : ContDiff ℝ 2 (deriv f))
  have hG : ContDiff ℝ 2 G := by
    simpa [G, Function.comp_def] using hdf.comp (contDiff_neg (𝕜 := ℝ) (F := ℝ))
  have hx : -a < -a + k := by linarith
  obtain ⟨y, hy, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := G) (x₀ := -a) (x := -a + k)
      (n := 1) hx.ne hG.contDiffOn
  rw [Set.uIcc_of_le hx.le] at hTaylor
  rw [Set.uIoo_of_lt hx] at hy
  have hEval := putnam_1999_b4_taylorWithinEval_one G (-a) k hk
    ((hG.contDiffAt).of_le (by norm_num))
  have hrem_le :
      iteratedDeriv 2 G y * ((-a + k) - (-a)) ^ (1 + 1) /
        ((1 + 1).factorial : ℝ) ≤
        f a * k ^ 2 / 2 := by
    have hthird : iteratedDeriv 2 G y = iteratedDeriv 3 f (-y) := by
      have h := putnam_1999_b4_iteratedDeriv_two_comp_neg (deriv f) (-y)
      simpa [G, iteratedDeriv_succ] using h
    have hya : -y ≤ a := by
      rcases hy with ⟨hy1, _⟩
      linarith
    have hbase : iteratedDeriv 2 G y ≤ f a := by
      rw [hthird]
      exact (hle (-y)).trans (hmono hya)
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hbase) (sq_nonneg k)]
  have hle_taylor : G (-a + k) ≤
      taylorWithinEval G 1 (Set.Icc (-a) (-a + k)) (-a) (-a + k) + f a * k ^ 2 / 2 := by
    have hsub : G (-a + k) -
        taylorWithinEval G 1 (Set.Icc (-a) (-a + k)) (-a) (-a + k) ≤
          f a * k ^ 2 / 2 := by
      rw [hTaylor]
      exact hrem_le
    linarith
  have hpos_left : 0 < G (-a + k) := by
    convert hderiv_pos (a - k) using 1
    simp [G]
    ring_nf
  have hquad_pos :
      0 < deriv f a - k * iteratedDeriv 2 f a + f a * k ^ 2 / 2 := by
    have hTpos :
        0 < taylorWithinEval G 1 (Set.Icc (-a) (-a + k)) (-a) (-a + k) +
          f a * k ^ 2 / 2 := lt_of_lt_of_le hpos_left hle_taylor
    rw [hEval] at hTpos
    have hderivG : deriv G (-a) = -iteratedDeriv 2 f a := by
      simpa [G] using putnam_1999_b4_deriv_deriv_comp_neg f a
    simp [G, hderivG] at hTpos
    linarith
  have hk_ne : k ≠ 0 := ne_of_gt hk
  field_simp [hk_ne]
  nlinarith

/--
Let $f$ be a real function with a continuous third derivative such that $f(x), f'(x), f''(x), f'''(x)$ are positive for all $x$.  Suppose that $f'''(x)\leq f(x)$ for all $x$.  Show that $f'(x)<2f(x)$ for all $x$.
-/
theorem putnam_1999_b4
(f : ℝ → ℝ)
(hf : ContDiff ℝ 3 f)
(hpos: ∀ n ≤ 3, ∀ x : ℝ, iteratedDeriv n f x > 0)
(hle : ∀ x : ℝ, iteratedDeriv 3 f x ≤ f x)
: ∀ x : ℝ, deriv f x < 2 * (f x) :=
by
  have hpos0 : ∀ x : ℝ, 0 < f x := by
    intro x
    simpa [iteratedDeriv_zero] using hpos 0 (by norm_num) x
  have hderiv_pos : ∀ x : ℝ, 0 < deriv f x := by
    intro x
    simpa [iteratedDeriv_one] using hpos 1 (by norm_num) x
  have hpos3 : ∀ x : ℝ, 0 < iteratedDeriv 3 f x := by
    intro x
    exact hpos 3 (by norm_num) x
  have hmono : Monotone f := (strictMono_of_deriv_pos hderiv_pos).monotone
  intro x
  let A : ℝ := f x
  let B : ℝ := deriv f x
  let C : ℝ := iteratedDeriv 2 f x
  let r : ℝ := B / A
  have hA : 0 < A := by simpa [A] using hpos0 x
  have hB : 0 < B := by simpa [B] using hderiv_pos x
  have hr : 0 < r := div_pos hB hA
  have hB_eq : B = r * A := by
    dsimp [r]
    field_simp [hA.ne']
  have hlower_raw := putnam_1999_b4_lower_bound f hf hpos0 hpos3 x (2 / r)
    (div_pos (by norm_num) hr)
  have hlower : A * r ^ 2 / 2 < C := by
    have hcalc : 2 * ((2 / r) * deriv f x - f x) / (2 / r) ^ 2 =
        f x * r ^ 2 / 2 := by
      dsimp [A, B] at hB_eq
      rw [hB_eq]
      field_simp [hr.ne']
      ring_nf
    simpa [A, B, C, hcalc] using hlower_raw
  have hupper_raw := putnam_1999_b4_upper_bound f hf hderiv_pos hle hmono x r hr
  have hupper : C < A + r / 2 * A := by
    have hcalc : deriv f x / r + r / 2 * f x = f x + r / 2 * f x := by
      dsimp [A, B] at hB_eq
      rw [hB_eq]
      field_simp [hr.ne']
    simpa [A, C, hcalc] using hupper_raw
  have hineq : A * r ^ 2 / 2 < A + r / 2 * A := lt_trans hlower hupper
  have hrlt : r < 2 := by
    have hnorm : r ^ 2 < 2 + r := by
      nlinarith [hineq, hA]
    have hfac : (r - 2) * (r + 1) < 0 := by
      nlinarith
    have hr1 : 0 < r + 1 := by nlinarith
    by_contra hnot
    have hge : 0 ≤ r - 2 := by linarith
    have hprod_nonneg : 0 ≤ (r - 2) * (r + 1) := mul_nonneg hge (le_of_lt hr1)
    linarith
  have hmain : B < 2 * A := by
    calc
      B = r * A := hB_eq
      _ < 2 * A := mul_lt_mul_of_pos_right hrlt hA
  simpa [A, B] using hmain
