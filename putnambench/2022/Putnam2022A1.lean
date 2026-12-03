import Mathlib

open Polynomial Filter

noncomputable section

private def putnam_2022_a1_h (a x : ℝ) : ℝ :=
  Real.log (1 + x ^ 2) - a * x

private def putnam_2022_a1_rm (a : ℝ) : ℝ :=
  (1 - √(1 - a ^ 2)) / a

private def putnam_2022_a1_rp (a : ℝ) : ℝ :=
  (1 + √(1 - a ^ 2)) / a

private lemma putnam_2022_a1_line_iff_h (a b x : ℝ) :
    (a * x + b = Real.log (1 + x ^ 2)) ↔ putnam_2022_a1_h a x = b := by
  unfold putnam_2022_a1_h
  constructor <;> intro hx <;> linarith

private lemma putnam_2022_a1_hasDerivAt_h (a x : ℝ) :
    HasDerivAt (fun y : ℝ => putnam_2022_a1_h a y)
      (2 * x / (1 + x ^ 2) - a) x := by
  unfold putnam_2022_a1_h
  have hpos : 0 < 1 + x ^ 2 := by positivity
  convert (((hasDerivAt_const (x := x) (c := (1 : ℝ))).add
    ((hasDerivAt_id x).pow 2)).log hpos.ne').sub
    ((hasDerivAt_const (x := x) (c := a)).mul (hasDerivAt_id x)) using 1
  simp only [Pi.add_apply, Pi.pow_apply, id_eq]
  ring_nf

private lemma putnam_2022_a1_deriv_h (a x : ℝ) :
    deriv (fun y : ℝ => putnam_2022_a1_h a y) x =
      2 * x / (1 + x ^ 2) - a :=
  (putnam_2022_a1_hasDerivAt_h a x).deriv

private lemma putnam_2022_a1_continuous_h (a : ℝ) :
    Continuous fun x : ℝ => putnam_2022_a1_h a x := by
  unfold putnam_2022_a1_h
  exact ((continuous_const.add (continuous_id.pow 2)).log
    (fun x => (ne_of_gt (show 0 < 1 + x ^ 2 by positivity)))).sub
    (continuous_const.mul continuous_id)

private lemma putnam_2022_a1_unique_line_iff_unique_h (a b : ℝ) :
    (∃! x : ℝ, a * x + b = Real.log (1 + x ^ 2)) ↔
      ∃! x : ℝ, putnam_2022_a1_h a x = b := by
  apply existsUnique_congr
  intro x
  exact putnam_2022_a1_line_iff_h a b x

private lemma putnam_2022_a1_unique_h_zero (b : ℝ) :
    (∃! x : ℝ, putnam_2022_a1_h 0 x = b) ↔ b = 0 := by
  constructor
  · rintro ⟨x, hx, huniq⟩
    have hneg : putnam_2022_a1_h 0 (-x) = b := by
      simpa [putnam_2022_a1_h] using hx
    have hxneg : x = -x := (huniq (-x) hneg).symm
    have hx0 : x = 0 := by linarith
    subst x
    simpa [putnam_2022_a1_h] using hx.symm
  · intro hb
    subst b
    refine ⟨0, by simp [putnam_2022_a1_h], ?_⟩
    intro y hy
    have hlog : Real.log (1 + y ^ 2) = 0 := by
      simpa [putnam_2022_a1_h] using hy
    have hone : 1 + y ^ 2 = 1 := by
      have hpos : 0 < 1 + y ^ 2 := by positivity
      exact Real.eq_one_of_pos_of_log_eq_zero hpos hlog
    have hy2 : y ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hy2

private lemma putnam_2022_a1_existsUnique_of_exists_le_ge
    {f : ℝ → ℝ} (hf : Continuous f) (hinj : Function.Injective f) {b : ℝ}
    (hle : ∃ x : ℝ, f x ≤ b) (hge : ∃ x : ℝ, b ≤ f x) :
    ∃! x : ℝ, f x = b := by
  rcases hle with ⟨x, hx⟩
  rcases hge with ⟨y, hy⟩
  rcases intermediate_value_univ x y hf ⟨hx, hy⟩ with ⟨z, hz⟩
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hinj (hw.trans hz.symm)

private lemma putnam_2022_a1_slope_le_one (x : ℝ) :
    2 * x / (1 + x ^ 2) ≤ 1 := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg (x - 1)]

private lemma putnam_2022_a1_neg_one_le_slope (x : ℝ) :
    -1 ≤ 2 * x / (1 + x ^ 2) := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg (x + 1)]

private lemma putnam_2022_a1_slope_lt_one_of_ne {x : ℝ} (hx : x ≠ 1) :
    2 * x / (1 + x ^ 2) < 1 := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  rw [div_lt_iff₀ hden]
  have hs : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  nlinarith

private lemma putnam_2022_a1_strictAnti_h_of_one_lt {a : ℝ} (ha : 1 < a) :
    StrictAnti fun x : ℝ => putnam_2022_a1_h a x := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [putnam_2022_a1_deriv_h]
  have hs := putnam_2022_a1_slope_le_one x
  linarith

private lemma putnam_2022_a1_strictMono_h_of_lt_neg_one {a : ℝ} (ha : a < -1) :
    StrictMono fun x : ℝ => putnam_2022_a1_h a x := by
  apply strictMono_of_deriv_pos
  intro x
  rw [putnam_2022_a1_deriv_h]
  have hs := putnam_2022_a1_neg_one_le_slope x
  linarith

private lemma putnam_2022_a1_strictAnti_h_one :
    StrictAnti fun x : ℝ => putnam_2022_a1_h 1 x := by
  have hleft : StrictAntiOn (fun x : ℝ => putnam_2022_a1_h 1 x) (Set.Iic 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic (1 : ℝ))
    · exact (putnam_2022_a1_continuous_h 1).continuousOn
    · intro x hx
      rw [interior_Iic] at hx
      rw [putnam_2022_a1_deriv_h]
      have hxlt : x < 1 := by simpa using hx
      have hs := putnam_2022_a1_slope_lt_one_of_ne (x := x) (by linarith)
      linarith
  have hright : StrictAntiOn (fun x : ℝ => putnam_2022_a1_h 1 x) (Set.Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ))
    · exact (putnam_2022_a1_continuous_h 1).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [putnam_2022_a1_deriv_h]
      have hxgt : 1 < x := by simpa using hx
      have hs := putnam_2022_a1_slope_lt_one_of_ne (x := x) (by linarith)
      linarith
  intro x y hxy
  by_cases hy : y ≤ 1
  · exact hleft (show x ∈ Set.Iic (1 : ℝ) by exact le_trans hxy.le hy) (by exact hy) hxy
  · by_cases hx : 1 ≤ x
    · exact hright hx (show y ∈ Set.Ici (1 : ℝ) by exact le_trans hx hxy.le) hxy
    · have hxlt : x < 1 := lt_of_not_ge hx
      have hygt : 1 < y := lt_of_not_ge hy
      have h1x : putnam_2022_a1_h 1 1 < putnam_2022_a1_h 1 x :=
        hleft (show x ∈ Set.Iic (1 : ℝ) by exact hxlt.le) (by simp) hxlt
      have hy1 : putnam_2022_a1_h 1 y < putnam_2022_a1_h 1 1 :=
        hright (by simp) (show y ∈ Set.Ici (1 : ℝ) by exact hygt.le) hygt
      linarith

private lemma putnam_2022_a1_strictMono_h_neg_one :
    StrictMono fun x : ℝ => putnam_2022_a1_h (-1) x := by
  intro x y hxy
  have hneg : -y < -x := neg_lt_neg hxy
  have hanti := putnam_2022_a1_strictAnti_h_one hneg
  simpa [putnam_2022_a1_h, mul_comm, mul_left_comm, mul_assoc] using hanti

private lemma putnam_2022_a1_exp_dominates_linear {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => a * Real.exp t - 2 * t - Real.log 2)
      Filter.atTop Filter.atTop := by
  rw [tendsto_atTop]
  intro B
  have hquot : ∀ᶠ t : ℝ in atTop,
      (3 : ℝ) ≤ (a * Real.exp t + 0) / t ^ (1 : ℕ) :=
    (Real.tendsto_mul_exp_add_div_pow_atTop a 0 1 ha).eventually_ge_atTop 3
  filter_upwards [hquot, eventually_ge_atTop (max 1 (B + Real.log 2))] with t hq ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 (B + Real.log 2)) ht)
  have hq' : (3 : ℝ) ≤ (a * Real.exp t) / t := by
    simpa [pow_one] using hq
  have h3 : 3 * t ≤ a * Real.exp t := (le_div_iff₀ htpos).mp hq'
  have hB : B + Real.log 2 ≤ t := le_trans (le_max_right 1 (B + Real.log 2)) ht
  linarith

private lemma putnam_2022_a1_log_one_add_exp_sq_le (t : ℝ) (ht : 0 ≤ t) :
    Real.log (1 + (Real.exp t) ^ 2) ≤ Real.log 2 + 2 * t := by
  have hsq : (Real.exp t) ^ 2 = Real.exp (2 * t) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hone : 1 ≤ Real.exp (2 * t) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have harg : 1 + (Real.exp t) ^ 2 ≤ 2 * Real.exp (2 * t) := by
    rw [hsq]
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < 1 + (Real.exp t) ^ 2) harg
  have hmul : Real.log (2 * Real.exp (2 * t)) = Real.log 2 + 2 * t := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero (2 * t)),
      Real.log_exp]
  exact hlog.trans_eq hmul

private lemma putnam_2022_a1_exists_h_le_of_pos {a b : ℝ} (ha : 0 < a) :
    ∃ x : ℝ, putnam_2022_a1_h a x ≤ b := by
  have htail := (putnam_2022_a1_exp_dominates_linear ha).eventually_ge_atTop (-b)
  rcases (htail.and (eventually_ge_atTop (0 : ℝ))).exists with ⟨t, ht, ht0⟩
  refine ⟨Real.exp t, ?_⟩
  have hlog := putnam_2022_a1_log_one_add_exp_sq_le t ht0
  unfold putnam_2022_a1_h
  nlinarith

private lemma putnam_2022_a1_exists_h_le_of_pos_ge {a b C : ℝ} (ha : 0 < a) :
    ∃ x : ℝ, C ≤ x ∧ putnam_2022_a1_h a x ≤ b := by
  have htail := (putnam_2022_a1_exp_dominates_linear ha).eventually_ge_atTop (-b)
  have hexp := Real.tendsto_exp_atTop.eventually_ge_atTop C
  rcases (htail.and ((eventually_ge_atTop (0 : ℝ)).and hexp)).exists with
    ⟨t, ht, ht0, hC⟩
  refine ⟨Real.exp t, hC, ?_⟩
  have hlog := putnam_2022_a1_log_one_add_exp_sq_le t ht0
  unfold putnam_2022_a1_h
  nlinarith

private lemma putnam_2022_a1_exists_le_h_of_pos {a b : ℝ} (ha : 0 < a) :
    ∃ x : ℝ, b ≤ putnam_2022_a1_h a x := by
  have htail : Filter.Tendsto (fun t : ℝ => a * Real.exp t) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop ha
  rcases (htail.eventually_ge_atTop b).exists with ⟨t, ht⟩
  refine ⟨-Real.exp t, ?_⟩
  have hlog_nonneg : 0 ≤ Real.log (1 + (-Real.exp t) ^ 2) := by
    apply Real.log_nonneg
    nlinarith [sq_nonneg (-Real.exp t)]
  unfold putnam_2022_a1_h
  nlinarith

private lemma putnam_2022_a1_exists_le_h_of_pos_le {a b C : ℝ} (ha : 0 < a) :
    ∃ x : ℝ, x ≤ C ∧ b ≤ putnam_2022_a1_h a x := by
  have htail : Filter.Tendsto (fun t : ℝ => a * Real.exp t) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop ha
  have hexp := Real.tendsto_exp_atTop.eventually_ge_atTop (-C)
  rcases ((htail.eventually_ge_atTop b).and hexp).exists with ⟨t, ht, hC⟩
  refine ⟨-Real.exp t, by linarith, ?_⟩
  have hlog_nonneg : 0 ≤ Real.log (1 + (-Real.exp t) ^ 2) := by
    apply Real.log_nonneg
    nlinarith [sq_nonneg (-Real.exp t)]
  unfold putnam_2022_a1_h
  nlinarith


private lemma putnam_2022_a1_exists_h_le_of_neg {a b : ℝ} (ha : a < 0) :
    ∃ x : ℝ, putnam_2022_a1_h a x ≤ b := by
  rcases putnam_2022_a1_exists_h_le_of_pos (a := -a) (b := b) (neg_pos.mpr ha) with ⟨y, hy⟩
  refine ⟨-y, ?_⟩
  simpa [putnam_2022_a1_h, sq, mul_comm, mul_left_comm, mul_assoc] using hy

private lemma putnam_2022_a1_exists_le_h_of_neg {a b : ℝ} (ha : a < 0) :
    ∃ x : ℝ, b ≤ putnam_2022_a1_h a x := by
  rcases putnam_2022_a1_exists_le_h_of_pos (a := -a) (b := b) (neg_pos.mpr ha) with ⟨y, hy⟩
  refine ⟨-y, ?_⟩
  simpa [putnam_2022_a1_h, sq, mul_comm, mul_left_comm, mul_assoc] using hy

private lemma putnam_2022_a1_exists_h_le_of_neg_le {a b C : ℝ} (ha : a < 0) :
    ∃ x : ℝ, x ≤ C ∧ putnam_2022_a1_h a x ≤ b := by
  rcases putnam_2022_a1_exists_h_le_of_pos_ge (a := -a) (b := b) (C := -C)
      (neg_pos.mpr ha) with ⟨y, hyC, hy⟩
  refine ⟨-y, by linarith, ?_⟩
  simpa [putnam_2022_a1_h, sq, mul_comm, mul_left_comm, mul_assoc] using hy

private lemma putnam_2022_a1_exists_le_h_of_neg_ge {a b C : ℝ} (ha : a < 0) :
    ∃ x : ℝ, C ≤ x ∧ b ≤ putnam_2022_a1_h a x := by
  rcases putnam_2022_a1_exists_le_h_of_pos_le (a := -a) (b := b) (C := -C)
      (neg_pos.mpr ha) with ⟨y, hyC, hy⟩
  refine ⟨-y, by linarith, ?_⟩
  simpa [putnam_2022_a1_h, sq, mul_comm, mul_left_comm, mul_assoc] using hy

private lemma putnam_2022_a1_unique_h_of_one_le_abs {a b : ℝ} (ha : 1 ≤ |a|) :
    ∃! x : ℝ, putnam_2022_a1_h a x = b := by
  have hcases : 1 ≤ a ∨ a ≤ -1 := by
    rw [le_abs] at ha
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (by linarith)
  rcases hcases with hapos | haneg
  · by_cases hgt : 1 < a
    · exact putnam_2022_a1_existsUnique_of_exists_le_ge
        (putnam_2022_a1_continuous_h a)
        (putnam_2022_a1_strictAnti_h_of_one_lt hgt).injective
        (putnam_2022_a1_exists_h_le_of_pos (b := b) (lt_trans zero_lt_one hgt))
        (putnam_2022_a1_exists_le_h_of_pos (b := b) (lt_trans zero_lt_one hgt))
    · have haeq : a = 1 := le_antisymm (le_of_not_gt hgt) hapos
      subst a
      exact putnam_2022_a1_existsUnique_of_exists_le_ge
        (putnam_2022_a1_continuous_h 1)
        putnam_2022_a1_strictAnti_h_one.injective
        (putnam_2022_a1_exists_h_le_of_pos (a := 1) (b := b) zero_lt_one)
        (putnam_2022_a1_exists_le_h_of_pos (a := 1) (b := b) zero_lt_one)
  · by_cases hlt : a < -1
    · exact putnam_2022_a1_existsUnique_of_exists_le_ge
        (putnam_2022_a1_continuous_h a)
        (putnam_2022_a1_strictMono_h_of_lt_neg_one hlt).injective
        (putnam_2022_a1_exists_h_le_of_neg (b := b) (lt_trans hlt (by norm_num)))
        (putnam_2022_a1_exists_le_h_of_neg (b := b) (lt_trans hlt (by norm_num)))
    · have haeq : a = -1 := le_antisymm haneg (le_of_not_gt hlt)
      subst a
      exact putnam_2022_a1_existsUnique_of_exists_le_ge
        (putnam_2022_a1_continuous_h (-1))
        putnam_2022_a1_strictMono_h_neg_one.injective
        (putnam_2022_a1_exists_h_le_of_neg (a := -1) (b := b) (by norm_num))
        (putnam_2022_a1_exists_le_h_of_neg (a := -1) (b := b) (by norm_num))

private lemma putnam_2022_a1_sqrt_sq_of_abs_lt_one {a : ℝ} (ha : |a| < 1) :
    (√(1 - a ^ 2)) ^ 2 = 1 - a ^ 2 := by
  exact Real.sq_sqrt (by
    have hsq : a ^ 2 < 1 := by
      rwa [sq_lt_one_iff_abs_lt_one]
    nlinarith)

private lemma putnam_2022_a1_deriv_h_factor {a x : ℝ} (ha0 : a ≠ 0) (ha : |a| < 1) :
    deriv (fun y : ℝ => putnam_2022_a1_h a y) x =
      -a * (x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a) / (1 + x ^ 2) := by
  rw [putnam_2022_a1_deriv_h]
  unfold putnam_2022_a1_rm putnam_2022_a1_rp
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp [ha0, hden]
  ring_nf
  rw [putnam_2022_a1_sqrt_sq_of_abs_lt_one ha]
  ring

private lemma putnam_2022_a1_sqrt_pos_of_abs_lt_one {a : ℝ} (ha : |a| < 1) :
    0 < √(1 - a ^ 2) := by
  apply Real.sqrt_pos.2
  have hsq : a ^ 2 < 1 := by
    rwa [sq_lt_one_iff_abs_lt_one]
  linarith

private lemma putnam_2022_a1_rm_lt_rp_of_pos {a : ℝ} (ha0 : 0 < a) (ha : |a| < 1) :
    putnam_2022_a1_rm a < putnam_2022_a1_rp a := by
  unfold putnam_2022_a1_rm putnam_2022_a1_rp
  rw [div_lt_div_iff_of_pos_right ha0]
  have hs := putnam_2022_a1_sqrt_pos_of_abs_lt_one ha
  linarith

private lemma putnam_2022_a1_rp_lt_rm_of_neg {a : ℝ} (ha0 : a < 0) (ha : |a| < 1) :
    putnam_2022_a1_rp a < putnam_2022_a1_rm a := by
  unfold putnam_2022_a1_rm putnam_2022_a1_rp
  rw [div_lt_div_right_of_neg ha0]
  have hs := putnam_2022_a1_sqrt_pos_of_abs_lt_one ha
  linarith

private lemma putnam_2022_a1_strictAntiOn_left_of_pos {a : ℝ} (ha0 : 0 < a) (ha : |a| < 1) :
    StrictAntiOn (fun x : ℝ => putnam_2022_a1_h a x) (Set.Iic (putnam_2022_a1_rm a)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic (putnam_2022_a1_rm a))
  · exact (putnam_2022_a1_continuous_h a).continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    rw [putnam_2022_a1_deriv_h_factor (ne_of_gt ha0) ha]
    have hxlt : x < putnam_2022_a1_rm a := by simpa using hx
    have horder := putnam_2022_a1_rm_lt_rp_of_pos ha0 ha
    have h1 : x - putnam_2022_a1_rm a < 0 := by linarith
    have h2 : x - putnam_2022_a1_rp a < 0 := by linarith
    have hprod : 0 < (x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a) :=
      mul_pos_of_neg_of_neg h1 h2
    have hnum : -a * ((x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a)) < 0 := by
      have hnega : -a < 0 := by linarith
      exact mul_neg_of_neg_of_pos hnega hprod
    exact div_neg_of_neg_of_pos (by simpa [mul_assoc] using hnum) (by positivity)

private lemma putnam_2022_a1_strictMonoOn_middle_of_pos {a : ℝ} (ha0 : 0 < a) (ha : |a| < 1) :
    StrictMonoOn (fun x : ℝ => putnam_2022_a1_h a x)
      (Set.Icc (putnam_2022_a1_rm a) (putnam_2022_a1_rp a)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (putnam_2022_a1_rm a) (putnam_2022_a1_rp a))
  · exact (putnam_2022_a1_continuous_h a).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [putnam_2022_a1_deriv_h_factor (ne_of_gt ha0) ha]
    have hxmem : x ∈ Set.Ioo (putnam_2022_a1_rm a) (putnam_2022_a1_rp a) := by simpa using hx
    have h1 : 0 < x - putnam_2022_a1_rm a := by linarith [hxmem.1]
    have h2 : x - putnam_2022_a1_rp a < 0 := by linarith [hxmem.2]
    have hprod : (x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a) < 0 :=
      mul_neg_of_pos_of_neg h1 h2
    have hnum : 0 < -a * ((x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a)) := by
      have hnega : -a < 0 := by linarith
      exact mul_pos_of_neg_of_neg hnega hprod
    exact div_pos (by simpa [mul_assoc] using hnum) (by positivity)

private lemma putnam_2022_a1_strictAntiOn_right_of_pos {a : ℝ} (ha0 : 0 < a) (ha : |a| < 1) :
    StrictAntiOn (fun x : ℝ => putnam_2022_a1_h a x) (Set.Ici (putnam_2022_a1_rp a)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (putnam_2022_a1_rp a))
  · exact (putnam_2022_a1_continuous_h a).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [putnam_2022_a1_deriv_h_factor (ne_of_gt ha0) ha]
    have hxgt : putnam_2022_a1_rp a < x := by simpa using hx
    have horder := putnam_2022_a1_rm_lt_rp_of_pos ha0 ha
    have h1 : 0 < x - putnam_2022_a1_rm a := by linarith
    have h2 : 0 < x - putnam_2022_a1_rp a := by linarith
    have hprod : 0 < (x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a) :=
      mul_pos h1 h2
    have hnum : -a * ((x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a)) < 0 := by
      have hnega : -a < 0 := by linarith
      exact mul_neg_of_neg_of_pos hnega hprod
    exact div_neg_of_neg_of_pos (by simpa [mul_assoc] using hnum) (by positivity)

private lemma putnam_2022_a1_strictMonoOn_left_of_neg {a : ℝ} (ha0 : a < 0) (ha : |a| < 1) :
    StrictMonoOn (fun x : ℝ => putnam_2022_a1_h a x) (Set.Iic (putnam_2022_a1_rp a)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic (putnam_2022_a1_rp a))
  · exact (putnam_2022_a1_continuous_h a).continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    rw [putnam_2022_a1_deriv_h_factor (ne_of_lt ha0) ha]
    have hxlt : x < putnam_2022_a1_rp a := by simpa using hx
    have horder := putnam_2022_a1_rp_lt_rm_of_neg ha0 ha
    have h1 : x - putnam_2022_a1_rm a < 0 := by linarith
    have h2 : x - putnam_2022_a1_rp a < 0 := by linarith
    have hprod : 0 < (x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a) :=
      mul_pos_of_neg_of_neg h1 h2
    have hnum : 0 < -a * ((x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a)) := by
      have hposa : 0 < -a := by linarith
      exact mul_pos hposa hprod
    exact div_pos (by simpa [mul_assoc] using hnum) (by positivity)

private lemma putnam_2022_a1_strictAntiOn_middle_of_neg {a : ℝ} (ha0 : a < 0) (ha : |a| < 1) :
    StrictAntiOn (fun x : ℝ => putnam_2022_a1_h a x)
      (Set.Icc (putnam_2022_a1_rp a) (putnam_2022_a1_rm a)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (putnam_2022_a1_rp a) (putnam_2022_a1_rm a))
  · exact (putnam_2022_a1_continuous_h a).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [putnam_2022_a1_deriv_h_factor (ne_of_lt ha0) ha]
    have hxmem : x ∈ Set.Ioo (putnam_2022_a1_rp a) (putnam_2022_a1_rm a) := by simpa using hx
    have h1 : x - putnam_2022_a1_rm a < 0 := by linarith [hxmem.2]
    have h2 : 0 < x - putnam_2022_a1_rp a := by linarith [hxmem.1]
    have hprod : (x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a) < 0 :=
      mul_neg_of_neg_of_pos h1 h2
    have hnum : -a * ((x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a)) < 0 := by
      have hposa : 0 < -a := by linarith
      exact mul_neg_of_pos_of_neg hposa hprod
    exact div_neg_of_neg_of_pos (by simpa [mul_assoc] using hnum) (by positivity)

private lemma putnam_2022_a1_strictMonoOn_right_of_neg {a : ℝ} (ha0 : a < 0) (ha : |a| < 1) :
    StrictMonoOn (fun x : ℝ => putnam_2022_a1_h a x) (Set.Ici (putnam_2022_a1_rm a)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (putnam_2022_a1_rm a))
  · exact (putnam_2022_a1_continuous_h a).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [putnam_2022_a1_deriv_h_factor (ne_of_lt ha0) ha]
    have hxgt : putnam_2022_a1_rm a < x := by simpa using hx
    have horder := putnam_2022_a1_rp_lt_rm_of_neg ha0 ha
    have h1 : 0 < x - putnam_2022_a1_rm a := by linarith
    have h2 : 0 < x - putnam_2022_a1_rp a := by linarith
    have hprod : 0 < (x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a) :=
      mul_pos h1 h2
    have hnum : 0 < -a * ((x - putnam_2022_a1_rm a) * (x - putnam_2022_a1_rp a)) := by
      have hposa : 0 < -a := by linarith
      exact mul_pos hposa hprod
    exact div_pos (by simpa [mul_assoc] using hnum) (by positivity)

private lemma putnam_2022_a1_h_rm_le_of_le_rp_pos {a x : ℝ}
    (ha0 : 0 < a) (ha : |a| < 1) (hx : x ≤ putnam_2022_a1_rp a) :
    putnam_2022_a1_h a (putnam_2022_a1_rm a) ≤ putnam_2022_a1_h a x := by
  have hleft := putnam_2022_a1_strictAntiOn_left_of_pos ha0 ha
  have hmid := putnam_2022_a1_strictMonoOn_middle_of_pos ha0 ha
  have horder := putnam_2022_a1_rm_lt_rp_of_pos ha0 ha
  by_cases hxr : x < putnam_2022_a1_rm a
  · exact le_of_lt (hleft (show x ∈ Set.Iic (putnam_2022_a1_rm a) by exact hxr.le)
      (by simp) hxr)
  · have hrmle : putnam_2022_a1_rm a ≤ x := le_of_not_gt hxr
    by_cases heq : x = putnam_2022_a1_rm a
    · subst x
      exact le_rfl
    · have hrmlt : putnam_2022_a1_rm a < x := lt_of_le_of_ne hrmle (Ne.symm heq)
      exact le_of_lt (hmid
        (show putnam_2022_a1_rm a ∈ Set.Icc (putnam_2022_a1_rm a) (putnam_2022_a1_rp a) by
          exact ⟨le_rfl, horder.le⟩)
        (show x ∈ Set.Icc (putnam_2022_a1_rm a) (putnam_2022_a1_rp a) by
          exact ⟨hrmle, hx⟩)
        hrmlt)

private lemma putnam_2022_a1_h_le_rp_of_rm_le_pos {a x : ℝ}
    (ha0 : 0 < a) (ha : |a| < 1) (hx : putnam_2022_a1_rm a ≤ x) :
    putnam_2022_a1_h a x ≤ putnam_2022_a1_h a (putnam_2022_a1_rp a) := by
  have hmid := putnam_2022_a1_strictMonoOn_middle_of_pos ha0 ha
  have hright := putnam_2022_a1_strictAntiOn_right_of_pos ha0 ha
  have horder := putnam_2022_a1_rm_lt_rp_of_pos ha0 ha
  by_cases hxr : x ≤ putnam_2022_a1_rp a
  · by_cases heq : x = putnam_2022_a1_rp a
    · subst x
      exact le_rfl
    · have hxlt : x < putnam_2022_a1_rp a := lt_of_le_of_ne hxr heq
      exact le_of_lt (hmid
        (show x ∈ Set.Icc (putnam_2022_a1_rm a) (putnam_2022_a1_rp a) by exact ⟨hx, hxr⟩)
        (show putnam_2022_a1_rp a ∈ Set.Icc (putnam_2022_a1_rm a) (putnam_2022_a1_rp a) by
          exact ⟨horder.le, le_rfl⟩)
        hxlt)
  · have hrplt : putnam_2022_a1_rp a < x := lt_of_not_ge hxr
    exact le_of_lt (hright
      (show putnam_2022_a1_rp a ∈ Set.Ici (putnam_2022_a1_rp a) by simp)
      (show x ∈ Set.Ici (putnam_2022_a1_rp a) by exact hrplt.le)
      hrplt)

private lemma putnam_2022_a1_unique_h_pos_lt_one_iff {a b : ℝ}
    (ha0 : 0 < a) (ha : |a| < 1) :
    (∃! x : ℝ, putnam_2022_a1_h a x = b) ↔
      b < putnam_2022_a1_h a (putnam_2022_a1_rm a) ∨
      b > putnam_2022_a1_h a (putnam_2022_a1_rp a) := by
  let rm := putnam_2022_a1_rm a
  let rp := putnam_2022_a1_rp a
  have horder : rm < rp := by
    simpa [rm, rp] using putnam_2022_a1_rm_lt_rp_of_pos ha0 ha
  have hleft := putnam_2022_a1_strictAntiOn_left_of_pos ha0 ha
  have hmid := putnam_2022_a1_strictMonoOn_middle_of_pos ha0 ha
  have hright := putnam_2022_a1_strictAntiOn_right_of_pos ha0 ha
  have hminmax : putnam_2022_a1_h a rm < putnam_2022_a1_h a rp := by
    simpa [rm, rp] using hmid
      (show rm ∈ Set.Icc rm rp by exact ⟨le_rfl, horder.le⟩)
      (show rp ∈ Set.Icc rm rp by exact ⟨horder.le, le_rfl⟩)
      horder
  constructor
  · intro huniq
    by_contra hnot
    push_neg at hnot
    have hbmin : putnam_2022_a1_h a rm ≤ b := hnot.1
    have hbmax : b ≤ putnam_2022_a1_h a rp := hnot.2
    by_cases hb_min : b = putnam_2022_a1_h a rm
    · rcases putnam_2022_a1_exists_h_le_of_pos_ge (a := a) (b := b) (C := rp) ha0 with
        ⟨y, hyrp, hyb⟩
      have hbrp : b ≤ putnam_2022_a1_h a rp := by linarith
      rcases intermediate_value_Icc' hyrp (putnam_2022_a1_continuous_h a).continuousOn
          ⟨hyb, hbrp⟩ with ⟨z, hzmem, hz⟩
      rcases huniq with ⟨u, hu, huniq'⟩
      have hrm_root : putnam_2022_a1_h a rm = b := hb_min.symm
      have hz_eq_rm : z = rm := huniq' z hz |>.trans (huniq' rm hrm_root).symm
      have hz_ge_rp : rp ≤ z := hzmem.1
      linarith
    · by_cases hb_max : b = putnam_2022_a1_h a rp
      · rcases putnam_2022_a1_exists_le_h_of_pos_le (a := a) (b := b) (C := rm) ha0 with
          ⟨y, hyrm, hby⟩
        have hrm_le_b : putnam_2022_a1_h a rm ≤ b := by linarith
        rcases intermediate_value_Icc' hyrm (putnam_2022_a1_continuous_h a).continuousOn
            ⟨hrm_le_b, hby⟩ with ⟨z, hzmem, hz⟩
        rcases huniq with ⟨u, hu, huniq'⟩
        have hrp_root : putnam_2022_a1_h a rp = b := hb_max.symm
        have hz_eq_rp : z = rp := huniq' z hz |>.trans (huniq' rp hrp_root).symm
        have hz_le_rm : z ≤ rm := hzmem.2
        linarith
      · rcases putnam_2022_a1_exists_le_h_of_pos_le (a := a) (b := b) (C := rm) ha0 with
          ⟨yl, hyl, hbyl⟩
        rcases putnam_2022_a1_exists_h_le_of_pos_ge (a := a) (b := b) (C := rp) ha0 with
          ⟨yr, hyr, hyrb⟩
        rcases intermediate_value_Icc' hyl (putnam_2022_a1_continuous_h a).continuousOn
            ⟨hbmin, hbyl⟩ with ⟨zl, hzlmem, hzl⟩
        rcases intermediate_value_Icc' hyr (putnam_2022_a1_continuous_h a).continuousOn
            ⟨hyrb, hbmax⟩ with ⟨zr, hzrmem, hzr⟩
        rcases huniq with ⟨u, hu, huniq'⟩
        have hzeq : zl = zr := (huniq' zl hzl).trans (huniq' zr hzr).symm
        have hzl_le_rm : zl ≤ rm := hzlmem.2
        have hrp_le_zr : rp ≤ zr := hzrmem.1
        linarith
  · intro hout
    rcases hout with hb | hb
    · rcases putnam_2022_a1_exists_h_le_of_pos_ge (a := a) (b := b) (C := rp) ha0 with
        ⟨y, hyrp, hyb⟩
      have hbrp : b ≤ putnam_2022_a1_h a rp := by linarith
      rcases intermediate_value_Icc' hyrp (putnam_2022_a1_continuous_h a).continuousOn
          ⟨hyb, hbrp⟩ with ⟨z, hzmem, hz⟩
      refine ⟨z, hz, ?_⟩
      intro w hw
      have hrpw : rp < w := by
        by_contra hnot
        have hwle : w ≤ rp := le_of_not_gt hnot
        have hminle : putnam_2022_a1_h a rm ≤ putnam_2022_a1_h a w := by
          simpa [rm, rp] using putnam_2022_a1_h_rm_le_of_le_rp_pos ha0 ha hwle
        linarith
      exact (hright.injOn hzmem.1 hrpw.le (hz.trans hw.symm)).symm
    · rcases putnam_2022_a1_exists_le_h_of_pos_le (a := a) (b := b) (C := rm) ha0 with
        ⟨y, hyrm, hby⟩
      have hrmb : putnam_2022_a1_h a rm ≤ b := by linarith
      rcases intermediate_value_Icc' hyrm (putnam_2022_a1_continuous_h a).continuousOn
          ⟨hrmb, hby⟩ with ⟨z, hzmem, hz⟩
      refine ⟨z, hz, ?_⟩
      intro w hw
      have hwrm : w < rm := by
        by_contra hnot
        have hrmle : rm ≤ w := le_of_not_gt hnot
        have hlemax : putnam_2022_a1_h a w ≤ putnam_2022_a1_h a rp := by
          simpa [rm, rp] using putnam_2022_a1_h_le_rp_of_rm_le_pos ha0 ha hrmle
        linarith
      exact hleft.injOn hwrm.le hzmem.2 (hw.trans hz.symm)

private lemma putnam_2022_a1_h_rm_le_of_rp_le_neg {a x : ℝ}
    (ha0 : a < 0) (ha : |a| < 1) (hx : putnam_2022_a1_rp a ≤ x) :
    putnam_2022_a1_h a (putnam_2022_a1_rm a) ≤ putnam_2022_a1_h a x := by
  have hmid := putnam_2022_a1_strictAntiOn_middle_of_neg ha0 ha
  have hright := putnam_2022_a1_strictMonoOn_right_of_neg ha0 ha
  have horder := putnam_2022_a1_rp_lt_rm_of_neg ha0 ha
  by_cases hxr : x ≤ putnam_2022_a1_rm a
  · by_cases heq : x = putnam_2022_a1_rm a
    · subst x
      exact le_rfl
    · have hxlt : x < putnam_2022_a1_rm a := lt_of_le_of_ne hxr heq
      exact le_of_lt (hmid
        (show x ∈ Set.Icc (putnam_2022_a1_rp a) (putnam_2022_a1_rm a) by exact ⟨hx, hxr⟩)
        (show putnam_2022_a1_rm a ∈ Set.Icc (putnam_2022_a1_rp a) (putnam_2022_a1_rm a) by
          exact ⟨horder.le, le_rfl⟩)
        hxlt)
  · have hrmlt : putnam_2022_a1_rm a < x := lt_of_not_ge hxr
    exact le_of_lt (hright
      (show putnam_2022_a1_rm a ∈ Set.Ici (putnam_2022_a1_rm a) by simp)
      (show x ∈ Set.Ici (putnam_2022_a1_rm a) by exact hrmlt.le)
      hrmlt)

private lemma putnam_2022_a1_h_le_rp_of_le_rm_neg {a x : ℝ}
    (ha0 : a < 0) (ha : |a| < 1) (hx : x ≤ putnam_2022_a1_rm a) :
    putnam_2022_a1_h a x ≤ putnam_2022_a1_h a (putnam_2022_a1_rp a) := by
  have hleft := putnam_2022_a1_strictMonoOn_left_of_neg ha0 ha
  have hmid := putnam_2022_a1_strictAntiOn_middle_of_neg ha0 ha
  have horder := putnam_2022_a1_rp_lt_rm_of_neg ha0 ha
  by_cases hxr : x < putnam_2022_a1_rp a
  · exact le_of_lt (hleft
      (show x ∈ Set.Iic (putnam_2022_a1_rp a) by exact hxr.le)
      (show putnam_2022_a1_rp a ∈ Set.Iic (putnam_2022_a1_rp a) by simp)
      hxr)
  · have hrple : putnam_2022_a1_rp a ≤ x := le_of_not_gt hxr
    by_cases heq : x = putnam_2022_a1_rp a
    · subst x
      exact le_rfl
    · have hrplt : putnam_2022_a1_rp a < x := lt_of_le_of_ne hrple (Ne.symm heq)
      exact le_of_lt (hmid
        (show putnam_2022_a1_rp a ∈ Set.Icc (putnam_2022_a1_rp a) (putnam_2022_a1_rm a) by
          exact ⟨le_rfl, horder.le⟩)
        (show x ∈ Set.Icc (putnam_2022_a1_rp a) (putnam_2022_a1_rm a) by
          exact ⟨hrple, hx⟩)
        hrplt)

private lemma putnam_2022_a1_unique_h_neg_lt_one_iff {a b : ℝ}
    (ha0 : a < 0) (ha : |a| < 1) :
    (∃! x : ℝ, putnam_2022_a1_h a x = b) ↔
      b < putnam_2022_a1_h a (putnam_2022_a1_rm a) ∨
      b > putnam_2022_a1_h a (putnam_2022_a1_rp a) := by
  let rm := putnam_2022_a1_rm a
  let rp := putnam_2022_a1_rp a
  have horder : rp < rm := by
    simpa [rm, rp] using putnam_2022_a1_rp_lt_rm_of_neg ha0 ha
  have hleft := putnam_2022_a1_strictMonoOn_left_of_neg ha0 ha
  have hmid := putnam_2022_a1_strictAntiOn_middle_of_neg ha0 ha
  have hright := putnam_2022_a1_strictMonoOn_right_of_neg ha0 ha
  have hminmax : putnam_2022_a1_h a rm < putnam_2022_a1_h a rp := by
    simpa [rm, rp] using hmid
      (show rp ∈ Set.Icc rp rm by exact ⟨le_rfl, horder.le⟩)
      (show rm ∈ Set.Icc rp rm by exact ⟨horder.le, le_rfl⟩)
      horder
  constructor
  · intro huniq
    by_contra hnot
    push_neg at hnot
    have hbmin : putnam_2022_a1_h a rm ≤ b := hnot.1
    have hbmax : b ≤ putnam_2022_a1_h a rp := hnot.2
    by_cases hb_min : b = putnam_2022_a1_h a rm
    · rcases putnam_2022_a1_exists_h_le_of_neg_le (a := a) (b := b) (C := rp) ha0 with
        ⟨y, hyrp, hyb⟩
      have hbrp : b ≤ putnam_2022_a1_h a rp := by linarith
      rcases intermediate_value_Icc hyrp (putnam_2022_a1_continuous_h a).continuousOn
          ⟨hyb, hbrp⟩ with ⟨z, hzmem, hz⟩
      rcases huniq with ⟨u, hu, huniq'⟩
      have hrm_root : putnam_2022_a1_h a rm = b := hb_min.symm
      have hz_eq_rm : z = rm := huniq' z hz |>.trans (huniq' rm hrm_root).symm
      have hz_le_rp : z ≤ rp := hzmem.2
      linarith
    · by_cases hb_max : b = putnam_2022_a1_h a rp
      · rcases putnam_2022_a1_exists_le_h_of_neg_ge (a := a) (b := b) (C := rm) ha0 with
          ⟨y, hyrm, hby⟩
        have hrm_le_b : putnam_2022_a1_h a rm ≤ b := by linarith
        rcases intermediate_value_Icc hyrm (putnam_2022_a1_continuous_h a).continuousOn
            ⟨hrm_le_b, hby⟩ with ⟨z, hzmem, hz⟩
        rcases huniq with ⟨u, hu, huniq'⟩
        have hrp_root : putnam_2022_a1_h a rp = b := hb_max.symm
        have hz_eq_rp : z = rp := huniq' z hz |>.trans (huniq' rp hrp_root).symm
        have hrm_le_z : rm ≤ z := hzmem.1
        linarith
      · rcases putnam_2022_a1_exists_h_le_of_neg_le (a := a) (b := b) (C := rp) ha0 with
          ⟨yl, hyl, hylb⟩
        rcases putnam_2022_a1_exists_le_h_of_neg_ge (a := a) (b := b) (C := rm) ha0 with
          ⟨yr, hyr, hbyr⟩
        rcases intermediate_value_Icc hyl (putnam_2022_a1_continuous_h a).continuousOn
            ⟨hylb, hbmax⟩ with ⟨zl, hzlmem, hzl⟩
        rcases intermediate_value_Icc hyr (putnam_2022_a1_continuous_h a).continuousOn
            ⟨hbmin, hbyr⟩ with ⟨zr, hzrmem, hzr⟩
        rcases huniq with ⟨u, hu, huniq'⟩
        have hzeq : zl = zr := (huniq' zl hzl).trans (huniq' zr hzr).symm
        have hzl_le_rp : zl ≤ rp := hzlmem.2
        have hrm_le_zr : rm ≤ zr := hzrmem.1
        linarith
  · intro hout
    rcases hout with hb | hb
    · rcases putnam_2022_a1_exists_h_le_of_neg_le (a := a) (b := b) (C := rp) ha0 with
        ⟨y, hyrp, hyb⟩
      have hbrp : b ≤ putnam_2022_a1_h a rp := by linarith
      rcases intermediate_value_Icc hyrp (putnam_2022_a1_continuous_h a).continuousOn
          ⟨hyb, hbrp⟩ with ⟨z, hzmem, hz⟩
      refine ⟨z, hz, ?_⟩
      intro w hw
      have hwrp : w < rp := by
        by_contra hnot
        have hrple : rp ≤ w := le_of_not_gt hnot
        have hminle : putnam_2022_a1_h a rm ≤ putnam_2022_a1_h a w := by
          simpa [rm, rp] using putnam_2022_a1_h_rm_le_of_rp_le_neg ha0 ha hrple
        linarith
      exact hleft.injOn hwrp.le hzmem.2 (hw.trans hz.symm)
    · rcases putnam_2022_a1_exists_le_h_of_neg_ge (a := a) (b := b) (C := rm) ha0 with
        ⟨y, hyrm, hby⟩
      have hrmb : putnam_2022_a1_h a rm ≤ b := by linarith
      rcases intermediate_value_Icc hyrm (putnam_2022_a1_continuous_h a).continuousOn
          ⟨hrmb, hby⟩ with ⟨z, hzmem, hz⟩
      refine ⟨z, hz, ?_⟩
      intro w hw
      have hrmw : rm < w := by
        by_contra hnot
        have hwle : w ≤ rm := le_of_not_gt hnot
        have hlemax : putnam_2022_a1_h a w ≤ putnam_2022_a1_h a rp := by
          simpa [rm, rp] using putnam_2022_a1_h_le_rp_of_le_rm_neg ha0 ha hwle
        linarith
      exact (hright.injOn hzmem.1 hrmw.le (hz.trans hw.symm)).symm

abbrev putnam_2022_a1_solution : Set (ℝ × ℝ) :=
  {(a, b) | (a = 0 ∧ b = 0) ∨ 1 ≤ |a| ∨
    (0 < |a| ∧ |a| < 1 ∧
      letI rm := (1 - √(1 - a ^ 2)) / a
      letI rp := (1 + √(1 - a ^ 2)) / a
      (b < Real.log (1 + rm ^ 2) - a * rm ∨
       b > Real.log (1 + rp ^ 2) - a * rp))}
-- {(a, b) | (a = 0 ∧ b = 0) ∨ 1 ≤ |a| ∨ (0 < |a| ∧ |a| < 1 ∧ letI rm := (1 - √(1 - a ^ 2)) / a; letI rp := (1 + √(1 - a ^ 2)) / a; (b < Real.log (1 + rm ^ 2) - a * rm ∨ b > Real.log (1 + rp ^ 2) - a * rp))}
/--
Determine all ordered pairs of real numbers $(a,b)$ such that the line $y = ax+b$ intersects the curve $y = \ln(1+x^2)$ in exactly one point.
-/
theorem putnam_2022_a1
: {(a, b) | ∃! x : ℝ, a * x + b = Real.log (1 + x^2)} = putnam_2022_a1_solution :=
by
  ext p
  rcases p with ⟨a, b⟩
  simp only [Set.mem_setOf_eq]
  rw [putnam_2022_a1_unique_line_iff_unique_h]
  by_cases ha_zero : a = 0
  · subst a
    simp [putnam_2022_a1_unique_h_zero]
  · by_cases hlarge : 1 ≤ |a|
    · constructor
      · intro _
        exact Or.inr (Or.inl hlarge)
      · intro _
        exact putnam_2022_a1_unique_h_of_one_le_abs hlarge
    · have hlt : |a| < 1 := lt_of_not_ge hlarge
      have habspos : 0 < |a| := abs_pos.mpr ha_zero
      rcases lt_trichotomy a 0 with haneg | hazero | hapos
      · have hshape := putnam_2022_a1_unique_h_neg_lt_one_iff (a := a) (b := b) haneg hlt
        simpa [ha_zero, hlarge, habspos, hlt, putnam_2022_a1_rm, putnam_2022_a1_rp] using hshape
      · exact (ha_zero hazero).elim
      · have hshape := putnam_2022_a1_unique_h_pos_lt_one_iff (a := a) (b := b) hapos hlt
        simpa [ha_zero, hlarge, habspos, hlt, putnam_2022_a1_rm, putnam_2022_a1_rp] using hshape
