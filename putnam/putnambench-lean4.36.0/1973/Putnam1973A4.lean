import Mathlib

open Nat Set MeasureTheory Topology Filter

abbrev putnam_1973_a4_solution : ℕ := 3
-- 3

noncomputable def putnam_1973_a4_phi (x : ℝ) : ℝ :=
  Real.log (1 + x ^ 2) - x * Real.log 2

lemma putnam_1973_a4_phi_zero : putnam_1973_a4_phi 0 = 0 := by
  norm_num [putnam_1973_a4_phi]

lemma putnam_1973_a4_phi_one : putnam_1973_a4_phi 1 = 0 := by
  norm_num [putnam_1973_a4_phi]

lemma putnam_1973_a4_phi_continuous : Continuous putnam_1973_a4_phi := by
  unfold putnam_1973_a4_phi
  apply Continuous.sub
  · apply Continuous.log
    · fun_prop
    · intro x
      nlinarith [sq_nonneg x]
  · exact continuous_id.mul continuous_const

lemma putnam_1973_a4_phi_deriv (x : ℝ) :
    deriv putnam_1973_a4_phi x = (2 * x) / (1 + x ^ 2) - Real.log 2 := by
  have hpos : 0 < 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hinner : DifferentiableAt ℝ (fun x : ℝ => 1 + x ^ 2) x := by fun_prop
  unfold putnam_1973_a4_phi
  rw [deriv_fun_sub]
  · rw [deriv.log hinner hpos.ne']
    rw [deriv_const_add]
    rw [deriv_fun_pow differentiableAt_fun_id 2]
    rw [deriv_mul_const_field]
    rw [deriv_id'']
    ring
  · exact hinner.log hpos.ne'
  · fun_prop

lemma putnam_1973_a4_phi_deriv_aux_deriv (x : ℝ) :
    deriv (fun x : ℝ => (2 * x) / (1 + x ^ 2) - Real.log 2) x =
      2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
  have hne : 1 + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg x]
  have hden : DifferentiableAt ℝ (fun x : ℝ => 1 + x ^ 2) x := by fun_prop
  have hnum : DifferentiableAt ℝ (fun x : ℝ => 2 * x) x := by fun_prop
  have hquot : DifferentiableAt ℝ (fun x : ℝ => (2 * x) / (1 + x ^ 2)) x := by
    exact hnum.div hden hne
  rw [deriv_fun_sub hquot (differentiableAt_const (c := Real.log 2))]
  rw [deriv_fun_div hnum hden hne]
  rw [deriv_const_mul 2 differentiableAt_fun_id]
  rw [deriv_const_add]
  rw [deriv_fun_pow differentiableAt_fun_id 2]
  rw [deriv_const x (Real.log 2)]
  simp only [deriv_id'']
  field_simp [hne]
  ring

lemma putnam_1973_a4_phi_deriv2 (x : ℝ) :
    deriv^[2] putnam_1973_a4_phi x = 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
  have hderivfun : deriv putnam_1973_a4_phi =
      fun x : ℝ => (2 * x) / (1 + x ^ 2) - Real.log 2 := by
    funext y
    exact putnam_1973_a4_phi_deriv y
  calc
    deriv^[2] putnam_1973_a4_phi x = deriv (deriv putnam_1973_a4_phi) x := by rfl
    _ = deriv (fun x : ℝ => (2 * x) / (1 + x ^ 2) - Real.log 2) x := by rw [hderivfun]
    _ = 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 :=
      putnam_1973_a4_phi_deriv_aux_deriv x

lemma putnam_1973_a4_phi_strictConvex_Icc01 :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) putnam_1973_a4_phi := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
    putnam_1973_a4_phi_continuous.continuousOn ?_
  intro x hx
  rw [putnam_1973_a4_phi_deriv2]
  rw [interior_Icc] at hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hx2 : x ^ 2 < 1 := by nlinarith [sq_nonneg x, sq_nonneg (x - 1)]
  have hnum : 0 < 2 * (1 - x ^ 2) := by nlinarith
  have hden : 0 < (1 + x ^ 2) ^ 2 := sq_pos_of_ne_zero (by nlinarith [sq_nonneg x])
  exact div_pos hnum hden

lemma putnam_1973_a4_phi_strictConcave_Ici1 :
    StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) putnam_1973_a4_phi := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 1)
    putnam_1973_a4_phi_continuous.continuousOn ?_
  intro x hx
  rw [putnam_1973_a4_phi_deriv2]
  rw [interior_Ici] at hx
  have hx1 : 1 < x := hx
  have hx2 : 1 < x ^ 2 := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]
  have hnum : 2 * (1 - x ^ 2) < 0 := by nlinarith
  have hden : 0 < (1 + x ^ 2) ^ 2 := sq_pos_of_ne_zero (by nlinarith [sq_nonneg x])
  exact div_neg_of_neg_of_pos hnum hden

lemma putnam_1973_a4_phi_four_pos : 0 < putnam_1973_a4_phi 4 := by
  unfold putnam_1973_a4_phi
  norm_num
  have hlog : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    calc
      Real.log (16 : ℝ) = Real.log ((2 : ℝ) ^ 4) := by norm_num
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlt : Real.log (16 : ℝ) < Real.log (17 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  nlinarith

lemma putnam_1973_a4_phi_five_neg : putnam_1973_a4_phi 5 < 0 := by
  unfold putnam_1973_a4_phi
  norm_num
  have hlog : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    calc
      Real.log (32 : ℝ) = Real.log ((2 : ℝ) ^ 5) := by norm_num
      _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlt : Real.log (26 : ℝ) < Real.log (32 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  nlinarith

lemma putnam_1973_a4_equation_iff_phi_zero (x : ℝ) :
    2 ^ x - 1 - x ^ 2 = 0 ↔ putnam_1973_a4_phi x = 0 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpos : 0 < 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  unfold putnam_1973_a4_phi
  constructor
  · intro hxzero
    have heq : 2 ^ x = 1 + x ^ 2 := by linarith
    have hlog : Real.log (1 + x ^ 2) = Real.log (2 ^ x) := by rw [heq]
    rw [Real.log_rpow h2] at hlog
    linarith
  · intro hphi
    have hlog : Real.log (1 + x ^ 2) = x * Real.log 2 := by linarith
    have heq : 1 + x ^ 2 = 2 ^ x := by
      calc
        1 + x ^ 2 = Real.exp (Real.log (1 + x ^ 2)) := (Real.exp_log hpos).symm
        _ = Real.exp (x * Real.log 2) := by rw [hlog]
        _ = Real.exp (Real.log 2 * x) := by ring_nf
        _ = 2 ^ x := by rw [← Real.rpow_def_of_pos h2]
    linarith

lemma putnam_1973_a4_phi_pos_of_neg {x : ℝ} (hx : x < 0) :
    0 < putnam_1973_a4_phi x := by
  unfold putnam_1973_a4_phi
  have hlog_nonneg : 0 ≤ Real.log (1 + x ^ 2) := by
    apply Real.log_nonneg
    nlinarith [sq_nonneg x]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

lemma putnam_1973_a4_phi_neg_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    putnam_1973_a4_phi x < 0 := by
  have hslope := putnam_1973_a4_phi_strictConvex_Icc01.secant_strict_mono
    (a := (0 : ℝ)) (x := x) (y := 1)
    (by norm_num) ⟨hx0.le, hx1.le⟩ (by norm_num) (ne_of_gt hx0) (by norm_num) hx1
  rw [putnam_1973_a4_phi_zero, putnam_1973_a4_phi_one] at hslope
  have hdiv : putnam_1973_a4_phi x / x < 0 := by simpa using hslope
  have hmul := (div_lt_iff₀ hx0).mp hdiv
  simpa using hmul

lemma putnam_1973_a4_phi_pos_between_one_and_root {c x : ℝ}
    (_hc : c ∈ Set.Ioo (4 : ℝ) 5) (hc0 : putnam_1973_a4_phi c = 0)
    (hx1 : 1 < x) (hxc : x < c) : 0 < putnam_1973_a4_phi x := by
  have hc_gt_one : 1 < c := by linarith [_hc.1]
  have hslope := putnam_1973_a4_phi_strictConcave_Ici1.secant_strict_mono
    (a := (1 : ℝ)) (x := x) (y := c)
    (by norm_num) (by exact hx1.le) (by exact hc_gt_one.le)
    (by linarith) (by linarith) hxc
  rw [putnam_1973_a4_phi_one, hc0] at hslope
  have hdiv : 0 < putnam_1973_a4_phi x / (x - 1) := by simpa using hslope
  have hden : 0 < x - 1 := by linarith
  have hmul := (lt_div_iff₀ hden).mp hdiv
  simpa using hmul

lemma putnam_1973_a4_phi_neg_after_root {c x : ℝ}
    (hc : c ∈ Set.Ioo (4 : ℝ) 5) (hc0 : putnam_1973_a4_phi c = 0)
    (hcx : c < x) : putnam_1973_a4_phi x < 0 := by
  have hc_gt_one : 1 < c := by linarith [hc.1]
  have hx_gt_one : 1 < x := by linarith
  have hslope := putnam_1973_a4_phi_strictConcave_Ici1.secant_strict_mono
    (a := (1 : ℝ)) (x := c) (y := x)
    (by norm_num) (by exact hc_gt_one.le) (by exact hx_gt_one.le)
    (by linarith) (by linarith) hcx
  rw [putnam_1973_a4_phi_one, hc0] at hslope
  have hdiv : putnam_1973_a4_phi x / (x - 1) < 0 := by simpa using hslope
  have hden : 0 < x - 1 := by linarith
  have hmul := (div_lt_iff₀ hden).mp hdiv
  simpa using hmul

lemma putnam_1973_a4_phi_zero_set_eq {c : ℝ}
    (hc : c ∈ Set.Ioo (4 : ℝ) 5) (hc0 : putnam_1973_a4_phi c = 0) :
    {x : ℝ | putnam_1973_a4_phi x = 0} = ({0, 1, c} : Set ℝ) := by
  ext x
  constructor
  · intro hxzero
    change putnam_1973_a4_phi x = 0 at hxzero
    by_cases hneg : x < 0
    · have hpos := putnam_1973_a4_phi_pos_of_neg hneg
      linarith
    have hxnonneg : 0 ≤ x := le_of_not_gt hneg
    by_cases hx_eq0 : x = 0
    · subst x
      simp
    have hxpos : 0 < x := lt_of_le_of_ne hxnonneg (Ne.symm hx_eq0)
    by_cases hx_lt1 : x < 1
    · have hlt := putnam_1973_a4_phi_neg_of_pos_lt_one hxpos hx_lt1
      linarith
    have hxge1 : 1 ≤ x := le_of_not_gt hx_lt1
    by_cases hx_eq1 : x = 1
    · subst x
      simp
    have hxgt1 : 1 < x := lt_of_le_of_ne hxge1 (Ne.symm hx_eq1)
    by_cases hx_ltc : x < c
    · have hpos := putnam_1973_a4_phi_pos_between_one_and_root hc hc0 hxgt1 hx_ltc
      linarith
    have hclex : c ≤ x := le_of_not_gt hx_ltc
    by_cases hx_eqc : x = c
    · subst x
      simp
    have hcltx : c < x := lt_of_le_of_ne hclex (by exact fun h => hx_eqc h.symm)
    have hlt := putnam_1973_a4_phi_neg_after_root hc hc0 hcltx
    linarith
  · intro hxmem
    rcases hxmem with rfl | rfl | rfl
    · exact putnam_1973_a4_phi_zero
    · exact putnam_1973_a4_phi_one
    · exact hc0

/--
How many zeros does the function $f(x) = 2^x - 1 - x^2$ have on the real line?
-/
theorem putnam_1973_a4
(f : ℝ → ℝ)
(hf : f = fun x => 2^x - 1 - x^2)
: putnam_1973_a4_solution = {x : ℝ | f x = 0}.ncard :=
by
  subst f
  obtain ⟨c, hcI, hc0⟩ : ∃ c ∈ Set.Ioo (4 : ℝ) 5, putnam_1973_a4_phi c = 0 := by
    have hcont : ContinuousOn putnam_1973_a4_phi (Set.Icc (4 : ℝ) 5) :=
      putnam_1973_a4_phi_continuous.continuousOn
    have hz : (0 : ℝ) ∈ Set.Ioo (putnam_1973_a4_phi 5) (putnam_1973_a4_phi 4) :=
      ⟨putnam_1973_a4_phi_five_neg, putnam_1973_a4_phi_four_pos⟩
    simpa using (intermediate_value_Ioo' (by norm_num : (4 : ℝ) ≤ 5) hcont hz)
  have hEqSet : {x : ℝ | 2 ^ x - 1 - x ^ 2 = 0} = ({0, 1, c} : Set ℝ) := by
    calc
      {x : ℝ | 2 ^ x - 1 - x ^ 2 = 0} =
          {x : ℝ | putnam_1973_a4_phi x = 0} := by
        ext x
        exact putnam_1973_a4_equation_iff_phi_zero x
      _ = ({0, 1, c} : Set ℝ) := putnam_1973_a4_phi_zero_set_eq hcI hc0
  have hcard : ({0, 1, c} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_eq_three]
    refine ⟨0, 1, c, ?_, ?_, ?_, rfl⟩
    · norm_num
    · linarith [hcI.1]
    · linarith [hcI.1]
  rw [putnam_1973_a4_solution, hEqSet, hcard]
