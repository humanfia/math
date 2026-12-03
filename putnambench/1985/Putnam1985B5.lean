import Mathlib

open Set Filter Topology Real Polynomial Function MeasureTheory

noncomputable section

private def putnam_1985_b5_integrand (t : ℝ) : ℝ :=
  t ^ (-(1 : ℝ) / 2) * exp (-1985 * (t + t ^ (-(1 : ℝ))))

private def putnam_1985_b5_inv_integrand (t : ℝ) : ℝ :=
  t ^ (-(3 : ℝ) / 2) * exp (-1985 * (t + t ^ (-(1 : ℝ))))

private def putnam_1985_b5_change (t : ℝ) : ℝ :=
  sqrt (1985 : ℝ) * (t ^ ((1 : ℝ) / 2) - t ^ (-(1 : ℝ) / 2))

private def putnam_1985_b5_change_deriv (t : ℝ) : ℝ :=
  sqrt (1985 : ℝ) *
    ((1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2))

private def putnam_1985_b5_jac_coeff : ℝ :=
  sqrt (1985 : ℝ) / 2 * exp (3970 : ℝ)

private lemma putnam_1985_b5_change_hasDeriv {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt putnam_1985_b5_change (putnam_1985_b5_change_deriv x) (Ioi 0) x := by
  have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
  have h1 :
      HasDerivAt (fun y : ℝ => y ^ ((1 : ℝ) / 2))
        (((1 : ℝ) / 2) * x ^ (((1 : ℝ) / 2) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0)
  have h2 :
      HasDerivAt (fun y : ℝ => y ^ (-(1 : ℝ) / 2))
        ((-(1 : ℝ) / 2) * x ^ ((-(1 : ℝ) / 2) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0)
  unfold putnam_1985_b5_change putnam_1985_b5_change_deriv
  convert (h1.sub h2).const_mul (sqrt (1985 : ℝ)) |>.hasDerivWithinAt using 1
  ring_nf

private lemma putnam_1985_b5_change_core_eq (x : ℝ) (hx : 0 < x) :
    x ^ ((1 : ℝ) / 2) - x ^ (-(1 : ℝ) / 2) = 2 * sinh (log x / 2) := by
  have h1 : x ^ ((1 : ℝ) / 2) = exp (log x / 2) := by
    rw [Real.rpow_def_of_pos hx]
    ring_nf
  have h2 : x ^ (-(1 : ℝ) / 2) = exp (-(log x / 2)) := by
    rw [Real.rpow_def_of_pos hx]
    ring_nf
  rw [h1, h2, sinh_eq]
  ring

private lemma putnam_1985_b5_change_inj : InjOn putnam_1985_b5_change (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hs : sqrt (1985 : ℝ) ≠ 0 := by positivity
  have hcore :
      x ^ ((1 : ℝ) / 2) - x ^ (-(1 : ℝ) / 2) =
        y ^ ((1 : ℝ) / 2) - y ^ (-(1 : ℝ) / 2) := by
    unfold putnam_1985_b5_change at hxy
    exact mul_left_cancel₀ hs hxy
  have hsinh : sinh (log x / 2) = sinh (log y / 2) := by
    have := hcore
    rw [putnam_1985_b5_change_core_eq x hx, putnam_1985_b5_change_core_eq y hy] at this
    nlinarith
  have hloghalf : log x / 2 = log y / 2 := Real.sinh_injective hsinh
  have hlog : log x = log y := by linarith
  rw [← Real.exp_log hx, ← Real.exp_log hy, hlog]

private lemma putnam_1985_b5_change_surj (x : ℝ) :
    ∃ t ∈ Ioi (0 : ℝ), putnam_1985_b5_change t = x := by
  let u : ℝ := arsinh (x / (2 * sqrt (1985 : ℝ)))
  refine ⟨exp (2 * u), exp_pos _, ?_⟩
  have hs : sqrt (1985 : ℝ) ≠ 0 := by positivity
  have hsexp1 : (exp (2 * u)) ^ ((1 : ℝ) / 2) = exp u := by
    rw [← Real.exp_mul]
    ring_nf
  have hsexp2 : (exp (2 * u)) ^ (-(1 : ℝ) / 2) = exp (-u) := by
    rw [← Real.exp_mul]
    ring_nf
  have hsinh : exp u - exp (-u) = 2 * sinh u := by
    rw [sinh_eq]
    ring
  unfold putnam_1985_b5_change
  rw [hsexp1, hsexp2, hsinh, Real.sinh_arsinh]
  field_simp [u, hs]

private lemma putnam_1985_b5_change_image :
    putnam_1985_b5_change '' Ioi (0 : ℝ) = univ := by
  ext x
  constructor
  · intro hx
    trivial
  · intro hx
    rcases putnam_1985_b5_change_surj x with ⟨t, ht, htx⟩
    exact ⟨t, ht, htx⟩

private lemma putnam_1985_b5_change_sq (t : ℝ) (ht : 0 < t) :
    putnam_1985_b5_change t ^ 2 = (1985 : ℝ) * (t + t ^ (-(1 : ℝ)) - 2) := by
  have hhalf_sq : (t ^ ((1 : ℝ) / 2)) ^ 2 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]
    norm_num
  have hneghalf_sq : (t ^ (-(1 : ℝ) / 2)) ^ 2 = t ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]
    norm_num
  have hmul : t ^ ((1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add ht]
    norm_num
  unfold putnam_1985_b5_change
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1985)]
  nlinarith

private lemma putnam_1985_b5_change_deriv_nonneg (t : ℝ) (ht : 0 < t) :
    0 ≤ putnam_1985_b5_change_deriv t := by
  unfold putnam_1985_b5_change_deriv
  positivity

private lemma putnam_1985_b5_jacobian_integrand_eq {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    |putnam_1985_b5_change_deriv t| • exp (-(putnam_1985_b5_change t)^2) =
      putnam_1985_b5_jac_coeff •
        (putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t) := by
  change |putnam_1985_b5_change_deriv t| * exp (-(putnam_1985_b5_change t)^2) =
    putnam_1985_b5_jac_coeff *
      (putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t)
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hs : |putnam_1985_b5_change_deriv t| = putnam_1985_b5_change_deriv t :=
    abs_of_nonneg (putnam_1985_b5_change_deriv_nonneg t ht0)
  have hfsq := putnam_1985_b5_change_sq t ht0
  have hexp :
      exp (-(putnam_1985_b5_change t)^2) =
        exp (3970 : ℝ) * exp (-1985 * (t + t ^ (-(1 : ℝ)))) := by
    rw [hfsq, ← exp_add]
    congr 1
    ring
  rw [hs, hexp]
  unfold putnam_1985_b5_change_deriv putnam_1985_b5_integrand
    putnam_1985_b5_inv_integrand putnam_1985_b5_jac_coeff
  ring

private lemma putnam_1985_b5_integrand_cont :
    ContinuousOn putnam_1985_b5_integrand (Ioi (0 : ℝ)) := by
  have hpow_half :
      ContinuousOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) (Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (mem_Ioi.mp ht).ne')
  have hpow_inv :
      ContinuousOn (fun t : ℝ => t ^ (-(1 : ℝ))) (Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (mem_Ioi.mp ht).ne')
  unfold putnam_1985_b5_integrand
  exact hpow_half.mul ((continuousOn_const.mul (continuousOn_id.add hpow_inv)).rexp)

private lemma putnam_1985_b5_inv_integrand_cont :
    ContinuousOn putnam_1985_b5_inv_integrand (Ioi (0 : ℝ)) := by
  have hpow_three :
      ContinuousOn (fun t : ℝ => t ^ (-(3 : ℝ) / 2)) (Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (mem_Ioi.mp ht).ne')
  have hpow_inv :
      ContinuousOn (fun t : ℝ => t ^ (-(1 : ℝ))) (Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (mem_Ioi.mp ht).ne')
  unfold putnam_1985_b5_inv_integrand
  exact hpow_three.mul ((continuousOn_const.mul (continuousOn_id.add hpow_inv)).rexp)

private lemma putnam_1985_b5_integrand_nonneg {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    0 ≤ putnam_1985_b5_integrand t := by
  have ht0 : 0 < t := mem_Ioi.mp ht
  unfold putnam_1985_b5_integrand
  positivity

private lemma putnam_1985_b5_inv_integrand_nonneg {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    0 ≤ putnam_1985_b5_inv_integrand t := by
  have ht0 : 0 < t := mem_Ioi.mp ht
  unfold putnam_1985_b5_inv_integrand
  positivity

private lemma putnam_1985_b5_integrable_pair :
    IntegrableOn putnam_1985_b5_integrand (Ioi (0 : ℝ)) ∧
      IntegrableOn putnam_1985_b5_inv_integrand (Ioi (0 : ℝ)) := by
  have hgauss :
      IntegrableOn (fun x : ℝ => exp (-(x ^ 2)))
        (putnam_1985_b5_change '' Ioi (0 : ℝ)) := by
    rw [putnam_1985_b5_change_image]
    simpa [one_mul] using
      (integrable_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num : (0 : ℝ) < 1))
  have hjac :
      IntegrableOn
        (fun t : ℝ => |putnam_1985_b5_change_deriv t| •
          exp (-(putnam_1985_b5_change t)^2))
        (Ioi (0 : ℝ)) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun x hx => putnam_1985_b5_change_hasDeriv hx) putnam_1985_b5_change_inj
      (fun x : ℝ => exp (-(x ^ 2)))).mp hgauss
  have hcoeff_ne : putnam_1985_b5_jac_coeff ≠ 0 := by
    unfold putnam_1985_b5_jac_coeff
    positivity
  have hcoeff_sum :
      IntegrableOn
        (fun t : ℝ => putnam_1985_b5_jac_coeff •
          (putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t))
        (Ioi (0 : ℝ)) :=
    hjac.congr_fun (fun t ht => putnam_1985_b5_jacobian_integrand_eq ht) measurableSet_Ioi
  have hsum :
      IntegrableOn
        (fun t : ℝ => putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t)
        (Ioi (0 : ℝ)) := by
    change Integrable
      (fun t : ℝ => putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t)
      (volume.restrict (Ioi (0 : ℝ)))
    change Integrable
      (fun t : ℝ => putnam_1985_b5_jac_coeff •
        (putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t))
      (volume.restrict (Ioi (0 : ℝ))) at hcoeff_sum
    exact (integrable_fun_smul_iff hcoeff_ne
      (fun t : ℝ => putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t)).mp
        hcoeff_sum
  have hg_meas :
      AEStronglyMeasurable putnam_1985_b5_integrand (volume.restrict (Ioi (0 : ℝ))) :=
    putnam_1985_b5_integrand_cont.aestronglyMeasurable measurableSet_Ioi
  have hh_meas :
      AEStronglyMeasurable putnam_1985_b5_inv_integrand (volume.restrict (Ioi (0 : ℝ))) :=
    putnam_1985_b5_inv_integrand_cont.aestronglyMeasurable measurableSet_Ioi
  have hg_int : IntegrableOn putnam_1985_b5_integrand (Ioi (0 : ℝ)) := by
    change Integrable putnam_1985_b5_integrand (volume.restrict (Ioi (0 : ℝ)))
    refine Integrable.mono' (by simpa [IntegrableOn] using hsum) hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hg0 := putnam_1985_b5_integrand_nonneg ht
    have hh0 := putnam_1985_b5_inv_integrand_nonneg ht
    rw [Real.norm_eq_abs, abs_of_nonneg hg0]
    linarith
  have hh_int : IntegrableOn putnam_1985_b5_inv_integrand (Ioi (0 : ℝ)) := by
    change Integrable putnam_1985_b5_inv_integrand (volume.restrict (Ioi (0 : ℝ)))
    refine Integrable.mono' (by simpa [IntegrableOn] using hsum) hh_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hg0 := putnam_1985_b5_integrand_nonneg ht
    have hh0 := putnam_1985_b5_inv_integrand_nonneg ht
    rw [Real.norm_eq_abs, abs_of_nonneg hh0]
    linarith
  exact ⟨hg_int, hh_int⟩

private lemma putnam_1985_b5_inversion :
    (∫ t in Ioi (0 : ℝ), putnam_1985_b5_inv_integrand t) =
      ∫ t in Ioi (0 : ℝ), putnam_1985_b5_integrand t := by
  have hcv :=
    integral_comp_rpow_Ioi (E := ℝ) putnam_1985_b5_integrand
      (p := (-(1 : ℝ))) (by norm_num)
  have hleft :
      (∫ x in Ioi (0 : ℝ),
        (|(-(1 : ℝ))| * x ^ ((-(1 : ℝ)) - 1)) •
          putnam_1985_b5_integrand (x ^ (-(1 : ℝ)))) =
        ∫ x in Ioi (0 : ℝ), putnam_1985_b5_inv_integrand x := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hp1 : (x ^ (-(1 : ℝ))) ^ (-(1 : ℝ) / 2) = x ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_mul (le_of_lt hx0)]
      ring_nf
    have hp2 : (x ^ (-(1 : ℝ))) ^ (-(1 : ℝ)) = x := by
      rw [← Real.rpow_mul (le_of_lt hx0)]
      norm_num
    have hpowmul :
        x ^ ((-(1 : ℝ)) - 1) * x ^ ((1 : ℝ) / 2) = x ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_add hx0]
      ring_nf
    dsimp [putnam_1985_b5_integrand, putnam_1985_b5_inv_integrand]
    rw [hp1, hp2, show |(-(1 : ℝ))| = 1 by norm_num, one_mul]
    rw [← mul_assoc, hpowmul]
    ring_nf
  rw [hleft] at hcv
  exact hcv

private lemma putnam_1985_b5_integral_eval
    (fact : ∫ x in univ, exp (- x ^ 2) = sqrt (Real.pi)) :
    (∫ t in Ioi (0 : ℝ), putnam_1985_b5_integrand t) =
      sqrt (Real.pi / 1985) * exp (-3970) := by
  have hsubst :=
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x hx => putnam_1985_b5_change_hasDeriv hx) putnam_1985_b5_change_inj
      (fun x : ℝ => exp (-(x ^ 2)))
  rw [putnam_1985_b5_change_image] at hsubst
  have hjac_to_sum :
      (∫ t in Ioi (0 : ℝ),
        |putnam_1985_b5_change_deriv t| • exp (-(putnam_1985_b5_change t)^2)) =
        putnam_1985_b5_jac_coeff *
          (∫ t in Ioi (0 : ℝ),
            putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t) := by
    calc
      (∫ t in Ioi (0 : ℝ),
        |putnam_1985_b5_change_deriv t| • exp (-(putnam_1985_b5_change t)^2)) =
          ∫ t in Ioi (0 : ℝ),
            putnam_1985_b5_jac_coeff *
              (putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t) := by
            refine setIntegral_congr_fun measurableSet_Ioi ?_
            intro t ht
            simpa [smul_eq_mul] using putnam_1985_b5_jacobian_integrand_eq ht
      _ = putnam_1985_b5_jac_coeff *
          (∫ t in Ioi (0 : ℝ),
            putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t) := by
            rw [integral_const_mul]
  have hsum_eq :
      sqrt Real.pi =
        putnam_1985_b5_jac_coeff *
          (∫ t in Ioi (0 : ℝ),
            putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t) := by
    rw [fact] at hsubst
    exact hsubst.trans hjac_to_sum
  have hgint := putnam_1985_b5_integrable_pair.1
  have hhint := putnam_1985_b5_integrable_pair.2
  have hsum_integral :
      (∫ t in Ioi (0 : ℝ),
        putnam_1985_b5_integrand t + putnam_1985_b5_inv_integrand t) =
        2 * ∫ t in Ioi (0 : ℝ), putnam_1985_b5_integrand t := by
    rw [integral_add hgint hhint, putnam_1985_b5_inversion]
    ring
  rw [hsum_integral] at hsum_eq
  have hcoeff_ne : putnam_1985_b5_jac_coeff ≠ 0 := by
    unfold putnam_1985_b5_jac_coeff
    positivity
  have hsqrt1985_pos : 0 < sqrt (1985 : ℝ) := by positivity
  have hI :
      (∫ t in Ioi (0 : ℝ), putnam_1985_b5_integrand t) =
        sqrt Real.pi / sqrt (1985 : ℝ) * exp (-3970 : ℝ) := by
    have htmp :
        sqrt Real.pi =
          (2 * putnam_1985_b5_jac_coeff) *
            ∫ t in Ioi (0 : ℝ), putnam_1985_b5_integrand t := by
      rw [hsum_eq]
      ring
    have :
        (∫ t in Ioi (0 : ℝ), putnam_1985_b5_integrand t) =
          sqrt Real.pi / (2 * putnam_1985_b5_jac_coeff) := by
      rw [htmp]
      field_simp [hcoeff_ne]
    rw [this]
    unfold putnam_1985_b5_jac_coeff
    rw [exp_neg]
    field_simp [hsqrt1985_pos.ne', exp_ne_zero]
  rw [hI]
  have hsqrt_div : sqrt Real.pi / sqrt (1985 : ℝ) = sqrt (Real.pi / 1985) := by
    rw [Real.sqrt_div Real.pi_nonneg]
  rw [← hsqrt_div]

noncomputable abbrev putnam_1985_b5_solution : ℝ :=
  sqrt (Real.pi / 1985) * exp (-3970)
-- sqrt (Real.pi / 1985) * exp (-3970)
/--
Evaluate $\int_0^\infty t^{-1/2}e^{-1985(t+t^{-1})}\,dt$. You may assume that $\int_{-\infty}^\infty e^{-x^2}\,dx = \sqrt{\pi}$.
-/
theorem putnam_1985_b5
(fact : ∫ x in univ, exp (- x ^ 2) = sqrt (Real.pi))
: (∫ t in Set.Ioi 0, t ^ (- (1 : ℝ) / 2) * exp (-1985 * (t + t ^ (-(1 : ℝ)))) = putnam_1985_b5_solution) :=
by
  change (∫ t in Set.Ioi 0, putnam_1985_b5_integrand t) = putnam_1985_b5_solution
  rw [putnam_1985_b5_integral_eval fact]
