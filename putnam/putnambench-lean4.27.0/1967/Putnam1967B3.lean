import Mathlib

set_option maxHeartbeats 2000000

open Topology Filter MeasureTheory
open scoped Topology
noncomputable section

private lemma putnam_coeff_tendsto (F : C(UnitAddCircle, ℂ)) :
    Tendsto (fun m : ℤ => fourierCoeff F m) cofinite (𝓝 0) := by
  let FLp : Lp ℂ 2 AddCircle.haarAddCircle := (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ) F
  have hs0 := (hasSum_sq_fourierCoeff FLp).summable
  have hcoeff : (fun i : ℤ => fourierCoeff (FLp : UnitAddCircle → ℂ) i) =
      fun i => fourierCoeff F i := by
    ext i
    exact fourierCoeff_toLp F i
  have hs : Summable (fun i : ℤ => ‖fourierCoeff F i‖ ^ 2) := by
    simpa [hcoeff] using hs0
  have hsq : Tendsto (fun i : ℤ => ‖fourierCoeff F i‖ ^ 2) cofinite (𝓝 0) :=
    hs.tendsto_cofinite_zero
  have hn : Tendsto (fun i : ℤ => ‖fourierCoeff F i‖) cofinite (𝓝 0) := by
    have hcomp :
        Tendsto (fun i : ℤ => √(‖fourierCoeff F i‖ ^ 2)) cofinite (𝓝 (√(0 : ℝ))) :=
      Real.continuous_sqrt.tendsto (0 : ℝ) |>.comp hsq
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hcomp
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

private lemma putnam_integrable_mul_comp (F G : C(UnitAddCircle, ℂ)) (n : ℤ) :
    Integrable (fun z : UnitAddCircle => F z * G (n • z)) AddCircle.haarAddCircle := by
  exact ((F.continuous.mul (G.continuous.comp (continuous_zsmul n))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

private lemma putnam_fourier_integral_eq_coeff (F : C(UnitAddCircle, ℂ)) (k n : ℤ) :
    (∫ z : UnitAddCircle, F z * (fourier k : C(UnitAddCircle, ℂ)) (n • z) ∂AddCircle.haarAddCircle) =
      fourierCoeff F (-(k * n)) := by
  rw [fourierCoeff]
  apply integral_congr_ae
  filter_upwards with z
  rw [fourier_apply, fourier_apply, ← mul_zsmul]
  simp [mul_comm]

private lemma putnam_fourier_mode_tendsto (F : C(UnitAddCircle, ℂ)) (k : ℤ) :
    Tendsto (fun n : ℤ =>
      ∫ z : UnitAddCircle, F z * (fourier k : C(UnitAddCircle, ℂ)) (n • z) ∂AddCircle.haarAddCircle)
      atTop (𝓝 ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, (fourier k : C(UnitAddCircle, ℂ)) z ∂AddCircle.haarAddCircle))) := by
  by_cases hk : k = 0
  · subst k
    simp
  · have hInt :
        (∫ z : UnitAddCircle, (fourier k : C(UnitAddCircle, ℂ)) z ∂AddCircle.haarAddCircle) = 0 := by
      convert integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
        (fourier_add_half_inv_index (T := (1 : ℝ)) hk (by norm_num : (0 : ℝ) < 1)) using 1
    rw [hInt, mul_zero]
    have hindex : Tendsto (fun n : ℤ => -(k * n)) atTop cofinite := by
      have hinj : Function.Injective (fun n : ℤ => -(k * n)) := by
        exact neg_injective.comp (mul_right_injective₀ hk)
      exact hinj.tendsto_cofinite.mono_left Filter.atTop_le_cofinite
    exact ((putnam_coeff_tendsto F).comp hindex).congr'
      (Eventually.of_forall fun n => (putnam_fourier_integral_eq_coeff F k n).symm)

private lemma putnam_integral_norm_bound (H : C(UnitAddCircle, ℂ)) :
    ‖∫ z : UnitAddCircle, H z ∂AddCircle.haarAddCircle‖ ≤ ‖H‖ := by
  have hbound : ∀ᵐ z : UnitAddCircle ∂AddCircle.haarAddCircle, ‖H z‖ ≤ ‖H‖ := by
    filter_upwards with z
    exact ContinuousMap.norm_coe_le_norm H z
  have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle) hbound
  simpa [Measure.real] using h

private lemma putnam_seq_dist_bound (F G H : C(UnitAddCircle, ℂ)) (n : ℤ) :
    dist (∫ z : UnitAddCircle, F z * G (n • z) ∂AddCircle.haarAddCircle)
      (∫ z : UnitAddCircle, F z * H (n • z) ∂AddCircle.haarAddCircle) ≤ ‖F‖ * ‖G - H‖ := by
  rw [dist_eq_norm]
  rw [← integral_sub (putnam_integrable_mul_comp F G n) (putnam_integrable_mul_comp F H n)]
  have hcongr : (fun z : UnitAddCircle => F z * G (n • z) - F z * H (n • z)) =
      fun z : UnitAddCircle => F z * (G - H) (n • z) := by
    ext z
    simp [sub_eq_add_neg, mul_add]
  rw [hcongr]
  have hbound : ∀ᵐ z : UnitAddCircle ∂AddCircle.haarAddCircle,
      ‖F z * (G - H) (n • z)‖ ≤ ‖F‖ * ‖G - H‖ := by
    filter_upwards with z
    calc
      ‖F z * (G - H) (n • z)‖ = ‖F z‖ * ‖(G - H) (n • z)‖ := norm_mul _ _
      _ ≤ ‖F‖ * ‖G - H‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm F z)
          (ContinuousMap.norm_coe_le_norm (G - H) (n • z)) (norm_nonneg _) (norm_nonneg _)
  have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle) hbound
  simpa [Measure.real] using h

private lemma putnam_limit_dist_bound (F G H : C(UnitAddCircle, ℂ)) :
    dist ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle))
      ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, H z ∂AddCircle.haarAddCircle)) ≤ ‖F‖ * ‖G - H‖ := by
  rw [dist_eq_norm]
  have hintG : Integrable (fun z : UnitAddCircle => G z) AddCircle.haarAddCircle := by
    exact G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintH : Integrable (fun z : UnitAddCircle => H z) AddCircle.haarAddCircle := by
    exact H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfactor :
      (∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
          (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle) -
        (∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
          (∫ z : UnitAddCircle, H z ∂AddCircle.haarAddCircle) =
        (∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
          ((∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle) -
            (∫ z : UnitAddCircle, H z ∂AddCircle.haarAddCircle)) := by
    ring
  rw [hfactor, ← integral_sub hintG hintH]
  calc
    ‖(∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, G z - H z ∂AddCircle.haarAddCircle)‖
        = ‖∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle‖ *
          ‖∫ z : UnitAddCircle, G z - H z ∂AddCircle.haarAddCircle‖ := norm_mul _ _
    _ ≤ ‖F‖ * ‖G - H‖ := mul_le_mul (putnam_integral_norm_bound F)
        (by simpa using putnam_integral_norm_bound (G - H)) (norm_nonneg _) (norm_nonneg _)

private lemma putnam_span_tendsto (F G : C(UnitAddCircle, ℂ))
    (hG : G ∈ Submodule.span ℂ (Set.range (fourier : ℤ → C(UnitAddCircle, ℂ)))) :
    Tendsto (fun n : ℤ => ∫ z : UnitAddCircle, F z * G (n • z) ∂AddCircle.haarAddCircle)
      atTop (𝓝 ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle))) := by
  refine Submodule.span_induction (s := Set.range (fourier : ℤ → C(UnitAddCircle, ℂ)))
    (p := fun G _ => Tendsto (fun n : ℤ =>
      ∫ z : UnitAddCircle, F z * G (n • z) ∂AddCircle.haarAddCircle)
      atTop (𝓝 ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle)))) ?mem ?zero ?add ?smul hG
  · rintro _ ⟨k, rfl⟩
    exact putnam_fourier_mode_tendsto F k
  · simp
  · intro G H _ _ hGt hHt
    convert hGt.add hHt using 1
    · ext n
      rw [← integral_add (putnam_integrable_mul_comp F G n) (putnam_integrable_mul_comp F H n)]
      congr 1 with z
      simp [mul_add]
    · congr 1
      have hGH : (∫ z : UnitAddCircle, (G + H) z ∂AddCircle.haarAddCircle) =
          (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle) +
            ∫ z : UnitAddCircle, H z ∂AddCircle.haarAddCircle := by
        change (∫ z : UnitAddCircle, G z + H z ∂AddCircle.haarAddCircle) =
          (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle) +
            ∫ z : UnitAddCircle, H z ∂AddCircle.haarAddCircle
        rw [integral_add]
        · exact G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        · exact H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hGH]
      ring
  · intro c G _ hGt
    convert hGt.const_mul c using 1
    · ext n
      rw [← integral_const_mul]
      congr 1 with z
      change F z * (c * G (n • z)) = c * (F z * G (n • z))
      ring
    · congr 1
      have hcG : (∫ z : UnitAddCircle, (c • G) z ∂AddCircle.haarAddCircle) =
          c * ∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle := by
        change (∫ z : UnitAddCircle, c * G z ∂AddCircle.haarAddCircle) =
          c * ∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle
        rw [integral_const_mul]
      rw [hcG]
      ring

private theorem putnam_circle_tendsto (F G : C(UnitAddCircle, ℂ)) :
    Tendsto (fun n : ℤ => ∫ z : UnitAddCircle, F z * G (n • z) ∂AddCircle.haarAddCircle)
      atTop (𝓝 ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let C : ℝ := ‖F‖ + 1
  have hCpos : 0 < C := by positivity
  let δ : ℝ := ε / (4 * C)
  have hδpos : 0 < δ := by positivity
  have hsmall : ‖F‖ * δ < ε / 4 := by
    have hlt : ‖F‖ < C := by dsimp [C]; linarith
    calc
      ‖F‖ * δ < C * δ := mul_lt_mul_of_pos_right hlt hδpos
      _ = ε / 4 := by
        dsimp [δ]
        field_simp [hCpos.ne']
  have hclosure : G ∈ closure ((Submodule.span ℂ
      (Set.range (fourier : ℤ → C(UnitAddCircle, ℂ)))) : Set C(UnitAddCircle, ℂ)) := by
    have htop : G ∈
        (Submodule.span ℂ (Set.range (fourier : ℤ → C(UnitAddCircle, ℂ)))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]
      simp
    simpa [Submodule.topologicalClosure_coe] using htop
  rcases Metric.mem_closure_iff.mp hclosure δ hδpos with ⟨P, hPmem, hdist⟩
  have hnorm : ‖G - P‖ < δ := by
    simpa [dist_eq_norm] using hdist
  have hpoly := putnam_span_tendsto F P hPmem
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [hpoly.eventually (Metric.ball_mem_nhds _ hhalf)] with n hn
  have hseq : dist (∫ z : UnitAddCircle, F z * G (n • z) ∂AddCircle.haarAddCircle)
      (∫ z : UnitAddCircle, F z * P (n • z) ∂AddCircle.haarAddCircle) < ε / 4 := by
    exact lt_of_le_of_lt (putnam_seq_dist_bound F G P n)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm.le (norm_nonneg F)) hsmall)
  have hlim : dist ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, P z ∂AddCircle.haarAddCircle))
      ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle)) < ε / 4 := by
    rw [_root_.dist_comm]
    exact lt_of_le_of_lt (putnam_limit_dist_bound F G P)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm.le (norm_nonneg F)) hsmall)
  have htri := dist_triangle4
    (∫ z : UnitAddCircle, F z * G (n • z) ∂AddCircle.haarAddCircle)
    (∫ z : UnitAddCircle, F z * P (n • z) ∂AddCircle.haarAddCircle)
    ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, P z ∂AddCircle.haarAddCircle))
    ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle))
  nlinarith

private lemma putnam_periodic_lift_continuous {f : ℝ → ℂ}
    (hfcont : Continuous f) (hper : Function.Periodic f 1) :
    Continuous (hper.lift : UnitAddCircle → ℂ) := by
  unfold Function.Periodic.lift
  exact Continuous.quotient_liftOn' hfcont (by
    intro a b h'
    rw [QuotientAddGroup.leftRel_apply] at h'
    obtain ⟨k, hk⟩ := h'
    exact (hper.zsmul k _).symm.trans (congr_arg f (add_eq_of_eq_neg_add hk)))

private noncomputable def putnam_periodic_lift (f : ℝ → ℝ)
    (hfcont : Continuous f) (hper : Function.Periodic f 1) : C(UnitAddCircle, ℂ) where
  toFun := (Function.Periodic.comp hper (fun x : ℝ => (x : ℂ))).lift
  continuous_toFun := by
    exact putnam_periodic_lift_continuous (Complex.continuous_ofReal.comp hfcont) _

private lemma putnam_periodic_lift_coe (f : ℝ → ℝ)
    (hfcont : Continuous f) (hper : Function.Periodic f 1) (x : ℝ) :
    putnam_periodic_lift f hfcont hper (x : UnitAddCircle) = (f x : ℂ) := by
  simp [putnam_periodic_lift]

private lemma putnam_lift_integral_eq (f : ℝ → ℝ)
    (hfcont : Continuous f) (hper : Function.Periodic f 1) :
    (∫ z : UnitAddCircle, putnam_periodic_lift f hfcont hper z ∂AddCircle.haarAddCircle) =
      (↑(∫ x in Set.Ioo (0 : ℝ) 1, (f x : ℝ)) : ℂ) := by
  let F := putnam_periodic_lift f hfcont hper
  calc
    (∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) = ∫ z : UnitAddCircle, F z := by
      simpa using (AddCircle.integral_haarAddCircle (T := (1 : ℝ))
        (f := fun z : UnitAddCircle => F z))
    _ = ∫ x in Set.Ioc (0 : ℝ) 1, F (x : UnitAddCircle) := by
      simpa [zero_add] using
        (UnitAddCircle.integral_preimage (0 : ℝ) (fun z : UnitAddCircle => F z)).symm
    _ = ∫ x in Set.Ioc (0 : ℝ) 1, (f x : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      exact putnam_periodic_lift_coe f hfcont hper x
    _ = ∫ x in Set.Ioo (0 : ℝ) 1, (f x : ℂ) := by
      exact integral_Ioc_eq_integral_Ioo
    _ = (↑(∫ x in Set.Ioo (0 : ℝ) 1, (f x : ℝ)) : ℂ) := by
      exact (integral_ofReal (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (𝕜 := ℂ) (f := f))

private lemma putnam_lift_mul_integral_eq (f g : ℝ → ℝ)
    (hfcont : Continuous f) (hgcont : Continuous g)
    (hfper : Function.Periodic f 1) (hgper : Function.Periodic g 1) (n : ℤ) :
    (∫ z : UnitAddCircle,
        putnam_periodic_lift f hfcont hfper z *
          putnam_periodic_lift g hgcont hgper (n • z) ∂AddCircle.haarAddCircle) =
      (↑(∫ x in Set.Ioo (0 : ℝ) 1, (f x * g (n * x) : ℝ)) : ℂ) := by
  let F := putnam_periodic_lift f hfcont hfper
  let G := putnam_periodic_lift g hgcont hgper
  calc
    (∫ z : UnitAddCircle, F z * G (n • z) ∂AddCircle.haarAddCircle) =
        ∫ z : UnitAddCircle, F z * G (n • z) := by
      simpa using (AddCircle.integral_haarAddCircle (T := (1 : ℝ))
        (f := fun z : UnitAddCircle => F z * G (n • z)))
    _ = ∫ x in Set.Ioc (0 : ℝ) 1, F (x : UnitAddCircle) * G (n • (x : UnitAddCircle)) := by
      simpa [zero_add] using (UnitAddCircle.integral_preimage (0 : ℝ)
        (fun z : UnitAddCircle => F z * G (n • z))).symm
    _ = ∫ x in Set.Ioc (0 : ℝ) 1, ((f x * g (n * x) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      have hG : G (n • (x : UnitAddCircle)) = (g (n * x) : ℂ) := by
        rw [← QuotientAddGroup.mk_zsmul, putnam_periodic_lift_coe]
        simp [zsmul_eq_mul]
      simp [F, G, putnam_periodic_lift_coe, hG]
    _ = ∫ x in Set.Ioo (0 : ℝ) 1, ((f x * g (n * x) : ℝ) : ℂ) := by
      exact integral_Ioc_eq_integral_Ioo
    _ = (↑(∫ x in Set.Ioo (0 : ℝ) 1, (f x * g (n * x) : ℝ)) : ℂ) := by
      exact (integral_ofReal (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (𝕜 := ℂ)
        (f := fun x : ℝ => f x * g (n * x)))

/--
If $f$ and $g$ are continuous and periodic functions with period $1$ on the real line, then $\lim_{n \to \infty} \int_0^1 f(x)g(nx)\,dx=(\int_0^1 f(x)\,dx)(\int_0^1 g(x)\,dx)$.
-/
theorem putnam_1967_b3
(f g : ℝ → ℝ)
(fgcont : Continuous f ∧ Continuous g)
(fgperiod : Function.Periodic f 1 ∧ Function.Periodic g 1)
: Tendsto (fun n : ℤ => ∫ x in Set.Ioo 0 1, f x * g (n * x)) atTop (𝓝 ((∫ x in Set.Ioo 0 1, f x) * (∫ x in Set.Ioo 0 1, g x))) :=
by
  let F := putnam_periodic_lift f fgcont.1 fgperiod.1
  let G := putnam_periodic_lift g fgcont.2 fgperiod.2
  have hcircle := putnam_circle_tendsto F G
  have hcomplex0 : Tendsto
      (fun n : ℤ => (↑(∫ x in Set.Ioo (0 : ℝ) 1, (f x * g (n * x) : ℝ)) : ℂ)) atTop
      (𝓝 ((∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) *
        (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle))) := by
    convert hcircle using 1
    ext n
    exact (putnam_lift_mul_integral_eq f g fgcont.1 fgcont.2 fgperiod.1 fgperiod.2 n).symm
  have hcomplex : Tendsto
      (fun n : ℤ => (↑(∫ x in Set.Ioo (0 : ℝ) 1, (f x * g (n * x) : ℝ)) : ℂ)) atTop
      (𝓝 (↑((∫ x in Set.Ioo (0 : ℝ) 1, (f x : ℝ)) *
        (∫ x in Set.Ioo (0 : ℝ) 1, (g x : ℝ))) : ℂ)) := by
    convert hcomplex0 using 1
    rw [show (∫ z : UnitAddCircle, F z ∂AddCircle.haarAddCircle) =
          (↑(∫ x in Set.Ioo (0 : ℝ) 1, (f x : ℝ)) : ℂ) by
          exact putnam_lift_integral_eq f fgcont.1 fgperiod.1]
    rw [show (∫ z : UnitAddCircle, G z ∂AddCircle.haarAddCircle) =
          (↑(∫ x in Set.Ioo (0 : ℝ) 1, (g x : ℝ)) : ℂ) by
          exact putnam_lift_integral_eq g fgcont.2 fgperiod.2]
    simp [Complex.ofReal_mul]
  exact Filter.tendsto_ofReal_iff.mp hcomplex
