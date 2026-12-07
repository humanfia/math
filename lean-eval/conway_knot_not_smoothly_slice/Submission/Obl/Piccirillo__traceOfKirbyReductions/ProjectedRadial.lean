import Submission.Obl.Piccirillo__traceOfKirbyReductions.Clocks
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundMeridian

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Filter Metric Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__projectVertexStep
open Submission.Lib.ProjectedCurveSmoothing
open scoped Topology unitInterval

noncomputable section

/-- A radial planar curve measured in an affine frame at the piercing edge. -/
def framedRadial (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (R : ℝ → ℝ) (s : ℝ) : R3 :=
  F (R s • (Circle.exp s : ℂ), 0)

private def tangentProjection (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (a : ℝ) : R3 →L[ℝ] ℝ :=
  ((Real.cos a • Complex.imCLM - Real.sin a • Complex.reCLM).comp
    (ContinuousLinearMap.fst ℝ ℂ ℝ)).comp F.symm.linear.toContinuousLinearEquiv.toContinuousLinearMap

private theorem tangentProjection_sub (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (a : ℝ) (R : ℝ → ℝ) (u v : ℝ) :
    tangentProjection F a (framedRadial F R v - framedRadial F R u) =
      R v * Real.sin (v-a) - R u * Real.sin (u-a) := by
  have he (s : ℝ) : (Circle.exp s : ℂ) = ⟨Real.cos s, Real.sin s⟩ := by
    exact Complex.ext (Complex.exp_ofReal_mul_I_re s) (Complex.exp_ofReal_mul_I_im s)
  have lin : F.symm.linear (framedRadial F R v - framedRadial F R u) =
      (R v • (Circle.exp v : ℂ), (0 : ℝ)) - (R u • (Circle.exp u : ℂ),0) := by
    simpa only [framedRadial,AffineEquiv.linear_toAffineMap,LinearEquiv.coe_coe,AffineEquiv.coe_toAffineMap,F.symm_apply_apply,vsub_eq_sub] using
      F.symm.toAffineMap.linear_apply_vsub (framedRadial F R v) (framedRadial F R u)
  change Real.cos a * (F.symm.linear _).1.im - Real.sin a * (F.symm.linear _).1.re = _
  rw [lin,he v,he u,Real.sin_sub,Real.sin_sub]
  simp only [Prod.fst_sub,Complex.sub_im,Complex.sub_re,Complex.smul_re,Complex.smul_im,
    smul_eq_mul]
  ring

private theorem sin_secant {a r u v : ℝ} (hr : r ≤ 1/2)
    (hu : u ∈ ball a r) (hv : v ∈ ball a r) (huv : u ≤ v) :
    1/2 * (v-u) ≤ Real.sin (v-a) - Real.sin (u-a) := by
  apply (convex_ball a r).mul_sub_le_image_sub_of_le_deriv
      (f := fun s => Real.sin (s-a)) (by fun_prop) (by fun_prop) _ _ hu _ hv huv
  intro x hx
  have dx := show |x-a| < r from interior_subset hx
  have bd := Real.abs_cos_sub_cos_le (x-a) 0
  rw [Real.cos_zero,sub_zero,abs_le] at bd
  have d := Real.hasDerivAt_sin (x-a) |>.comp x ((hasDerivAt_id x).sub_const a)
  simp only [id_eq,mul_one] at d
  change 1/2 ≤ deriv (Real.sin ∘ fun x => x-a) x
  rw [d.deriv]
  linarith

/-- A positive uniformly Lipschitz radial function admits a common positive
angular projection on each sufficiently short interval, including at corners. -/
theorem radial_projection {A : Type*} (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (R : A → ℝ → ℝ)
    {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (lower : ∀ t s, b ≤ R t s)
    (lip : ∀ t u v, |R t v - R t u| ≤ K * |v-u|) (a : ℝ) :
    ∃ r > 0, ∃ m > 0, ∃ L, ∀ t, ProjectionBound (framedRadial F (R t)) (ball a r) L m := by
  let r := min (1/2 : ℝ) (b/(4*(K+1)))
  have hD : 0 < 4*(K+1) := by positivity
  have hr : 0 < r := lt_min (by norm_num) (div_pos hb hD)
  have hrK : K*r ≤ b/4 := by
    have hh := (le_div_iff₀ hD).mp (show r ≤ b/(4*(K+1)) from min_le_right ..)
    nlinarith
  refine ⟨r,hr,b/4,by positivity,tangentProjection F a,?_⟩
  intro t u hu v hv huv
  rw [tangentProjection_sub]
  have duv := sub_nonneg.mpr huv
  have low := mul_le_mul_of_nonneg_left (sin_secant (min_le_left ..) hu hv huv)
    ((lower t v).trans' hb.le)
  have base := mul_le_mul_of_nonneg_right (lower t v) (show 0 ≤ (1/2 : ℝ)*(v-u) by positivity)
  have err : |(R t v - R t u)*Real.sin (u-a)| ≤ b/4 * (v-u) := by
    rw [abs_mul]
    have diff := lip t u v
    rw [abs_of_nonneg duv] at diff
    calc
      _ ≤ (K*(v-u))*r := mul_le_mul diff
        (Real.abs_sin_le_abs.trans (show |u-a| < r from hu).le) (abs_nonneg _) (by positivity)
      _ = (K*r)*(v-u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrK duv
  have er := (abs_le.mp err).1
  linarith only [low,base,er]

theorem meridianAngle_lipschitz (u v : ℝ) :
    ‖(Circle.exp v : ℂ)-(Circle.exp u : ℂ)‖ ≤ 2*|v-u| := by
  have h := Complex.norm_le_abs_re_add_abs_im ((Circle.exp v : ℂ)-(Circle.exp u : ℂ))
  simp only [Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Circle.coe_exp] at h
  rw [Circle.coe_exp,Circle.coe_exp]
  linarith [Real.abs_cos_sub_cos_le v u, Real.abs_sin_sub_sin_le v u]

private theorem radial_upper (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (R : ℝ → ℝ) {M K : ℝ}
    (upper : ∀ s, |R s| ≤ M) (lip : ∀ u v, |R v-R u| ≤ K*|v-u|) (u v : ℝ) :
    ‖framedRadial F R v-framedRadial F R u‖ ≤
      ‖F.linear.toContinuousLinearEquiv.toContinuousLinearMap‖*(2*M+K)*|v-u| := by
  let B := F.linear.toContinuousLinearEquiv.toContinuousLinearMap
  let c (s : ℝ) : ℂ := Circle.exp s
  have eq : framedRadial F R v - framedRadial F R u = B (R v • c v-R u • c u,0) := by
    symm
    simpa only [B,ContinuousLinearEquiv.coe_coe,LinearEquiv.coe_toContinuousLinearEquiv',
      framedRadial,c,vsub_eq_sub,Prod.mk_sub_mk,sub_zero,AffineEquiv.linear_toAffineMap,LinearEquiv.coe_coe,AffineEquiv.coe_toAffineMap] using
      F.toAffineMap.linear_apply_vsub (R v • c v,(0 : ℝ)) (R u • c u,0)
  have split : R v • c v - R u • c u = R v • (c v-c u) + (R v-R u) • c u := by module
  rw [eq]
  apply (B.le_opNorm _).trans
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),split]
  have curve : ‖R v • (c v-c u) + (R v-R u) • c u‖ ≤ (2*M+K)*|v-u| := by
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,show ‖c u‖=1 from (Circle.exp u).norm_coe,mul_one]
    have h := mul_le_mul (upper v) (meridianAngle_lipschitz u v) (norm_nonneg _) ((abs_nonneg _).trans (upper v))
    change |R v| * ‖c v-c u‖ ≤ M*(2*|v-u|) at h
    change |R v| * ‖c v-c u‖ + |R v-R u| ≤ _
    linarith [lip u v]
  simpa only [mul_assoc,B] using mul_le_mul_of_nonneg_left curve (norm_nonneg B)

theorem framedRadial_inj (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (R : ℝ → ℝ) (pos : ∀ s, 0 < R s) :
    InjOn (framedRadial F R) (Ico 0 period) := by
  intro u hu v hv he
  have he' := congrArg Prod.fst (F.injective he)
  change R u • (Circle.exp u : ℂ) = R v • (Circle.exp v : ℂ) at he'
  have eq := congrArg norm he'
  simp only [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg (pos _).le] at eq
  rw [eq] at he'
  apply Circle.exp_injOn_Ico (by simp [period]) hu hv
  exact Subtype.ext ((smul_right_injective ℂ (pos v).ne') he')

theorem framedRadial_regular (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (R : ℝ → ℝ) {b M K : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) (lower : ∀ s, b ≤ R s) (upper : ∀ s, |R s| ≤ M)
    (lip : ∀ u v, |R v-R u| ≤ K*|v-u|) (per : Periodic R period) :
    RegularParameter (framedRadial F R) := by
  have hM := (abs_nonneg _).trans (upper 0)
  have rc : Continuous R := (LipschitzWith.of_dist_le' fun x y => lip y x).continuous
  refine ⟨?_,?_,framedRadial_inj F R (fun s => hb.trans_le (lower s)),?_⟩
  · apply F.toContinuousAffineEquiv.continuous.comp
      ((rc.smul (continuous_subtype_val.comp Circle.exp.continuous)).prodMk continuous_const)
  · intro u
    simp only [framedRadial,per u,Circle.periodic_exp u]
  · intro a
    obtain ⟨r,hr,m,hm,L,hL⟩ := radial_projection F (fun _ : Unit => R) hb hK
      (fun _ => lower) (fun _ => lip) a
    refine ⟨L,r,m,‖F.linear.toContinuousLinearEquiv.toContinuousLinearMap‖*(2*M+K),hr,hm,
      by positivity,?_⟩
    intro u hu v hv huv
    refine ⟨hL () u hu v hv huv,?_⟩
    simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using radial_upper F R upper lip u v

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
