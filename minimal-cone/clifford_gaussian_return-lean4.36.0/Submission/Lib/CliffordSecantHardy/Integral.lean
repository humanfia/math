import Submission.Lib.CliffordReflection
import Submission.Lib.CliffordAxisHardy

/-! # A Gaussian estimate across the angular axis

Subtract an angular divergence before comparing the second variation
with the unweighted angular square. This version is for the Gaussian
measure, including along a segment between two different solutions.
-/
open MeasureTheory Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dt)
open Submission.Lib.CliffordTriangle.Triangle (Data)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow (Window strip variation center)
open Submission.Lib.CliffordGaussianGap (N density density_eq mass_integrable)
open Submission.Lib.CliffordAxisHardy (hardy radial_bound plain plain_int)
open Submission.Lib.CliffordSliceDual (boundary)
open Submission.Lib.CliffordWindowBounds (envelope coord_mem center_eq center_ang)

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSecantHardy

variable {F A U : Function2} {p : Point}

def edge (F : Function2) (p : Point) :=
  p.1 * weight p.1 * boundary p.2 (vel F p).2.1 (vel F p).2.2.2

open Submission.Lib.CliffordScaleEnergy (chart speed tangent)
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordSliceDual (e)

theorem edge_cont (hf : ContDiff ℝ ∞ F) : Continuous (edge F) := by
  have hx := (vel_cont hf).snd.fst
  have ht := (vel_cont hf).snd.snd.snd
  have hz : Continuous (fun p : Point => p.2) := continuous_snd
  have he : Continuous (fun p : Point => e p.2) := continuous_const.sub (hz.pow 2)
  exact (continuous_fst.mul (weight_cont.comp continuous_fst)).mul
    (((continuous_const.mul (continuous_const.sub (continuous_const.mul (hz.pow 2)))).mul
      (hx.pow 2)).add ((((continuous_const.mul hz).mul he).mul hx).mul ht))

theorem edge_int (hf : ContDiff ℝ ∞ F) : IntegrableOn (edge F) strip :=
  ((edge_cont hf).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set strip_subset

theorem edge_zero (hf : ContDiff ℝ ∞ F) : (∫ p in strip, edge F p) = 0 := by
  have hi : IntegrableOn (edge F) (Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1)
      (volume.prod volume) := edge_int hf
  change (∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1, edge F p ∂volume.prod volume) = _
  rw [setIntegral_prod _ hi]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r _
  let g := fun z : ℝ => r*weight r * (2*z*(1-z^2)*(√r*F (r,z))^2)
  have hd (z : ℝ) : HasDerivAt g (edge F (r,z)) z := by
    have hz := hasDerivAt_id' z
    have hx : HasDerivAt (fun u => F (r,u)) (dt F (r,z)) z :=
      ((hf.differentiable (by simp) (r,z)).hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z r).prodMk hz))
    refine (((((hz.const_mul 2).fun_mul ((hz.fun_pow 2).const_sub 1)).fun_mul
      ((hx.const_mul (√r)).fun_pow 2))).const_mul (r*weight r)).congr_deriv ?_
    dsimp only [edge,boundary,e,vel]
    ring
  have hc : Continuous (fun z => edge F (r,z)) :=
    (edge_cont hf).comp (continuous_const.prodMk continuous_id')
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
    (by norm_num : (-1:ℝ) ≤ 1),intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := g) (fun z _ => hd z) (hc.intervalIntegrable ..)]
  norm_num [g]

theorem lower (ha : Data A) (hm : Margins (1/100) A) (hu : ContDiff ℝ ∞ U) :
    0.2 * plain U - 190000 * N (amp U) ≤ form A (amp U) (amp U) := by
  have hF : ContDiff ℝ ∞ (amp U) :=
    hu.comp (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd))
  have hi := edge_int hF
  have hj := plain_int hu.continuous
  have hk := mass_integrable hF.continuous
  have hn := setIntegral_mono_on
    (((hi.const_mul (3/4:ℝ)).add (hj.const_mul 0.2)).sub (hk.const_mul 190000))
    (pair_int ha hF hF) strip_measurable
  rw [integral_sub' ((hi.const_mul _).add (hj.const_mul _)) (hk.const_mul _),
    integral_add' (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,edge_zero hF,mul_zero,zero_add] at hn
  apply hn
  intro p hp
  have hs : speed 1 p.1 = 1-p.1 := by
    rw [speed,show scale 1 = 0 by norm_num [scale],zero_mul,add_zero,
      Real.sqrt_mul_self (sub_nonneg.mpr hp.1.2.le)]
  have ht (F : Function2) : tangent 1 F p = vel F p := by
    simp only [tangent,vel,hs]
  have hc : chart 1 A p = base A p := by rw [chart,ht]; rfl
  have h := Submission.Lib.CliffordAxisHardy.point ⟨ha.smooth,ha.even⟩ hm hp
    (k := 1) (by rw [hc,sub_self,abs_zero]; norm_num) (amp U)
  rw [ht,hc] at h
  dsimp only [Pi.sub_apply,Pi.add_apply,edge,pair]
  rw [density_eq p hp]
  linear_combination mul_le_mul_of_nonneg_left h
    (mul_nonneg hp.1.1.le (Submission.Lib.CliffordGradientMass.weight_nonneg
      (strip_subset hp).1))

open Submission.Lib.CliffordSecant (blend blend_data blend_window blend_apply diff
  diff_even diff_smooth Test gradient average form_int)
open Submission.Lib.CliffordTriangle.Triangle (time time_smooth)
open Submission.Lib.CliffordReflection (Represents exists_reflection force height bound_force)
open Submission.Lib.CliffordGaussianGap (component component_integrable density_pos density_bound
  density_integrable N_eq)
open Submission.Lib.CliffordStripDrive (Reference)
variable {B I J a f : Function2} {s t C δ : ℝ}

theorem blend_margins (ha : Data A) (hb : Data B) (ma : Margins (1/100) A)
    (mb : Margins (1/100) B) (hs : s ∈ Icc (0:ℝ) 1) :
    Margins (1/100) (blend A B s) := by
  have h₀ := hs.1
  have h₁ := sub_nonneg.mpr hs.2
  refine ⟨(blend_data ha hb hs).even,?_,?_,?_,blend_window ha hb ma.window mb.window hs⟩
  · intro p hp
    rw [blend_apply]
    linarith only [mul_le_mul_of_nonneg_left (ma.lower p hp) h₁,
      mul_le_mul_of_nonneg_left (mb.lower p hp) h₀]
  · intro p hp
    have he : time (blend A B s) = (1-s) • time A + s • time B := by
      funext x
      dsimp only [time,Pi.add_apply,Pi.smul_apply,smul_eq_mul,blend_apply]
      ring
    have da := (time_smooth ha).differentiable (by simp) p
    have db := (time_smooth hb).differentiable (by simp) p
    rw [he]
    delta dt
    rw [fderiv_add (da.const_smul _) (db.const_smul _),fderiv_const_smul da,
      fderiv_const_smul db]
    change 1/100 ≤ (1-s)*dt (time A) p + s*dt (time B) p
    linarith only [mul_le_mul_of_nonneg_left (ma.slope p hp) h₁,
      mul_le_mul_of_nonneg_left (mb.slope p hp) h₀]
  · intro p hp
    rw [blend_apply]
    linarith only [mul_le_mul_of_nonneg_left (ma.upper p hp) h₁,
      mul_le_mul_of_nonneg_left (mb.upper p hp) h₀,
      show 0 ≤ |p.2| * s*(1-s)*(A p-B p)^2 by positivity]

theorem mean_lower (ha : Data A) (hb : Data B) (ma : Margins (1/100) A)
    (mb : Margins (1/100) B) :
    0.2 * plain (B-A) - 190000 * N (diff A B) ≤
      (∫ p in strip, gradient B (diff A B) p) - (∫ p in strip, gradient A (diff A B) p) := by
  have hd := diff_smooth ha hb
  rw [← average ha hb hd]
  let c := 0.2 * plain (B-A) - 190000 * N (diff A B)
  have he : c = ∫ _ in Icc (0:ℝ) 1, c := by simp [Real.volume_real_Icc]
  refine he.trans_le (setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
    (form_int ha hb hd hd) measurableSet_Icc ?_)
  intro u hu
  exact lower (blend_data ha hb hu) (blend_margins ha hb ma mb hu) (hb.smooth.sub ha.smooth)

theorem mean_upper (ha : Data A) (hb : Data B)
    (hi : Represents A I) (hj : Represents B J)
    (he : ∀ p ∈ strip, |J p - I p| ≤ C + |component (diff A B) p| / 10000) :
    (∫ p in strip, gradient B (diff A B) p) - (∫ p in strip, gradient A (diff A B) p) ≤
      C^2 + N (diff A B) := by
  let F := diff A B
  have hf : Test F := ⟨diff_smooth ha hb,diff_even ha hb⟩
  obtain ⟨li,ei⟩ := hi F hf
  obtain ⟨lj,ej⟩ := hj F hf
  rw [ej,ei,← integral_sub lj li,N_eq]
  have hm := component_integrable hf.1.continuous
  have h := setIntegral_mono_on (lj.sub li) ((density_integrable.mul_const (C^2)).add hm)
    strip_measurable (by
      intro p hp
      have h₁ : (J p-I p)*component F p ≤ (C + |component F p| / 10000)*|component F p| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (he _ hp) (abs_nonneg _)
      have h₂ : (J p-I p)*component F p ≤ C^2 + (component F p)^2 := by
        nlinarith only [h₁,sq_abs (component F p),sq_nonneg (C-|component F p|),
          sq_nonneg C,sq_nonneg (component F p)]
      dsimp only [Pi.add_apply,Pi.sub_apply]
      linear_combination mul_le_mul_of_nonneg_left h₂ (density_pos p hp).le)
  rw [integral_add' (density_integrable.mul_const _) hm,integral_mul_const] at h
  exact h.trans (add_le_add_left (mul_le_of_le_one_left (sq_nonneg _) density_bound) _)

theorem plain_difference (ha : Data A) (hb : Data B) (ma : Margins (1/100) A)
    (mb : Margins (1/100) B) (hi : Represents A I) (hj : Represents B J)
    (he : ∀ p ∈ strip, |J p - I p| ≤ C + |component (diff A B) p| / 10000) :
    plain (B-A) ≤ 1.2e10*C^2 := by
  obtain ⟨R,hR⟩ := exists_reflection
  have hmass := hR.error ha hb ma.window mb.window hi hj he
  have hh := (mean_lower ha hb ma mb).trans (mean_upper ha hb hi hj he)
  linarith only [hmass,hh,sq_nonneg C]

/-- The smallness hypothesis for the force is used only on the first solution. -/
theorem path (h : Reference 1 a f) (ha : Data A) (hb : Data B) (ma : Margins (1/100) A)
    (mb : Margins (1/100) B)
    (hi : Represents A (force f s A)) (hj : Represents B (force f t B)) (ht : |t| ≤ 1)
    (hf : ∀ p ∈ strip, |f (p.1,height A p)| ≤ δ) :
    plain (B-A) ≤ 1.2e12*(δ*(t-s))^2 := by
  refine (plain_difference ha hb ma mb hi hj
    (fun p hp => bound_force h ha hb ma.window mb.window hp ht (hf p hp))).trans_eq ?_
  rw [mul_pow, sq_abs]
  ring

end Submission.Lib.CliffordSecantHardy
