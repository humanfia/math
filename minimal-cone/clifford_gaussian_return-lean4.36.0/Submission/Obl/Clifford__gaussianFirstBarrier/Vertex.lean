import Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
import Submission.Obl.Clifford__gaussianFirstBarrier.Finer

/-! ## Exclusion of a derivative peak at the common tip by continuity -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive (Solves Amplitude)
open Submission.Lib.CliffordDrivenTriangle (K gap ang rad principal weight)
open Submission.Lib.CliffordSignedSystem (P Q L)
open Submission.Lib.CliffordSupport.Quadratic (bias)
open Submission.Lib.CliffordStripCommute (dr_at dt_at)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian

variable {a A f : ℝ × ℝ → ℝ} {t : ℝ}

def face (A : Function2) (r : ℝ) :=
  let p := jet A (r,r)
  main r r p + 8*K r p.y*gap r p.y*p.b

def load (A : Function2) (r : ℝ) :=
  let p := jet A (r,r)
  2/10^30 * |p.y| * Real.sqrt (length r r p)^3

theorem continuous (ha : Amplitude A) : Continuous (face A) ∧ Continuous (load A) := by
  have ca := ha.1.continuous
  have cr : Continuous (dr A) := continuous_iff_continuousAt.mpr fun _ =>
    (dr_at ha.1.contDiffAt).continuousAt
  have cq : Continuous (dt A) := continuous_iff_continuousAt.mpr fun _ =>
    (dt_at ha.1.contDiffAt).continuousAt
  have crr : Continuous (dr (dr A)) := continuous_iff_continuousAt.mpr fun _ =>
    (dr_at (dr_at ha.1.contDiffAt)).continuousAt
  have crq : Continuous (dt (dr A)) := continuous_iff_continuousAt.mpr fun _ =>
    (dt_at (dr_at ha.1.contDiffAt)).continuousAt
  have cqr : Continuous (dr (dt A)) := continuous_iff_continuousAt.mpr fun _ =>
    (dr_at (dt_at ha.1.contDiffAt)).continuousAt
  have cqq : Continuous (dt (dt A)) := continuous_iff_continuousAt.mpr fun _ =>
    (dt_at (dt_at ha.1.contDiffAt)).continuousAt
  unfold face load
  dsimp only [main,Submission.Lib.CliffordDrivenTriangle.principal,low,m₁,m₂,K,P,Q,gap,weight,length,L,n₀,
    axial,zeroPart,bias,ang,rad,jet]
  constructor <;> fun_prop

theorem at_tip (ha : Amplitude A) (he : Solves 1 f t A) (ht : t ∈ Icc (0:ℝ) 1)
    (hf : ∀ p, |f p| ≤ 2/10^30 * |p.2|) :
    |16*dr A (0,0) + 8*A (0,0)^3 - 9*A (0,0)| ≤ 2/10^30 * |A (0,0)| := by
  obtain ⟨hc,hd⟩ := continuous ha
  have h : |face A 0| ≤ load A 0 := by
    apply le_of_tendsto_of_tendsto (f := fun r => |face A r|)
      (g := load A) (b := 𝓝[>] (0:ℝ)) (hc.abs.continuousWithinAt) hd.continuousWithinAt
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
    have hp : (r,r) ∈ domain := ⟨(abs_of_pos hr.1).le,hr.2⟩
    have eqn := law ha he hp
    let p := jet A (r,r)
    have e : r*face A r = -(t*(f (r,r*p.y)*Real.sqrt (length r r p)^3)) := by
      apply eq_neg_of_add_eq_zero_left
      unfold face
      dsimp only at eqn ⊢
      convert eqn using 2
      ring
    apply le_of_mul_le_mul_left _ hr.1
    rw [show r*|face A r| = |r*face A r| by rw [abs_mul,abs_of_pos hr.1],e,abs_neg,abs_mul,abs_mul,
      abs_of_nonneg ht.1,abs_of_nonneg (show 0 ≤ Real.sqrt (length r r p)^3 by positivity)]
    apply (mul_le_of_le_one_left (by positivity) ht.2).trans
    apply (mul_le_mul_of_nonneg_right (hf (r,r*p.y)) (by positivity)).trans_eq
    change 2/10^30 * |r*p.y| * _ = r * (2/10^30 * |p.y| * _)
    rw [abs_mul,abs_of_pos hr.1]
    ring
  have hz := Drive.Outer.axis_deriv (ha.1.contDiffAt (x := (0,0))) (ha.2 _)
  dsimp only [face,load] at h
  rw [(vertex _).1,(vertex _).2,Real.sqrt_one,one_pow,mul_one,
      show (jet A (0,0)).b = 0 from hz,mul_zero,add_zero] at h
  exact h

theorem bounded {x y : ℝ} (hx : |x| ≤ 10^9) (hy : |y| ≤ 10^9)
    (h : |16*y+8*x^3-9*x| ≤ 2/10^30 * |x|) : |x| ≤ 2000 := by
  have he : |8*x^3| ≤ 3*10^10 := by
    rw [show 8*x^3 = 16*y+8*x^3-9*x + (9*x-16*y) by ring]
    apply (abs_add_le ..).trans
    apply (add_le_add h (abs_sub ..)).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<9),abs_of_pos (by norm_num : (0:ℝ)<16)]
    linarith
  rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<8)] at he
  by_contra! ht
  linarith [pow_le_pow_left₀ (by norm_num) ht.le 3]

open Drive

theorem tip (h : Prepared a f A t) (hf : ∀ p, |f p| ≤ 2/10^30 * |p.2|) :
    |dr (A-a) (0,0)| ≤ 1e-11 ∧ dt (A-a) (0,0) = 0 := by
  have hp : ((0:ℝ),0) ∈ domain := by norm_num [domain]
  have ha := h.seed.amplitude
  have hV := Band.difference ha h.amp
  have hs := at_tip ha (reference h.seed).start ⟨zero_le_one,le_rfl⟩ hf
  have hs' := at_tip h.amp h.eqn ⟨h.param.1.le,h.param.2⟩ hf
  have h₀ := h.sharp.size 0 (by decide) _ hp
  have h₁ := h.sharp.size 1 (by decide) _ hp
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  have hd : |dr a (0,0)| ≤ 10^9 := by
    have hh := (fderiv ℝ a (0,0)).le_opNorm ((1:ℝ),(0:ℝ))
    simpa [dr,Prod.norm_def,Real.norm_eq_abs] using
      hh.trans (mul_le_mul_of_nonneg_right (h₁.trans (by norm_num : (10:ℝ)^9-100 ≤ 10^9))
        (norm_nonneg _))
  have hb := bounded (h₀.trans (by norm_num)) hd hs
  have hv : |A (0,0) - a (0,0)| ≤ 8e-19 := h.small.inner _ hp (by norm_num)
  have hb' : |A (0,0)| ≤ 2001 := by
    have hsum := (abs_add_le (A (0,0)-a (0,0)) (a (0,0))).trans (add_le_add hv hb)
    rw [sub_add_cancel] at hsum
    exact hsum.trans (by norm_num)
  have hc : |A (0,0)^3 - a (0,0)^3| ≤ 1e-11 := by
    rw [show A (0,0)^3 - a (0,0)^3 =
      (A (0,0)-a (0,0)) * (A (0,0)^2 + A (0,0)*a (0,0) + a (0,0)^2) by ring,abs_mul]
    apply (mul_le_mul hv ((abs_add_le ..).trans
      (add_le_add_left (abs_add_le ..) _)) (abs_nonneg _) (by norm_num)).trans
    rw [abs_pow,abs_mul,abs_pow]
    calc
      _ ≤ 8e-19 * (((2001:ℝ)^2+2001*2000)+2000^2) := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨?_,Outer.axis_deriv hV.1.contDiffAt (hV.2 _)⟩
  rw [dr,fderiv_sub (h.amp.1.differentiable (by simp) _) (ha.1.differentiable (by simp) _),
    sub_apply]
  change |dr A (0,0)-dr a (0,0)| ≤ _
  rw [abs_le] at hs hs' hv hc ⊢
  constructor <;> linarith

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
