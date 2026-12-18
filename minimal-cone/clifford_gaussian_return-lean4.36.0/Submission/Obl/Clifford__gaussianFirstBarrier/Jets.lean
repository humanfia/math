import Submission.Obl.Clifford__gaussianFirstBarrier.Gain
import Submission.Obl.Clifford__trialAmplitudeJets.TransferReal
import Submission.Lib.CliffordSignedSystem.Transfer
import Submission.Lib.CliffordStripSigned

/-! ## Bounds for mixed second and third derivatives of the trial -/
open Set Metric
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordThinTrial (Sharp inside)
open Submission.Lib.CliffordTriangle.Triangle (time)
open Submission.Lib.CliffordTriangle.Cylinder (D_split)
open Submission.Lib.CliffordSignedSystem (component transfer)
open Submission.Lib.CliffordStripCommute (swap shift_r dr_at dt_at)
open Submission.Lib.CliffordStripSigned (domain_convex)
open Submission.Lib.CliffordSlicePositive (deriv_even)
open Submission.Obl.Clifford__trialAmplitudeJets.Transfer (time_hessian)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian.Base
variable {a : Function2} {r q : ℝ} {p : ℝ × ℝ}

theorem Hess (ha : Sharp a) (hp : p ∈ domain) :
    ‖iteratedFDeriv ℝ 2 a p‖ ≤ 1e6 := by
  obtain ⟨s,hs,hu⟩ := transfer ha.amplitude.1 2 p
  have h := ha.high (p.1,s) (inside ⟨hs.trans hp.1,hp.2⟩) 2 (by decide) (by decide)
  exact hu.trans (h.trans (by norm_num))

theorem third (ha : Sharp a) (hp : p ∈ domain) :
    ‖iteratedFDeriv ℝ 3 a p‖ ≤ 1e9 :=
  (ha.size 3 le_rfl _ hp).trans (by norm_num)

theorem two_norm (a : Function2) (p : ℝ × ℝ) :
    ‖fderiv ℝ (fderiv ℝ a) p‖ = ‖iteratedFDeriv ℝ 2 a p‖ := by
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]

theorem scale_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (r : ℝ) (x : V) :
    ‖r • x‖ = ‖r‖ * ‖x‖ := norm_smul _ _

theorem weighted (ha : Sharp a) (hp : p ∈ domain) :
    |p.2| * ‖iteratedFDeriv ℝ 2 a p‖ ≤ 1000+2*‖fderiv ℝ a p‖ := by
  have ht : ‖fderiv ℝ (fderiv ℝ (time a)) p‖ ≤ 1000 := by
    rw [two_norm]
    exact (ha.high _ (inside hp) 1 le_rfl (by decide)).trans (by norm_num)
  rw [← two_norm,← Real.norm_eq_abs,← scale_norm p.2 (fderiv ℝ (fderiv ℝ a) p)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h₂ (u : ℝ × ℝ) : ‖u.2‖ ≤ ‖u‖ := by simp [Prod.norm_def]
  have h₃ (u v : ℝ × ℝ) : ‖u.2 * fderiv ℝ a p v‖ ≤ ‖u‖ * (‖fderiv ℝ a p‖ * ‖v‖) := by
    rw [norm_mul]
    exact mul_le_mul (h₂ u) ((fderiv ℝ a p).le_opNorm _) (norm_nonneg _) (norm_nonneg _)
  have h₄ := ((fderiv ℝ (fderiv ℝ (time a)) p u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ (time a)) p).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _))
  change ‖p.2*fderiv ℝ (fderiv ℝ a) p u v‖ ≤ _
  rw [show p.2*fderiv ℝ (fderiv ℝ a) p u v =
    fderiv ℝ (fderiv ℝ (time a)) p u v - (u.2*fderiv ℝ a p v + v.2*fderiv ℝ a p u) by
      rw [time_hessian ha.amplitude.1]; ring]
  apply (norm_sub_le ..).trans
  apply (add_le_add h₄ ((norm_add_le ..).trans (add_le_add (h₃ u v) (h₃ v u)))).trans
  exact le_of_eq (by ring)

theorem prod_norm (q : ℝ) : ‖((0:ℝ),q)‖ = |q| := by
  simp [Prod.norm_def,Real.norm_eq_abs]

theorem dt_smooth (ha : Sharp a) : ContDiff ℝ ∞ (dt a) :=
  (ha.amplitude.1.fderiv_right (by simp)).clm_apply contDiff_const

theorem dt_bound (ha : Sharp a) (hp : p ∈ domain) : ‖fderiv ℝ (dt a) p‖ ≤ 1e6 := by
  rw [← norm_iteratedFDeriv_one]
  exact (component ha.amplitude.1 (v := (0,1)) (by simp [Prod.norm_def]) 1 p).trans (Hess ha hp)

theorem dt_lip (ha : Sharp a) {s : ℝ × ℝ} (hp : p ∈ domain) (hs : s ∈ domain) :
    ‖fderiv ℝ (dt a) s-fderiv ℝ (dt a) p‖ ≤ 1e9 * ‖s-p‖ := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ (dt a)) := (dt_smooth ha).fderiv_right (by simp)
  apply domain_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.differentiable (by simp) x) _ hp hs
  intro x hx
  rw [two_norm]
  exact (component ha.amplitude.1 (v := (0,1)) (by simp [Prod.norm_def]) 2 x).trans (third ha hx)

theorem dt_zero (ha : Sharp a) (r : ℝ) : dt a (r,0) = 0 ∧ dr (dt a) (r,0) = 0 := by
  have hz (r : ℝ) : dt a (r,0) = 0 := by
    have h := (deriv_even ha.amplitude.1 ha.amplitude.2 r 0).2
    rw [neg_zero] at h
    linarith
  have hd := shift_r ((dt_smooth ha).differentiable (by simp) (r,0))
  simp_rw [hz] at hd
  exact ⟨hz r,hd.unique (hasDerivAt_const _ _)⟩

theorem quotient (ha : Sharp a) (hp : (r,q) ∈ domain) (hq : q ≠ 0) :
    |(read a (r,q)).c / q| ≤ 1e6 ∧
    |((read (dx a) (r,q)).c-(read a (r,q)).c / q) / q| ≤ 2e9 := by
  let P := (r,q)
  let Q := (r,(0:ℝ))
  have h₀ : Q ∈ domain := ⟨by change |(0:ℝ)| ≤ r; rw [abs_zero]; exact (abs_nonneg q).trans hp.1,hp.2⟩
  have hd : ‖Q-P‖ = |q| := by rw [show Q-P = (0,-q) by simp [P,Q],prod_norm,abs_neg]
  have hz := dt_zero ha r
  have h₁ := (show fderiv ℝ (dt a) P (Q-P) = _ from D_split (dt a) (Q-P) P)
  rw [show Q-P = (0,-q) by simp [P,Q]] at h₁
  have he : dt (dx a) P = dr (dt a) P + dt (dt a) P := by
    rw [show dx a = dr a + dt a from rfl,dt,fderiv_add
      ((dr_at ha.amplitude.1.contDiffAt).differentiableAt (by simp))
      ((dt_at ha.amplitude.1.contDiffAt).differentiableAt (by simp)),← swap ha.amplitude.1.contDiffAt]
    rfl
  have hs := (dt_smooth ha).differentiable (by simp)
  have hn := abs_pos.mpr hq
  rw [read,read,(physical _).2,(physical _).2]
  change |dt a P/q| ≤ _ ∧ |(dt (dx a) P-dt a P/q)/q| ≤ _
  rw [abs_div,abs_div,div_le_iff₀ hn,div_le_iff₀ hn,he]
  constructor
  · have hu := domain_convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hs x) (fun x hx => dt_bound ha hx) h₀ hp
    rw [norm_sub_rev P,hd,show dt a Q = 0 from hz.1,sub_zero,Real.norm_eq_abs] at hu
    exact hu
  have hu : |dr (dt a) P| ≤ 1e9 * |q| := by
    have hh := (fderiv ℝ (dt a) P-fderiv ℝ (dt a) Q).le_opNorm ((1:ℝ),(0:ℝ))
    rw [sub_apply,show fderiv ℝ (dt a) Q (1,0) = 0 from hz.2,sub_zero,
      Real.norm_eq_abs] at hh
    have hj := dt_lip ha h₀ hp
    rw [norm_sub_rev P,hd] at hj
    exact hh.trans (by simpa [Prod.norm_def] using hj)
  let s := domain ∩ closedBall P |q|
  have hc : Convex ℝ s := domain_convex.inter (convex_closedBall _ _)
  have hl (x) (hx : x ∈ s) : ‖fderiv ℝ (dt a) x-fderiv ℝ (dt a) P‖ ≤ 1e9 * |q| := by
    have hh := hx.2
    rw [mem_closedBall,dist_eq_norm] at hh
    exact (dt_lip ha hp hx.1).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  have ht := hc.norm_image_sub_le_of_norm_fderiv_le' (fun x _ => hs x) hl
    ⟨hp,mem_closedBall_self hn.le⟩ ⟨h₀,by rw [mem_closedBall,dist_eq_norm,hd]⟩
  rw [Real.norm_eq_abs,show dt a Q = 0 from hz.1,show Q-P = (0,-q) by simp [P,Q],h₁,
    prod_norm,abs_neg] at ht
  have hv : |dt (dt a) P-dt a P/q| ≤ 1e9 * |q| := by
    rw [← mul_le_mul_iff_left₀ hn,← abs_mul]
    convert ht using 2
    dsimp only
    field_simp
    ring
  rw [add_sub_assoc]
  exact (abs_add_le ..).trans ((add_le_add hu hv).trans_eq (by ring))

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian.Base
