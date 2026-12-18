import Submission.Obl.Clifford__gaussianProfile.Guarded
import Submission.Obl.Clifford__gaussianDriveClosed
import Submission.Obl.Clifford__gaussianDriveStep

/-! # The physical graph controlled by slopes of the signed height -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (dt dr Function2)
open Submission.Lib.CliffordTriangle.Triangle (Data chart time target)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStrip (strip Signed)
open Submission.Lib.CliffordAngularProfile (change total change_velocity change_domain)
open Submission.Lib.CliffordStripDrive
open Submission.Obl.Clifford__gaussianDriveStep (Chart)
open Submission.Obl.Clifford__stripDrivenStep.Graph (slopes ratio)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive

abbrev Pair := ℝ × ℝ

structure Range (A : Function2) : Prop where
  margin : Margins (1/100) A
  cap : ∀ p ∈ domain, |A p| ≤ 10^10 ∧ |dr (time A) p| ≤ 10^10 ∧ dt (time A) p ≤ 10^10

structure Leaf where
  A : Function2
  G : Function2
  matchG : Chart A G
  range : Range A

namespace Leaf
variable (s : Leaf) {p z : Pair}

def speed (p : Pair) := dt s.G (chart s.A p) + 2*p.1*s.A p

theorem speed_mul (p : Pair) : s.speed p * dt (time s.A) p = 1+p.1*s.A p^2 := by
  have h := CliffordTriangle.Triangle.slope_eq s.matchG.data s.matchG.eq s.matchG.reg.smooth p.1 p.2
  rw [Prod.mk.eta] at h
  rw [speed,add_mul,h,sub_add_cancel]

theorem speed_bounds (hp : p ∈ domain) : 1/10^10 ≤ s.speed p ∧ s.speed p ≤ 10^23 := by
  have h := s.range.cap p hp
  have hr := (abs_nonneg _).trans hp.1
  have h' : s.A p ^ 2 ≤ 10^20 := by nlinarith [sq_abs (s.A p),h.1,abs_nonneg (s.A p)]
  have hd := s.matchG.data.slope p
  constructor
  · apply le_of_mul_le_mul_right _ hd
    rw [speed_mul]
    linarith [h.2.2,mul_nonneg hr (sq_nonneg (s.A p))]
  · apply le_of_mul_le_mul_right _ hd
    rw [speed_mul]
    linarith [s.range.margin.slope p hp,
      mul_le_of_le_one_left (sq_nonneg (s.A p)) hp.2]

theorem radial (hp : p ∈ domain) :
    dr s.G (chart s.A p) = -(dr (time s.A) p * s.speed p) - p.2 * s.A p^2 := by
  obtain ⟨hh,h⟩ := slopes s.matchG.data.smooth s.matchG.reg.smooth
    (Eventually.of_forall s.matchG.eq) hp
  have h' := congrArg CliffordSupport.Quadratic.Coeff.r h
  change -dr (time s.A) p - dt (time s.A) p * (p.2*s.A p^2/(1+p.1*s.A p^2)) =
    ratio s.A p * dr s.G (chart s.A p) at h'
  have hy : dt (time s.A) p * (p.2*s.A p^2/(1+p.1*s.A p^2)) =
    ratio s.A p * (p.2*s.A p^2) := by
    change _ = dt (time s.A) p / _ * _
    ring
  rw [hy] at h'
  change s.speed p * ratio s.A p = 1 at hh
  linear_combination -s.speed p*h' - (dr s.G (chart s.A p) + p.2*s.A p^2)*hh

theorem angular_bound (hw : z ∈ strip s.G) : ‖fderiv ℝ s.G z‖ ≤ 10^35 := by
  obtain ⟨p,rfl⟩ := CliffordTriangle.Triangle.chart_surjective s.matchG.data z
  have hp := (s.matchG.mem _).mp hw
  obtain ⟨ha,hr,_⟩ := s.range.cap _ hp
  have hs := s.speed_bounds hp
  have hv : |s.speed p| ≤ 10^23 := by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.2
  have hq : |p.2*s.A p^2| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (s.A p))]
    linarith [s.range.margin.upper _ hp]
  have h₁ : |dr s.G (chart s.A p)| ≤ 10^34 := by
    rw [s.radial hp]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_mul]
    linarith [mul_le_mul hr hv (abs_nonneg _) (by norm_num)]
  have h₂ : |dt s.G (chart s.A p)| ≤ 10^24 := by
    rw [show dt s.G (chart s.A p) = s.speed p - 2*p.1*s.A p from (add_sub_cancel_right ..).symm]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ((abs_nonneg _).trans hp.1))]
    linarith [mul_le_of_le_one_left (abs_nonneg (s.A p)) hp.2]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖CliffordTriangle.Cylinder.D _ _ _‖ ≤ _
  rw [CliffordTriangle.Cylinder.D_split,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  have hx : |v.1| ≤ ‖v‖ := norm_fst_le v
  have hy : |v.2| ≤ ‖v‖ := norm_snd_le v
  linarith [mul_le_mul hx h₁ (abs_nonneg _) (norm_nonneg v),
    mul_le_mul hy h₂ (abs_nonneg _) (norm_nonneg v),norm_nonneg v]

theorem signed : CliffordGraph.SmoothOdd (change s.G) :=
  ⟨CliffordAngularProfile.smooth_change s.matchG.reg.smooth,
    CliffordAngularProfile.change_turn s.matchG.reg.toSigned⟩

theorem guard : CliffordTransport.Guard (change s.G) (1/10^24) := by
  intro z hz
  obtain ⟨p,h⟩ := CliffordTriangle.Triangle.chart_surjective s.matchG.data (total z)
  have hp := (s.matchG.mem p).mp (h.symm ▸ (change_domain _ _).mp hz)
  have hy : z.2 = p.2*s.A p := congrArg Prod.snd h.symm
  have hr : z.1 = p.1 - (p.2*s.A p)^2 := by
    have he : z.1+z.2^2 = p.1 := congrArg Prod.fst h.symm
    rw [← hy,← he,add_sub_cancel_right]
  have hu := s.range.margin.upper p hp
  have ha := (s.range.cap _ hp).1
  constructor
  · rw [hy,abs_mul,hr,mul_pow]
    have h₁ := mul_le_mul_of_nonneg_left ha (abs_nonneg p.2)
    have h₂ := mul_le_mul_of_nonneg_left hu (abs_nonneg p.2)
    rw [← mul_assoc,← sq,sq_abs] at h₂
    linarith [hp.1,abs_nonneg p.2]
  intro σ hσ
  let b := σ - p.2*s.A p^2
  have hb : 1/100 ≤ |b| ∧ |b| ≤ 2 := by
    have hm : |p.2*s.A p^2| ≤ 1-1/100 := by
      rwa [abs_mul,abs_of_nonneg (sq_nonneg (s.A p))]
    constructor
    · linarith [abs_sub_abs_le_abs_sub σ (p.2*s.A p^2)]
    · linarith [abs_sub σ (p.2*s.A p^2)]
  let P := change s.G z - σ*z.1
  let Q := CliffordTransport.slope (change s.G) z σ
  have he : s.speed p * b = -(Q*b) - (2*s.A p)*P := by
    have hd := change_velocity s.matchG.reg.smooth z 1
    rw [mul_one,one_mul] at hd
    have hσ' : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
    unfold speed P Q CliffordTransport.slope b
    rw [hd,change,← h,s.matchG.eq,hr,hy,target]
    linear_combination (2*s.A p*p.2)*hσ'
  have h₀ : 1/10^10 * (1/100) ≤ |s.speed p*b| := by
    rw [abs_mul]
    exact mul_le_mul ((s.speed_bounds hp).1.trans (le_abs_self _)) hb.1 (by norm_num)
      (abs_nonneg _)
  rw [he] at h₀
  have h₄ := h₀.trans (abs_sub _ _)
  rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at h₄
  change _ ≤ |P| + |Q|
  linarith [mul_le_mul_of_nonneg_left hb.2 (abs_nonneg Q),
    mul_le_mul_of_nonneg_right ha (abs_nonneg P),abs_nonneg Q,abs_nonneg P]

theorem first :
    ∃ C : ℝ, ∀ s : Leaf, ∀ z ∈ CliffordGraph.domain (change s.G),
      ‖CliffordElliptic.oneJet (change s.G) z‖ ≤ C := by
  have hc : Continuous (fderiv ℝ total) :=
    (CliffordAngularProfile.smooth_total.fderiv_right (by simp : ∞ + 1 ≤ ∞)).continuous
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Pair) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 (10^35*M),fun s z hz => ?_⟩
  have hv := Submission.Obl.Clifford__prescribedLocalStep.Differences.norm_le hz
  have hd := ((s.matchG.reg.smooth.differentiable (by simp) (total z)).hasFDerivAt.comp z
    (CliffordAngularProfile.smooth_total.differentiable (by simp) z).hasFDerivAt).neg
  rw [CliffordElliptic.oneJet,Prod.norm_def,show fderiv ℝ (change s.G) z = _ from hd.fderiv,
    norm_neg]
  refine max_le_max ((show ‖change s.G z‖ ≤ z.1 from hz.1).trans
    (by linarith [hz.2,sq_nonneg z.2])) ?_
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul (s.angular_bound ((change_domain _ _).mp hz))
      (hM _ (mem_closedBall_zero_iff.mpr hv)) (norm_nonneg _) (by positivity))

end Leaf
end Submission.Obl.Clifford__gaussianProfile.Drive
