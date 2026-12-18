import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordStripDrive
import Submission.Obl.Clifford__gaussianDriveStep.Linear
import Submission.Obl.Clifford__gaussianDriveStep.Continuation
import Submission.Obl.Clifford__stripDriveClosed.Limit

/-! # One downward step at the Gaussian scale

Use the smooth extension only for constructing the global angular chart.
The linearized equation, the solution and the jet estimate depend only on
the germs of the original amplitude on the triangle. -/

open Filter Set
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular (dt)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordTriangle.Triangle (chart)
open Submission.Lib.CliffordStrip (Signed Regular strip)
open Submission.Lib.CliffordAngularProfile (change total change_angular change_domain)
open Submission.Lib.CliffordCenterDrive (normSq operator)
open Submission.Lib.CliffordImplicit (e)
open Submission.Obl.Clifford__stripDrivenStep
  (Family moved moved_amp node_zero small_remainder linear_scale allowance_pos)
open Submission.Obl.Clifford__triangleScaleInterpolation (node)
open Submission.Obl.Clifford__triangleFirstBound (reciprocal)
open Submission.Obl.Clifford__stripDriveClosed (defect_congr)
open Submission.Obl.Clifford__stripRegularity (Two)

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianDriveStep

variable {A G f : Shape} {t : ℝ}

/-- The actual step and the interpolation parameter tend to zero together. -/
theorem Chart.sequence (h : Chart A G) (hf : Signed f) (hs : Solves 1 f t A)
    (hk : TrivialKernel 1 f t A) :
    ∃ (Z : Family) (z : ℕ → Pair), ContDiff ℝ ∞ (Function.uncurry Z) ∧
      (∀ x, Amplitude (Z x)) ∧ Tendsto z atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, 0 < (z i).1 ∧ Solves 1 f (t-(z i).1) (moved A Z (z i))) := by
  obtain ⟨U,hu,hb,he⟩ := angular_sequence hf h.reg (h.prescribed hs) (h.kernel hf hs hk)
  obtain ⟨m,hm⟩ := reciprocal h.data h.reg.toSigned h.eq
  obtain ⟨F,j,hF,hj,hj'⟩ := interpolate_drive h hm hu hb
  obtain ⟨Z,hZ,ha,_,hr⟩ := recover h hm hF
  let z (i : ℕ) := (e (j i),node i)
  have hl : Tendsto e atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using! CliffordMean.scale_limit.sqrt
  have hz : Tendsto z atTop (𝓝 0) := (hl.comp hj).prodMk_nhds node_zero
  refine ⟨Z,z,hZ,ha,hz,?_⟩
  filter_upwards [hj.eventually (eventually_ge_atTop 2),hj.eventually he,hz.eventually hr]
    with i hi hsol hrec
  refine ⟨Real.sqrt_pos.mpr (CliffordProfile.scale_pos hi),fun p hp => ?_⟩
  obtain ⟨hmem,hpull⟩ := hrec (U (j i)) (hu _) (hj' i) p hp
  rw [hpull,hsol _ hmem,mul_zero]

theorem Chart.step (h : Chart A G) (hf : Signed f) (ht : 0 < t) (hs : Solves 1 f t A)
    (hk : TrivialKernel 1 f t A) :
    ∃ V, Linearized 1 f t A V 1 ∧ ∃ s, 0 < s ∧ s ≤ t ∧
      ∃ B, Amplitude B ∧ Solves 1 f (t-s) B ∧ Remainder A V B s := by
  obtain ⟨Z,z,hZ,ha,hz,he⟩ := h.sequence hf hs hk
  have hd : Linearized 1 f t A (Z 0) (-1) := by
    refine ⟨ha 0,fun p hp => ?_⟩
    apply first_order h hf.smooth hs hZ hp hz (he.mono fun _ h => h.1.ne')
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with i hi
    rw [mul_neg_one,← sub_eq_add_neg,hi.2 _ hp,mul_zero]
  have hv : Linearized 1 f t A (-Z 0) 1 := by simpa using linear_scale (-1) hd
  have hr := hz.eventually (small_remainder h.data.smooth zero_lt_one hZ)
  obtain ⟨i,⟨hi,hsol⟩,hr',hi'⟩ :=
    (he.and (hr.and (hz.fst_nhds.eventually (gt_mem_nhds ht)))).exists
  exact ⟨_,hv,_,hi,hi'.le,_,moved_amp ⟨h.data.smooth,h.data.even⟩ ha _,
    hsol,by simpa using hr' hi⟩

theorem linearized_restrict {C V : Shape} {b : ℝ}
    (ha : ContDiff ℝ ∞ A) (he : ∀ p ∈ domain, C =ᶠ[𝓝 p] A)
    (hl : Linearized 1 f t C V b) :
    Linearized 1 f t A V b := by
  refine ⟨hl.1,fun p hp => ?_⟩
  have eq (s : ℝ) : defect 1 f (t+s*b) (C+s • V) p = defect 1 f (t+s*b) (A+s • V) p := by
    have hs := ha.add (hl.1.1.const_smul s)
    apply defect_congr
    apply (Two.refl (hs.contDiffAt.of_le (by simp))).congr
    exact (he p hp).symm.add (EventuallyEq.refl _ _)
  simp_rw [← eq]
  exact hl.2 _ hp

end Submission.Obl.Clifford__gaussianDriveStep

open Submission.Obl.Clifford__gaussianDriveStep

theorem Submission.Clifford.gaussianDriveStep : ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → Submission.Lib.CliffordStripDrive.TrivialKernel 1 f t A → ∃ V : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A V 1 ∧ ∃ s : ℝ, 0 < s ∧ s ≤ t ∧ ∃ B : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude B ∧ Submission.Lib.CliffordStripDrive.Solves 1 f (t-s) B ∧ Submission.Lib.CliffordStripDrive.Remainder A V B s := by
  intro a f href t ht A ha hn hs hk
  have hroom := (href.room A ha fun j hj p hp =>
    (hn j hj p hp).trans (mul_le_mul_of_nonneg_right (sub_le_self 1 ht.1.le)
      (allowance_pos j).le)).1
  have hc : CliffordWindowChart.LocalChart A :=
    ⟨fun _ _ => .of_forall fun _ => ha.1.contDiffAt,ha.2,
      fun p hp => lt_of_lt_of_le (by norm_num) (hroom.slope p hp)⟩
  obtain ⟨C,hC,he⟩ := hc.extend fun r q hq hr =>
    (hroom.upper (r,q) ⟨hq,hr⟩).trans_lt (by norm_num)
  obtain ⟨G,h⟩ := chart_exists hC
  have hs' : Solves 1 f t C := fun p hp =>
    (defect_congr ((Two.refl (ha.1.contDiffAt.of_le (by simp))).congr (he p hp).symm)
      1 f t).trans (hs p hp)
  have hk' : TrivialKernel 1 f t C := fun V hv => hk V (linearized_restrict ha.1 he hv)
  obtain ⟨V,hv,s,hs₀,hs₁,B,hb,hsol,hr⟩ :=
    h.step ⟨href.smooth,href.odd⟩ ht.1 hs' hk'
  refine ⟨V,linearized_restrict ha.1 he hv,s,hs₀,hs₁,B,hb,hsol,fun j hj p hp => ?_⟩
  rw [← ((he p hp).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hr j hj p hp
