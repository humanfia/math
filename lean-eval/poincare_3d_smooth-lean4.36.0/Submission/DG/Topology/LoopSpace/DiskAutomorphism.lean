-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Complex/DiskAutomorphism/Basic.lean, DifferentialGeometry/Analysis/Complex/DiskAutomorphism/Argument.lean, DifferentialGeometry/Analysis/Complex/DiskAutomorphism/Transitivity.lean, DifferentialGeometry/Topology/LoopSpace/SpanningDisk/Reparametrization.lean, DifferentialGeometry/Topology/LoopSpace/DiskAutomorphism.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk
import Submission.DG.Topology.LoopSpace.WeaklyMonotone

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Complex/DiskAutomorphism/Basic.lean ======
section


noncomputable section

open scoped ComplexConjugate

namespace Complex

def diskMoebius (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

theorem diskMoebius_denominator_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have ht : ‖conj a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz) ha
  rw [← h, norm_one] at ht
  exact (lt_irrefl 1) ht

theorem normSq_diskMoebius_identity (a z : ℂ) :
    normSq (1 - conj a * z) - normSq (z - a) =
      (1 - normSq a) * (1 - normSq z) := by
  simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]
  ring

theorem norm_diskMoebius_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖diskMoebius a z‖ ≤ 1 := by
  have hden := diskMoebius_denominator_ne_zero ha hz
  have ha' : normSq a < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hz' : normSq z ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hi := normSq_diskMoebius_identity a z
  have hn : normSq (z - a) ≤ normSq (1 - conj a * z) := by nlinarith
  have hsq : normSq (diskMoebius a z) ≤ 1 := by
    rw [diskMoebius, normSq_div, div_le_one (normSq_pos.mpr hden)]
    exact hn
  rw [normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (diskMoebius a z)]

theorem norm_diskMoebius_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskMoebius a z‖ < 1 := by
  have hden := diskMoebius_denominator_ne_zero ha hz.le
  have ha' : normSq a < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hz' : normSq z < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hi := normSq_diskMoebius_identity a z
  have hn : normSq (z - a) < normSq (1 - conj a * z) := by nlinarith
  have hsq : normSq (diskMoebius a z) < 1 := by
    rw [diskMoebius, normSq_div, div_lt_one (normSq_pos.mpr hden)]
    exact hn
  rw [normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (diskMoebius a z)]

theorem diskMoebius_denominator_re_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    0 < (1 - conj a * z).re := by
  have hnorm : ‖conj a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz) ha
  have h := re_le_norm (conj a * z)
  simp only [sub_re, one_re]
  linarith

theorem norm_diskMoebius_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖diskMoebius a z‖ = 1 := by
  have hden := diskMoebius_denominator_ne_zero ha hz.le
  have hz' : normSq z = 1 := by rw [normSq_eq_norm_sq, hz]; norm_num
  have hi := normSq_diskMoebius_identity a z
  rw [hz'] at hi
  have hn : normSq (z - a) = normSq (1 - conj a * z) := by linarith
  have hsq : normSq (diskMoebius a z) = 1 := by
    rw [diskMoebius, normSq_div, hn, div_self (ne_of_gt (normSq_pos.mpr hden))]
  rw [normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (diskMoebius a z)]

theorem diskMoebius_eq_mul_conj_div {a z : ℂ} (hz : ‖z‖ = 1) :
    diskMoebius a z = z * conj (1 - conj a * z) / (1 - conj a * z) := by
  unfold diskMoebius
  congr 1
  have hc : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num
  simp only [map_sub, map_one, map_mul, conj_conj]
  calc
    z - a = z - a * (z * conj z) := by rw [hc, mul_one]
    _ = z * (1 - a * conj z) := by ring

theorem diskMoebius_neg_apply {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskMoebius (-a) (diskMoebius a z) = z := by
  have hden := diskMoebius_denominator_ne_zero ha hz
  have ha' : ‖-a‖ < 1 := by simpa using ha
  have hinv := diskMoebius_denominator_ne_zero ha' (norm_diskMoebius_le_one ha hz)
  unfold diskMoebius at hinv ⊢
  simp only [map_neg, sub_neg_eq_add, neg_mul] at hinv ⊢
  apply (div_eq_iff hinv).mpr
  have hden' : 1 - z * conj a ≠ 0 := by simpa only [mul_comm] using hden
  field_simp [hden, hden']
  ring

theorem hasDerivAt_diskMoebius {a z : ℂ} (hz : 1 - conj a * z ≠ 0) :
    HasDerivAt (diskMoebius a) ((1 - normSq a) / (1 - conj a * z) ^ 2) z := by
  have hn : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hd : HasDerivAt (fun w : ℂ => 1 - conj a * w) (-conj a) z := by
    convert! (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (conj a)) using 1
    simp
  have h := hn.div hd hz
  convert! h using 1
  rw [← mul_conj a]
  ring

theorem hasDerivAt_const_mul_diskMoebius (η : ℂ) {a z : ℂ} (hz : 1 - conj a * z ≠ 0) :
    HasDerivAt (fun w => η * diskMoebius a w)
      (η * ((1 - normSq a) / (1 - conj a * z) ^ 2)) z :=
  (hasDerivAt_diskMoebius hz).const_mul η

theorem diskMoebius_sub {a z w : ℂ} (hz : 1 - conj a * z ≠ 0) (hw : 1 - conj a * w ≠ 0) :
    diskMoebius a z - diskMoebius a w =
      (1 - normSq a) * (z - w) / ((1 - conj a * z) * (1 - conj a * w)) := by
  unfold diskMoebius
  rw [← mul_conj a]
  have hz' : 1 - z * conj a ≠ 0 := by simpa only [mul_comm] using hz
  have hw' : 1 - w * conj a ≠ 0 := by simpa only [mul_comm] using hw
  field_simp [hz, hw, hz', hw']
  ring

theorem one_sub_norm_le_norm_diskMoebius_denominator {a z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖a‖ ≤ ‖1 - conj a * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (conj a * z)
  rw [norm_one, norm_mul, norm_conj] at h
  have hm := mul_le_of_le_one_right (norm_nonneg a) hz
  linarith

theorem dist_diskMoebius_le {a z w : ℂ} (ha : ‖a‖ < 1)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    dist (diskMoebius a z) (diskMoebius a w) ≤ (1 + ‖a‖) / (1 - ‖a‖) * dist z w := by
  have hzden := diskMoebius_denominator_ne_zero ha hz
  have hwden := diskMoebius_denominator_ne_zero ha hw
  have hza := one_sub_norm_le_norm_diskMoebius_denominator (a := a) hz
  have hwa := one_sub_norm_le_norm_diskMoebius_denominator (a := a) hw
  have ha0 := norm_nonneg a
  have hp : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  have hs : 0 ≤ 1 - normSq a := by rw [normSq_eq_norm_sq]; nlinarith
  rw [dist_eq_norm, diskMoebius_sub hzden hwden, norm_div, norm_mul, norm_mul,
    ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    normSq_eq_norm_sq, dist_eq_norm]
  have hd : (1 - ‖a‖)^2 ≤ ‖1 - conj a * z‖ * ‖1 - conj a * w‖ := by
    nlinarith [mul_le_mul hza hwa hp.le (norm_nonneg (1 - conj a * z))]
  calc
    (1 - ‖a‖ ^ 2) * ‖z - w‖ / (‖1 - conj a * z‖ * ‖1 - conj a * w‖) ≤
        (1 - ‖a‖ ^ 2) * ‖z - w‖ / (1 - ‖a‖)^2 :=
      div_le_div_of_nonneg_left (mul_nonneg (by nlinarith) (norm_nonneg _)) (sq_pos_of_pos hp) hd
    _ = (1 + ‖a‖) / (1 - ‖a‖) * ‖z - w‖ := by field_simp; ring

def diskAutomorphism (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun z := ⟨η * diskMoebius a z, by
    rw [mem_closedBall_zero_iff, norm_mul, hη, one_mul]
    exact norm_diskMoebius_le_one ha (mem_closedBall_zero_iff.mp z.property)⟩
  invFun z := ⟨diskMoebius (-a) (conj η * z), by
    rw [mem_closedBall_zero_iff]
    apply norm_diskMoebius_le_one (by simpa using ha)
    rw [norm_mul, norm_conj, hη, one_mul]
    exact mem_closedBall_zero_iff.mp z.property⟩
  left_inv z := by
    apply Subtype.ext
    dsimp
    have hc : conj η * η = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hη]; norm_num
    rw [← mul_assoc, hc, one_mul]
    exact diskMoebius_neg_apply ha (mem_closedBall_zero_iff.mp z.property)
  right_inv z := by
    apply Subtype.ext
    dsimp
    have hnorm : ‖conj η * (z : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_conj, hη, one_mul]
      exact mem_closedBall_zero_iff.mp z.property
    have hinv := diskMoebius_neg_apply (a := -a) (by simpa using ha) hnorm
    simp only [neg_neg] at hinv
    rw [hinv, ← mul_assoc, mul_conj, normSq_eq_norm_sq, hη]
    norm_num
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_const.mul
    apply Continuous.div (G₀ := ℂ)
    · exact continuous_subtype_val.sub continuous_const
    · exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
    · intro z
      exact diskMoebius_denominator_ne_zero ha (mem_closedBall_zero_iff.mp z.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.div (G₀ := ℂ)
    · exact (continuous_const.mul continuous_subtype_val).sub continuous_const
    · exact continuous_const.sub
        (continuous_const.mul (continuous_const.mul continuous_subtype_val))
    · intro z
      apply diskMoebius_denominator_ne_zero (by simpa using ha)
      rw [norm_mul, norm_conj, hη, one_mul]
      exact mem_closedBall_zero_iff.mp z.property

theorem coe_diskAutomorphism_apply (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1)
    (z : Metric.closedBall (0 : ℂ) 1) :
    (diskAutomorphism a η ha hη z : ℂ) = η * diskMoebius a z := rfl

theorem lipschitz_diskAutomorphism (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    LipschitzWith ⟨(1 + ‖a‖) / (1 - ‖a‖), by positivity⟩ (diskAutomorphism a η ha hη) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (η * diskMoebius a z) (η * diskMoebius a w) ≤ _
  rw [dist_eq_norm, ← mul_sub, norm_mul, hη, one_mul, ← dist_eq_norm]
  exact dist_diskMoebius_le ha (mem_closedBall_zero_iff.mp z.property)
    (mem_closedBall_zero_iff.mp w.property)

theorem lipschitz_diskAutomorphism_symm (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    LipschitzWith ⟨(1 + ‖a‖) / (1 - ‖a‖), by positivity⟩ (diskAutomorphism a η ha hη).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hnorm (v : Metric.closedBall (0 : ℂ) 1) : ‖conj η * (v : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_conj, hη, one_mul]
    exact mem_closedBall_zero_iff.mp v.property
  have h := dist_diskMoebius_le (a := -a) (by simpa using ha) (hnorm z) (hnorm w)
  change dist (diskMoebius (-a) (conj η * (z : ℂ)))
    (diskMoebius (-a) (conj η * (w : ℂ))) ≤ (1 + ‖a‖) / (1 - ‖a‖) * dist (z : ℂ) (w : ℂ)
  convert! h using 1
  simp only [norm_neg, dist_eq_norm, ← mul_sub, norm_mul, norm_conj, hη, one_mul]

def diskAutomorphismCircle (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) : Circle ≃ₜ Circle where
  toFun z := ⟨η * diskMoebius a z, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_mul, hη, one_mul]
    exact norm_diskMoebius_eq_one ha (Circle.norm_coe z)⟩
  invFun z := ⟨diskMoebius (-a) (conj η * z), by
    apply mem_sphere_zero_iff_norm.mpr
    apply norm_diskMoebius_eq_one (by simpa using ha)
    rw [norm_mul, norm_conj, hη, Circle.norm_coe, one_mul]⟩
  left_inv z := by
    apply Subtype.ext
    dsimp
    have hc : conj η * η = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hη]; norm_num
    rw [← mul_assoc, hc, one_mul]
    exact diskMoebius_neg_apply ha (Circle.norm_coe z).le
  right_inv z := by
    apply Subtype.ext
    dsimp
    have hn : ‖conj η * (z : ℂ)‖ ≤ 1 := by rw [norm_mul, norm_conj, hη, Circle.norm_coe, one_mul]
    have hi := diskMoebius_neg_apply (a := -a) (by simpa using ha) hn
    simp only [neg_neg] at hi
    rw [hi, ← mul_assoc, mul_conj, normSq_eq_norm_sq, hη]
    norm_num
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_const.mul
    apply Continuous.div (G₀ := ℂ)
    · exact continuous_subtype_val.sub continuous_const
    · exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
    · intro z
      exact diskMoebius_denominator_ne_zero ha (Circle.norm_coe z).le
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.div (G₀ := ℂ)
    · exact (continuous_const.mul continuous_subtype_val).sub continuous_const
    · exact continuous_const.sub
        (continuous_const.mul (continuous_const.mul continuous_subtype_val))
    · intro z
      apply diskMoebius_denominator_ne_zero (by simpa using ha)
      rw [norm_mul, norm_conj, hη, Circle.norm_coe, one_mul]

theorem coe_diskAutomorphismCircle_apply (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1)
    (z : Circle) : (diskAutomorphismCircle a η ha hη z : ℂ) = η * diskMoebius a z := rfl

end Complex

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/DiskAutomorphism/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/DiskAutomorphism/Argument.lean ======
section


noncomputable section

open Set
open scoped ComplexConjugate ContDiff

namespace Complex

def diskBoundaryArgumentLift (a η : ℂ) (t : ℝ) : ℝ :=
  t + arg η / (2 * Real.pi) - arg (1 - conj a * exp ((2 * Real.pi * t : ℝ) * I)) / Real.pi

theorem contDiff_diskBoundaryArgumentLift {a : ℂ} (ha : ‖a‖ < 1) (η : ℂ) :
    ContDiff ℝ ∞ (diskBoundaryArgumentLift a η) := by
  have hf : ContDiff ℝ ∞ (fun t : ℝ => (1 : ℂ) - conj a * exp ((2 * Real.pi * t : ℝ) * I)) := by
    have hreal : ContDiff ℝ ∞ (fun t : ℝ => 2 * Real.pi * t) :=
      contDiff_const.mul contDiff_id
    have hce : ContDiff ℝ ∞ (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * I) :=
      (ofRealCLM.contDiff.comp hreal).mul contDiff_const
    exact contDiff_const.sub (contDiff_const.mul
      (((show ContDiff ℂ ∞ exp from contDiff_exp).restrict_scalars ℝ).comp hce))
  have hs (t : ℝ) : 1 - conj a * exp ((2 * Real.pi * t : ℝ) * I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    exact Or.inl (diskMoebius_denominator_re_pos ha (norm_exp_ofReal_mul_I _).le)
  have hl : ContDiff ℝ ∞ (fun t : ℝ => log (1 - conj a * exp ((2 * Real.pi * t : ℝ) * I))) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact ((contDiffAt_log (n := ∞) (hs t)).restrict_scalars ℝ).comp t hf.contDiffAt
  have harg : ContDiff ℝ ∞ (fun t : ℝ => arg (1 - conj a * exp ((2 * Real.pi * t : ℝ) * I))) := by
    simpa only [Function.comp_def, imCLM_apply, log_im] using imCLM.contDiff.comp hl
  exact (contDiff_id.add contDiff_const).sub (harg.div_const _)

private theorem exp_period_one (t : ℝ) :
    exp ((2 * Real.pi * (t + 1) : ℝ) * I) = exp ((2 * Real.pi * t : ℝ) * I) := by
  have h : ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * I =
      ((2 * Real.pi * t : ℝ) : ℂ) * I + 2 * Real.pi * I := by push_cast; ring
  rw [h, exp_add, exp_two_pi_mul_I, mul_one]

theorem diskBoundaryArgumentLift_add_one (a η : ℂ) (t : ℝ) :
    diskBoundaryArgumentLift a η (t + 1) = diskBoundaryArgumentLift a η t + 1 := by
  unfold diskBoundaryArgumentLift
  rw [exp_period_one]
  ring

private theorem exp_neg_two_arg_mul_I {z : ℂ} (hz : z ≠ 0) :
    exp (((-2 * arg z : ℝ) : ℂ) * I) = conj z / z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : exp ((arg z : ℂ) * I) = z / ‖z‖ := by
    apply (eq_div_iff hn).mpr
    simpa only [mul_comm] using norm_mul_exp_arg_mul_I z
  have hc : conj (exp ((arg z : ℂ) * I)) = exp (-((arg z : ℂ) * I)) := by
    rw [← exp_conj]
    congr 1
    simp
  have hp : exp (((-2 * arg z : ℝ) : ℂ) * I) =
      exp (-((arg z : ℂ) * I)) / exp ((arg z : ℂ) * I) := by
    rw [← exp_sub]
    congr 1
    push_cast
    ring
  rw [hp, ← hc, he, map_div₀, conj_ofReal]
  field_simp

theorem exp_diskBoundaryArgumentLift {a η : ℂ} (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) (t : ℝ) :
    exp ((2 * Real.pi * diskBoundaryArgumentLift a η t : ℝ) * I) =
      η * ((exp ((2 * Real.pi * t : ℝ) * I) - a) /
        (1 - conj a * exp ((2 * Real.pi * t : ℝ) * I))) := by
  let z : ℂ := exp ((2 * Real.pi * t : ℝ) * I)
  let d : ℂ := 1 - conj a * z
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  have hd : d ≠ 0 := by
    intro h
    have hp := diskMoebius_denominator_re_pos ha hz.le
    change 0 < d.re at hp
    simp [h] at hp
  have heta : exp ((arg η : ℂ) * I) = η := by
    simpa [hη] using norm_mul_exp_arg_mul_I η
  have hangle : ((2 * Real.pi * diskBoundaryArgumentLift a η t : ℝ) : ℂ) * I =
      ((2 * Real.pi * t : ℝ) : ℂ) * I + (arg η : ℂ) * I + ((-2 * arg d : ℝ) : ℂ) * I := by
    dsimp [diskBoundaryArgumentLift, d, z]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  rw [hangle, exp_add, exp_add, heta, exp_neg_two_arg_mul_I hd]
  change z * η * (conj d / d) = η * ((z - a) / d)
  have hzz : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num
  have hzd : z * conj d = z - a := by
    dsimp [d]
    simp only [map_sub, map_one, map_mul, conj_conj]
    rw [show z * (1 - a * conj z) = z - a * (z * conj z) by ring, hzz, mul_one]
  rw [← mul_div_assoc, show z * η * conj d = η * (z * conj d) by ring, hzd, mul_div_assoc]

end Complex

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/DiskAutomorphism/Argument.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/DiskAutomorphism/Transitivity.lean ======
section


noncomputable section

open scoped ComplexConjugate

namespace Complex

private theorem norm_cayley_disk_parameter_lt_one {p α β : ℂ}
    (hp : ‖p‖ = 1) (hβα : ‖β‖ < ‖α‖) :
    ‖-p * conj β / conj α‖ < 1 := by
  have hα : 0 < ‖α‖ := lt_of_le_of_lt (norm_nonneg β) hβα
  simpa only [norm_div, norm_mul, norm_neg, norm_conj, hp, one_mul] using
    (div_lt_one hα).mpr hβα

private theorem norm_cayley_disk_rotation {p q α : ℂ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hα : α ≠ 0) :
    ‖q * conj α / (p * α)‖ = 1 := by
  simp only [norm_div, norm_mul, norm_conj, hq, hp, one_mul]
  exact div_self (norm_ne_zero_iff.mpr hα)

theorem diskMoebius_eq_of_cayley_coefficients {p q α β z : ℂ}
    (hp : ‖p‖ = 1) (hα : α ≠ 0) :
    (q * conj α / (p * α)) * diskMoebius (-p * conj β / conj α) z =
      q * (conj α * z + conj β * p) / (α * p + β * z) := by
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have hαc : conj α ≠ 0 := norm_ne_zero_iff.mp (by
    rw [norm_conj]
    exact norm_ne_zero_iff.mpr hα)
  have hpconj : conj p = p⁻¹ := by
    rw [Complex.inv_def, normSq_eq_norm_sq, hp]
    simp
  have hd : 1 - conj (-p * conj β / conj α) * z =
      (α * p + β * z) / (α * p) := by
    simp only [map_div₀, map_mul, map_neg, conj_conj, hpconj]
    field_simp [hp₀, hα]
    ring
  rw [diskMoebius, hd]
  field_simp [hp₀, hα, hαc]
  ring

theorem diskMoebius_cayley_affine_parameters (p q : ℂ) (l m : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hl : 0 < l) :
    let α : ℂ := (l + 1 : ℝ) - I * (m : ℂ)
    let β : ℂ := (l - 1 : ℝ) + I * (m : ℂ)
    let a : ℂ := -p * conj β / conj α
    let η : ℂ := q * conj α / (p * α)
    ‖a‖ < 1 ∧ ‖η‖ = 1 ∧
      (∀ z : ℂ,
        η * diskMoebius a z = q * (conj α * z + conj β * p) / (α * p + β * z)) ∧
      η * diskMoebius a p = q := by
  let α : ℂ := (l + 1 : ℝ) - I * (m : ℂ)
  let β : ℂ := (l - 1 : ℝ) + I * (m : ℂ)
  let a : ℂ := -p * conj β / conj α
  let η : ℂ := q * conj α / (p * α)
  change ‖a‖ < 1 ∧ ‖η‖ = 1 ∧
    (∀ z : ℂ,
      η * diskMoebius a z = q * (conj α * z + conj β * p) / (α * p + β * z)) ∧
    η * diskMoebius a p = q
  have hdiff : normSq α - normSq β = 4 * l := by
    dsimp only [α, β]
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re, I_im]
    ring
  have hβα : ‖β‖ < ‖α‖ := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hdiff
    nlinarith [norm_nonneg α, norm_nonneg β]
  have hα : α ≠ 0 := norm_ne_zero_iff.mp
    (ne_of_gt (lt_of_le_of_lt (norm_nonneg β) hβα))
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have hab : α + β = ((2 * l : ℝ) : ℂ) := by
    dsimp only [α, β]
    simp only [ofReal_add, ofReal_sub, ofReal_mul, ofReal_one, ofReal_ofNat]
    ring
  have hden : α * p + β * p ≠ 0 := by
    rw [← add_mul, hab]
    exact mul_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hl.ne')) hp₀
  refine ⟨norm_cayley_disk_parameter_lt_one hp hβα,
    norm_cayley_disk_rotation hp hq hα, ?_, ?_⟩
  · intro z
    exact diskMoebius_eq_of_cayley_coefficients hp hα
  · have hc : conj α + conj β = α + β := by
      calc
        conj α + conj β = conj (α + β) := (map_add _ _ _).symm
        _ = ((2 * l : ℝ) : ℂ) := by simp only [hab, conj_ofReal]
        _ = α + β := hab.symm
    calc
      η * diskMoebius a p =
          q * (conj α * p + conj β * p) / (α * p + β * p) :=
        diskMoebius_eq_of_cayley_coefficients hp hα
      _ = q := by
        simp only [← add_mul, hc]
        exact mul_div_cancel_right₀ q (by simpa only [add_mul] using hden)

end Complex

end

noncomputable section

namespace Real

theorem strictMonoOn_neg_cos_div_sin :
    StrictMonoOn (fun u : ℝ => -cos u / sin u) (Set.Ioo 0 Real.pi) := by
  intro u hu v hv huv
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have hsv : 0 < sin v := sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have hsin : 0 < sin (v - u) :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr huv) (by linarith [hu.1, hv.2])
  rw [sin_sub] at hsin
  apply (div_lt_div_iff₀ hsu hsv).mpr
  nlinarith

theorem strictMonoOn_neg_cot_pi :
    StrictMonoOn (fun t : ℝ => -cos (Real.pi * t) / sin (Real.pi * t)) (Set.Ioo 0 1) := by
  intro s hs t ht hst
  apply strictMonoOn_neg_cos_div_sin
  · exact ⟨mul_pos pi_pos hs.1, by nlinarith [pi_pos, hs.2]⟩
  · exact ⟨mul_pos pi_pos ht.1, by nlinarith [pi_pos, ht.2]⟩
  · exact mul_lt_mul_of_pos_left hst pi_pos

end Real

namespace Complex

theorem exp_two_mul_I_eq_neg_cot_fraction {u : ℝ} (hu : Real.sin u ≠ 0) :
    exp (((2 * u : ℝ) : ℂ) * I) =
      (((-Real.cos u / Real.sin u : ℝ) : ℂ) - I) /
        (((-Real.cos u / Real.sin u : ℝ) : ℂ) + I) := by
  let x : ℝ := -Real.cos u / Real.sin u
  have hs : (Real.sin u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
  have hminus : (x : ℂ) - I = -exp ((u : ℂ) * I) / (Real.sin u : ℂ) := by
    rw [exp_ofReal_mul_I]
    dsimp only [x]
    simp only [ofReal_div, ofReal_neg]
    field_simp [hs]
    ring
  have hplus : (x : ℂ) + I =
      -exp (((-u : ℝ) : ℂ) * I) / (Real.sin u : ℂ) := by
    rw [exp_ofReal_mul_I]
    dsimp only [x]
    simp only [Real.cos_neg, Real.sin_neg, ofReal_div, ofReal_neg]
    field_simp [hs]
    ring
  change exp (((2 * u : ℝ) : ℂ) * I) = ((x : ℂ) - I) / ((x : ℂ) + I)
  rw [hminus, hplus, div_div_div_cancel_right₀ hs, neg_div_neg_eq, ← exp_sub]
  congr 1
  simp only [ofReal_mul, ofReal_ofNat, ofReal_neg]
  ring

theorem exp_two_pi_mul_I_eq_neg_cot_fraction {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    exp (((2 * Real.pi * t : ℝ) : ℂ) * I) =
      (((-Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) - I) /
        (((-Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) + I) := by
  have hs : Real.sin (Real.pi * t) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (by nlinarith [Real.pi_pos, ht.2])).ne'
  simpa only [mul_assoc] using exp_two_mul_I_eq_neg_cot_fraction hs

end Complex

end

noncomputable section

open Set
open scoped ComplexConjugate

namespace Complex

private theorem cayley_fraction_apply (p q : ℂ) (l m x : ℝ)
    (hp : ‖p‖ = 1) (hl : 0 < l) :
    let α : ℂ := (l + 1 : ℝ) - I * (m : ℂ)
    let β : ℂ := (l - 1 : ℝ) + I * (m : ℂ)
    (q * conj α / (p * α)) *
      diskMoebius (-p * conj β / conj α) (p * ((x : ℂ) - I) / ((x : ℂ) + I)) =
      q * (((l * x + m : ℝ) : ℂ) - I) / (((l * x + m : ℝ) : ℂ) + I) := by
  let α : ℂ := (l + 1 : ℝ) - I * (m : ℂ)
  let β : ℂ := (l - 1 : ℝ) + I * (m : ℂ)
  have ha : α ≠ 0 := by
    intro h
    have hh := congrArg re h
    simp [α] at hh
    linarith
  have hx : (x : ℂ) + I ≠ 0 := by
    intro h
    have hh := congrArg im h
    norm_num at hh
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  change (q * conj α / (p * α)) *
      diskMoebius (-p * conj β / conj α) (p * ((x : ℂ) - I) / ((x : ℂ) + I)) = _
  rw [diskMoebius_eq_of_cayley_coefficients hp ha]
  have hn : conj α * (p * ((x : ℂ) - I) / ((x : ℂ) + I)) + conj β * p =
      2 * p * (((l * x + m : ℝ) : ℂ) - I) / ((x : ℂ) + I) := by
    dsimp [α, β]
    push_cast
    simp only [map_sub, map_add, map_mul, conj_ofReal, conj_I, map_one]
    field_simp [hx]
    ring_nf
    simp [I_sq]
  have hd : α * p + β * (p * ((x : ℂ) - I) / ((x : ℂ) + I)) =
      2 * p * (((l * x + m : ℝ) : ℂ) + I) / ((x : ℂ) + I) := by
    dsimp [α, β]
    push_cast
    field_simp [hx]
    ring_nf
    simp [I_sq]
  rw [hn, hd, ← mul_div_assoc, div_div_div_cancel_right₀ hx]
  rw [show q * (2 * p * (((l * x + m : ℝ) : ℂ) - I)) =
    (2 * p) * (q * (((l * x + m : ℝ) : ℂ) - I)) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hp0)

theorem exists_diskMoebius_cayley_triple
    (p q : ℂ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁ < x₂) (hy : y₁ < y₂) :
    ∃ a η : ℂ, ‖a‖ < 1 ∧ ‖η‖ = 1 ∧ η * diskMoebius a p = q ∧
      η * diskMoebius a (p * ((x₁ : ℂ) - I) / ((x₁ : ℂ) + I)) =
        q * ((y₁ : ℂ) - I) / ((y₁ : ℂ) + I) ∧
      η * diskMoebius a (p * ((x₂ : ℂ) - I) / ((x₂ : ℂ) + I)) =
        q * ((y₂ : ℂ) - I) / ((y₂ : ℂ) + I) := by
  let l : ℝ := (y₂ - y₁) / (x₂ - x₁)
  let m : ℝ := y₁ - l * x₁
  have hl : 0 < l := div_pos (sub_pos.mpr hy) (sub_pos.mpr hx)
  have h1 : l * x₁ + m = y₁ := by dsimp [m]; ring
  have h2 : l * x₂ + m = y₂ := by
    dsimp [m, l]
    field_simp [ne_of_gt (sub_pos.mpr hx)]
    ring
  let α : ℂ := (l + 1 : ℝ) - I * (m : ℂ)
  let β : ℂ := (l - 1 : ℝ) + I * (m : ℂ)
  let a : ℂ := -p * conj β / conj α
  let η : ℂ := q * conj α / (p * α)
  obtain ⟨ha, hη, _, h0⟩ := diskMoebius_cayley_affine_parameters p q l m hp hq hl
  refine ⟨a, η, ha, hη, h0, ?_, ?_⟩
  · simpa only [h1] using cayley_fraction_apply p q l m x₁ hp hl
  · simpa only [h2] using cayley_fraction_apply p q l m x₂ hp hl

end Complex

end

noncomputable section

open Set
open scoped ComplexConjugate

namespace Complex

private theorem exp_eq_cayley_fraction_of_lt {s t : ℝ} (hst : s < t) (ht : t < s + 1) :
    exp ((2 * Real.pi * t : ℝ) * I) =
      exp ((2 * Real.pi * s : ℝ) * I) *
        (((-Real.cos (Real.pi * (t - s)) / Real.sin (Real.pi * (t - s)) : ℝ) : ℂ) - I) /
        (((-Real.cos (Real.pi * (t - s)) / Real.sin (Real.pi * (t - s)) : ℝ) : ℂ) + I) := by
  have h : exp ((2 * Real.pi * t : ℝ) * I) =
      exp ((2 * Real.pi * s : ℝ) * I) * exp ((2 * Real.pi * (t - s) : ℝ) * I) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [h, exp_two_pi_mul_I_eq_neg_cot_fraction ⟨sub_pos.mpr hst, by linarith⟩,
    mul_div_assoc]

theorem exists_diskMoebius_map_cyclic_triples
    (s₀ s₁ s₂ t₀ t₁ t₂ : ℝ)
    (hs₁ : s₀ < s₁) (hs₂ : s₁ < s₂) (hs₃ : s₂ < s₀ + 1)
    (ht₁ : t₀ < t₁) (ht₂ : t₁ < t₂) (ht₃ : t₂ < t₀ + 1) :
    ∃ a η : ℂ, ‖a‖ < 1 ∧ ‖η‖ = 1 ∧
      η * diskMoebius a (exp ((2 * Real.pi * s₀ : ℝ) * I)) =
        exp ((2 * Real.pi * t₀ : ℝ) * I) ∧
      η * diskMoebius a (exp ((2 * Real.pi * s₁ : ℝ) * I)) =
        exp ((2 * Real.pi * t₁ : ℝ) * I) ∧
      η * diskMoebius a (exp ((2 * Real.pi * s₂ : ℝ) * I)) =
        exp ((2 * Real.pi * t₂ : ℝ) * I) := by
  let x (t : ℝ) := -Real.cos (Real.pi * t) / Real.sin (Real.pi * t)
  have hsx : x (s₁ - s₀) < x (s₂ - s₀) :=
    Real.strictMonoOn_neg_cot_pi ⟨sub_pos.mpr hs₁, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hty : x (t₁ - t₀) < x (t₂ - t₀) :=
    Real.strictMonoOn_neg_cot_pi ⟨sub_pos.mpr ht₁, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨a, η, ha, hη, h0, h1, h2⟩ := exists_diskMoebius_cayley_triple
    (exp ((2 * Real.pi * s₀ : ℝ) * I)) (exp ((2 * Real.pi * t₀ : ℝ) * I))
    (norm_exp_ofReal_mul_I _) (norm_exp_ofReal_mul_I _)
    (x (s₁ - s₀)) (x (s₂ - s₀)) (x (t₁ - t₀)) (x (t₂ - t₀)) hsx hty
  refine ⟨a, η, ha, hη, h0, ?_, ?_⟩
  · rw [exp_eq_cayley_fraction_of_lt hs₁ (hs₂.trans hs₃),
      exp_eq_cayley_fraction_of_lt ht₁ (ht₂.trans ht₃)]
    exact h1
  · rw [exp_eq_cayley_fraction_of_lt (hs₁.trans hs₂) hs₃,
      exp_eq_cayley_fraction_of_lt (ht₁.trans ht₂) ht₃]
    exact h2

end Complex

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/DiskAutomorphism/Transitivity.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/SpanningDisk/Reparametrization.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

theorem diskTrace_comp_of_map_boundary {M : Type*} [TopologicalSpace M]
    (u : C(closedDisk, M)) (φ : C(closedDisk, closedDisk)) (δ : C(loopCircle, loopCircle))
    (hboundary : ∀ θ, φ (diskBoundary θ) = diskBoundary (δ θ)) :
    diskTrace (u.comp φ) = (diskTrace u).comp δ := by
  ext θ
  exact congrArg u (hboundary θ)

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/SpanningDisk/Reparametrization.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/DiskAutomorphism.lean ======
section


noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Topology

def diskAutomorphismBoundary (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    loopCircle ≃ₜ loopCircle :=
  ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
    (Complex.diskAutomorphismCircle a η ha hη)).trans
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm

theorem diskAutomorphismBoundary_toCircle (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1)
    (θ : loopCircle) :
    AddCircle.toCircle (diskAutomorphismBoundary a η ha hη θ) =
      Complex.diskAutomorphismCircle a η ha hη (AddCircle.toCircle θ) := by
  have h := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply
    (Complex.diskAutomorphismCircle a η ha hη (AddCircle.toCircle θ))
  simpa only [diskAutomorphismBoundary, Homeomorph.trans_apply,
    AddCircle.homeomorphCircle_apply] using h

theorem diskAutomorphism_diskBoundary (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1)
    (θ : loopCircle) :
    Complex.diskAutomorphism a η ha hη (diskBoundary θ) =
      diskBoundary (diskAutomorphismBoundary a η ha hη θ) := by
  apply Subtype.ext
  change η * Complex.diskMoebius a (AddCircle.toCircle θ) =
    (AddCircle.toCircle (diskAutomorphismBoundary a η ha hη θ) : ℂ)
  rw [diskAutomorphismBoundary_toCircle, Complex.coe_diskAutomorphismCircle_apply]


private theorem strictMono_of_continuous_circle_lift
    (δ : loopCircle ≃ₜ loopCircle) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : ∀ t, f (t + 1) = f t + 1)
    (hlift : ∀ t : ℝ, (f t : loopCircle) = δ (t : loopCircle)) : StrictMono f := by
  have hper : Function.Periodic (fun t => f t - t) 1 := by
    intro t
    dsimp only
    rw [hp]
    ring
  have hinj : Function.Injective f := by
    intro x y hxy
    have he : (x : loopCircle) = (y : loopCircle) := by
      apply δ.injective
      rw [← hlift x, ← hlift y, hxy]
    have hz : ((x - y : ℝ) : loopCircle) = 0 := by rw [AddCircle.coe_sub, he, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
    have hn' : x = y + (n : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hn
      linarith
    have hi := hper.int_mul n y
    simp only [mul_one] at hi
    rw [← hn', hxy] at hi
    linarith
  rcases hf.strictMono_of_inj hinj with hmono | hanti
  · exact hmono
  · have h := hanti (show (0 : ℝ) < 1 by norm_num)
    have h1 := hp 0
    simp only [zero_add] at h1
    linarith

theorem diskBoundaryArgumentLift_coe (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) (t : ℝ) :
    (Complex.diskBoundaryArgumentLift a η t : loopCircle) =
      diskAutomorphismBoundary a η ha hη (t : loopCircle) := by
  apply (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
  simp only [AddCircle.homeomorphCircle_apply]
  rw [diskAutomorphismBoundary_toCircle]
  apply Subtype.ext
  rw [Complex.coe_diskAutomorphismCircle_apply, AddCircle.toCircle_apply_mk,
    AddCircle.toCircle_apply_mk]
  simp only [Circle.coe_exp, div_one]
  exact Complex.exp_diskBoundaryArgumentLift ha hη t


theorem exists_smooth_circleDeg1Lift_diskAutomorphismBoundary
    (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    ∃ h : CircleDeg1Lift, ContDiff ℝ ∞ h ∧ StrictMono h ∧
      ∀ t : ℝ, (h t : loopCircle) = diskAutomorphismBoundary a η ha hη (t : loopCircle) := by
  have hs := Complex.contDiff_diskBoundaryArgumentLift ha η
  have hm := strictMono_of_continuous_circle_lift (diskAutomorphismBoundary a η ha hη)
    (Complex.diskBoundaryArgumentLift a η) hs.continuous
    (Complex.diskBoundaryArgumentLift_add_one a η) (diskBoundaryArgumentLift_coe a η ha hη)
  let h : CircleDeg1Lift :=
    { toFun := Complex.diskBoundaryArgumentLift a η
      monotone' := hm.monotone
      map_add_one' := Complex.diskBoundaryArgumentLift_add_one a η }
  exact ⟨h, hs, hm, diskBoundaryArgumentLift_coe a η ha hη⟩

theorem exists_continuous_circleDeg1Lift_diskAutomorphismBoundary
    (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    ∃ h : CircleDeg1Lift, Continuous h ∧ StrictMono h ∧
      ∀ t : ℝ, (h t : loopCircle) = diskAutomorphismBoundary a η ha hη (t : loopCircle) := by
  obtain ⟨h, hs, hm, he⟩ := exists_smooth_circleDeg1Lift_diskAutomorphismBoundary a η ha hη
  exact ⟨h, hs.continuous, hm, he⟩

end DifferentialGeometry.Topology

end

noncomputable section

open Set
open scoped ComplexConjugate



namespace DifferentialGeometry.Topology

theorem exists_diskAutomorphismBoundary_map_cyclic_triples
    (s₀ s₁ s₂ t₀ t₁ t₂ : ℝ)
    (hs₁ : s₀ < s₁) (hs₂ : s₁ < s₂) (hs₃ : s₂ < s₀ + 1)
    (ht₁ : t₀ < t₁) (ht₂ : t₁ < t₂) (ht₃ : t₂ < t₀ + 1) :
    ∃ a η : ℂ, ∃ ha : ‖a‖ < 1, ∃ hη : ‖η‖ = 1,
      diskAutomorphismBoundary a η ha hη (s₀ : loopCircle) = (t₀ : loopCircle) ∧
      diskAutomorphismBoundary a η ha hη (s₁ : loopCircle) = (t₁ : loopCircle) ∧
      diskAutomorphismBoundary a η ha hη (s₂ : loopCircle) = (t₂ : loopCircle) := by
  obtain ⟨a, η, ha, hη, h0, h1, h2⟩ :=
    Complex.exists_diskMoebius_map_cyclic_triples s₀ s₁ s₂ t₀ t₁ t₂ hs₁ hs₂ hs₃ ht₁ ht₂ ht₃
  have hconv {s t : ℝ}
      (h : η * Complex.diskMoebius a (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) :
      diskAutomorphismBoundary a η ha hη (s : loopCircle) = (t : loopCircle) := by
    apply (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
    simp only [AddCircle.homeomorphCircle_apply]
    rw [diskAutomorphismBoundary_toCircle]
    apply Subtype.ext
    rw [Complex.coe_diskAutomorphismCircle_apply, AddCircle.toCircle_apply_mk,
      AddCircle.toCircle_apply_mk]
    simpa only [Circle.coe_exp, div_one] using h
  exact ⟨a, η, ha, hη, hconv h0, hconv h1, hconv h2⟩

theorem exists_diskAutomorphismBoundary_three_point_normalization
    (σ : C(loopCircle, loopCircle)) (f : CircleDeg1Lift) (hf : Continuous f)
    (hσ : ∀ t : ℝ, (f t : loopCircle) = σ (t : loopCircle))
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    ∃ a η : ℂ, ∃ ha : ‖a‖ < 1, ∃ hη : ‖η‖ = 1,
      σ (diskAutomorphismBoundary a η ha hη 0) = 0 ∧
      σ (diskAutomorphismBoundary a η ha hη (p : loopCircle)) = (p : loopCircle) ∧
      σ (diskAutomorphismBoundary a η ha hη (q : loopCircle)) = (q : loopCircle) := by
  have hsur := (CircleDeg1Lift.continuous_iff_surjective f).mp hf
  obtain ⟨s₀, hs₀⟩ := hsur 0
  obtain ⟨s₁, hs₁⟩ := hsur p
  obtain ⟨s₂, hs₂⟩ := hsur q
  have h01 : s₀ < s₁ := by
    by_contra h
    have hh := f.monotone (le_of_not_gt h)
    rw [hs₀, hs₁] at hh
    linarith
  have h12 : s₁ < s₂ := by
    by_contra h
    have hh := f.monotone (le_of_not_gt h)
    rw [hs₁, hs₂] at hh
    linarith
  have h20 : s₂ < s₀ + 1 := by
    by_contra h
    have hh := f.monotone (le_of_not_gt h)
    rw [f.map_add_one, hs₀, hs₂] at hh
    linarith
  obtain ⟨a, η, ha, hη, h0, h1, h2⟩ :=
    exists_diskAutomorphismBoundary_map_cyclic_triples 0 p q s₀ s₁ s₂ hp hpq
      (by simpa using hq) h01 h12 h20
  refine ⟨a, η, ha, hη, ?_, ?_, ?_⟩
  · simpa only [AddCircle.coe_zero, h0, ← hσ, hs₀] using congrArg σ h0
  · rw [h1, ← hσ, hs₁]
  · rw [h2, ← hσ, hs₂]

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/DiskAutomorphism.lean ======
