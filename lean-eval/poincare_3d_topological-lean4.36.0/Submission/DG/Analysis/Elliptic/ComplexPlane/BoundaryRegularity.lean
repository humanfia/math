-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ComplexPlane/BoundaryLifting.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/InteriorGradient.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/BoundaryGradient.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/BoundaryRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Submission.DG.Analysis.Integration.Integral.CompactSupportDerivative
import Submission.DG.Analysis.Schauder.Holder.CompactRegularity
import Submission.DG.Analysis.Schauder.Holder.Localization
import Submission.DG.Analysis.InnerProductSpace.Laplacian
import Submission.DG.Analysis.Elliptic.ComplexPlane.LaplacianCalculus
import Submission.DG.Analysis.Elliptic.ComplexPlane.Gradient
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Submission.DG.Analysis.Elliptic.Euclidean.WeakLaplacianRegularity
import Submission.DG.Analysis.Calculus.Cutoff.Ball
import Submission.DG.Analysis.Calculus.ContDiff.Support
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Submission.DG.Analysis.Elliptic.ComplexPlane.BoundaryGrowth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Analysis.Elliptic.ComplexPlane.Reflection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/BoundaryLifting.lean ======
section


noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology NNReal Convolution ContDiff
namespace DifferentialGeometry.Analysis

private theorem hasDerivAt_quadratic_boundary_kernel_integral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ) {b : ℝ → F}
    (hb : Continuous b) (s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => ∫ r : ℝ, (t / 2 * ρ ((s - r) / t)) • b r)
      (∫ r : ℝ, ((ρ ((s - r) / t) - (s - r) / t * deriv ρ ((s - r) / t)) / 2) • b r) t := by
  obtain ⟨R, hR, hRbound⟩ := hρc.isBounded.exists_pos_norm_le
  let T : ℝ := |t| + 1
  let S : Set ℝ := {p | p ≠ 0 ∧ |p| < T}
  have hS : IsOpen S := isOpen_ne.inter (isOpen_lt continuous_id.abs continuous_const)
  have hzero (p r : ℝ) (hp : p ∈ S) (hr : r ∉ closedBall s (T * R)) :
      ρ ((s - r) / p) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle := hRbound _ hmem
    rw [norm_div, Real.norm_eq_abs] at hle
    have hmul : ‖s - r‖ ≤ R * |p| := (div_le_iff₀ (abs_pos.mpr hp.1)).mp hle
    apply hr
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hmul.trans (by nlinarith [hp.2])
  have hq : ContinuousOn (fun p : ℝ × ℝ => (s - p.2) / p.1) (S ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_snd).div continuousOn_fst (fun p hp => hp.1.1)
  have hρd : Continuous (deriv ρ) := hρ.continuous_deriv_one
  apply hasDerivAt_integral_of_compact_support hS (isCompact_closedBall s (T * R))
    (f := fun t r => (t / 2 * ρ ((s - r) / t)) • b r)
    (f' := fun t r => ((ρ ((s - r) / t) - (s - r) / t * deriv ρ ((s - r) / t)) / 2) • b r)
  · intro p r hp hr
    rw [hzero p r hp hr, mul_zero, zero_smul]
  · exact ((continuousOn_fst.div_const 2).mul (hρ.continuous.comp_continuousOn hq)).smul
      (hb.comp continuous_snd).continuousOn
  · exact (((hρ.continuous.comp_continuousOn hq).sub
      (hq.mul (hρd.comp_continuousOn hq))).div_const 2).smul
      (hb.comp continuous_snd).continuousOn
  · intro p hp r
    have hdp : HasDerivAt (fun p : ℝ => (s - r) / p)
        (-(s - r) / p ^ 2) p := by
      have hdq := (hasDerivAt_const p (s - r)).div (hasDerivAt_id p) hp.1
      change HasDerivAt (fun p : ℝ => (s - r) / p) ((0 * p - (s - r) * 1) / p ^ 2) p at hdq
      simpa only [zero_mul, mul_one, zero_sub] using hdq
    have hdk := ((hasDerivAt_id p).div_const 2).mul
      ((hρ.differentiable one_ne_zero ((s - r) / p)).hasDerivAt.comp p hdp)
    have hp0 : p ≠ 0 := hp.1
    change HasDerivAt (fun p : ℝ => p / 2 * ρ ((s - r) / p))
      (1 / 2 * ρ ((s - r) / p) + p / 2 * (deriv ρ ((s - r) / p) * (-(s - r) / p ^ 2))) p at hdk
    have hcoeff : 1 / 2 * ρ ((s - r) / p) + p / 2 *
        (deriv ρ ((s - r) / p) * (-(s - r) / p ^ 2)) =
        (ρ ((s - r) / p) - (s - r) / p * deriv ρ ((s - r) / p)) / 2 := by
      field_simp [hp0]
      ring
    rw [hcoeff] at hdk
    exact hdk.smul_const (b r)
  · exact ⟨ht, by dsimp [T]; linarith⟩

private theorem integral_deriv_compact_kernel {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) : ∫ q, deriv ρ q = 0 := by
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hρ.differentiable one_ne_zero x).hasDerivAt)
    (hρ.continuous_deriv_one.integrable_of_hasCompactSupport hc.deriv)
    (hρ.continuous.integrable_of_hasCompactSupport hc)

private theorem integral_mul_deriv_compact_kernel {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) :
    (∫ q, q * deriv ρ q) = -(∫ q, ρ q) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := id) (u' := fun _ => 1) (v := ρ) (v' := deriv ρ)
    (fun x _ => hasDerivAt_id x)
    (fun x _ => (hρ.differentiable one_ne_zero x).hasDerivAt)
    ((continuous_id.mul hρ.continuous_deriv_one).integrable_of_hasCompactSupport hc.deriv.mul_left)
    ((continuous_const.mul hρ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((continuous_id.mul hρ.continuous).integrable_of_hasCompactSupport hc.mul_left)
  simpa using h

private theorem integral_sq_mul_deriv_deriv_compact_kernel {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hc : HasCompactSupport ρ) :
    (∫ q, q ^ 2 * deriv (deriv ρ) q) = 2 * ∫ q, ρ q := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ).2.2
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun q : ℝ => q ^ 2) (u' := fun q => 2 * q) (v := deriv ρ) (v' := deriv (deriv ρ))
    (fun x _ => by
      have hd := (hasDerivAt_id x).pow 2
      change HasDerivAt (fun q : ℝ => q ^ 2) (2 * x ^ 1 * 1) x at hd
      simpa only [pow_one, mul_one] using hd)
    (fun x _ => (hd.differentiable one_ne_zero x).hasDerivAt)
    (((continuous_id.pow 2).mul hd.continuous_deriv_one).integrable_of_hasCompactSupport hc.deriv.deriv.mul_left)
    (((continuous_const.mul continuous_id).mul hd.continuous).integrable_of_hasCompactSupport hc.deriv.mul_left)
    (((continuous_id.pow 2).mul hd.continuous).integrable_of_hasCompactSupport hc.deriv.mul_left)
  simpa only [mul_assoc, integral_const_mul, integral_mul_deriv_compact_kernel hρ1 hc, mul_neg, neg_neg] using h

private theorem integral_quadratic_laplacian_kernel {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hc : HasCompactSupport ρ) :
    (∫ q : ℝ, ((1 + q ^ 2) / 2) * deriv (deriv ρ) q) = ∫ q : ℝ, ρ q := by
  have hd : ContDiff ℝ 1 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ).2.2
  have hi : Integrable (deriv (deriv ρ)) volume := hd.continuous_deriv_one.integrable_of_hasCompactSupport hc.deriv.deriv
  have hiq : Integrable (fun q : ℝ => q ^ 2 * deriv (deriv ρ) q) volume := ((continuous_id.pow 2).mul hd.continuous_deriv_one).integrable_of_hasCompactSupport hc.deriv.deriv.mul_left
  have he (q : ℝ) : ((1 + q ^ 2) / 2) * deriv (deriv ρ) q =
      (1 / 2) * (deriv (deriv ρ) q + q ^ 2 * deriv (deriv ρ) q) := by ring
  simp_rw [he]
  rw [integral_const_mul, integral_add hi hiq, integral_deriv_compact_kernel hd hc.deriv,
    integral_sq_mul_deriv_deriv_compact_kernel hρ hc]
  ring

private theorem integral_comp_sub_mul_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (s t : ℝ) :
    (∫ q : ℝ, f (s - t * q)) = |t⁻¹| • ∫ r : ℝ, f r := by
  have h := Measure.integral_comp_mul_left (fun r => f (s - r)) t
  rwa [integral_sub_left_eq_self f volume s] at h

private theorem integral_scaled_kernel_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ → ℝ) (b : ℝ → F) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ r : ℝ, ρ ((s - r) / t) • b r) = t • ∫ q : ℝ, ρ q • b (s - t * q) := by
  have h := integral_comp_sub_mul_real (fun r => ρ ((s - r) / t) • b r) s t
  have he (q : ℝ) : (s - (s - t * q)) / t = q := by field_simp [ht.ne']; ring
  simp only [he, abs_of_pos (inv_pos.mpr ht)] at h
  rw [h, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private theorem hasDerivAt_integral_scaled_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ) {b : ℝ → F}
    (hb : Continuous b) (s t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ r : ℝ, ρ ((s - r) / t) • b r)
      (∫ r : ℝ, (deriv ρ ((s - r) / t) / t) • b r) s := by
  by_cases ht : t = 0
  · subst t
    simpa only [div_zero, zero_smul, integral_zero] using
      (hasDerivAt_const s (∫ r : ℝ, ρ 0 • b r))
  obtain ⟨R, hR, hRbound⟩ := hρc.isBounded.exists_pos_norm_le
  let B : ℝ := ‖s‖ + 1 + R * ‖t‖
  have hzero (p r : ℝ) (hp : p ∈ ball s 1) (hr : r ∉ closedBall 0 B) :
      ρ ((p - r) / t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle := hRbound _ hmem
    rw [norm_div] at hle
    have hmul : ‖p - r‖ ≤ R * ‖t‖ := (div_le_iff₀ (norm_pos_iff.mpr ht)).mp hle
    have hpbound : ‖p‖ < ‖s‖ + 1 := by
      rw [mem_ball, dist_eq_norm] at hp
      linarith [norm_sub_norm_le p s]
    have hrbound : ‖r‖ ≤ ‖p‖ + ‖p - r‖ := by
      calc
        ‖r‖ = ‖p - (p - r)‖ := by congr 1; ring
        _ ≤ ‖p‖ + ‖p - r‖ := norm_sub_le _ _
    apply hr
    rw [mem_closedBall, dist_zero_right]
    change ‖r‖ ≤ ‖s‖ + 1 + R * ‖t‖
    exact hrbound.trans (add_le_add hpbound.le hmul)
  have hq : Continuous (fun p : ℝ × ℝ => (p.1 - p.2) / t) := by fun_prop
  apply hasDerivAt_integral_of_compact_support (S := ball s 1) isOpen_ball (isCompact_closedBall 0 B)
    (f := fun s r => ρ ((s - r) / t) • b r)
    (f' := fun s r => (deriv ρ ((s - r) / t) / t) • b r)
  · intro p r hp hr
    rw [hzero p r hp hr, zero_smul]
  · exact ((hρ.continuous.comp hq).smul (hb.comp continuous_snd)).continuousOn
  · exact (((hρ.continuous_deriv_one.comp hq).div_const t).smul (hb.comp continuous_snd)).continuousOn
  · intro p hp r
    have hdp : HasDerivAt (fun s : ℝ => (s - r) / t) (1 / t) p :=
      ((hasDerivAt_id p).sub_const r).div_const t
    have h := ((hρ.differentiable one_ne_zero ((p - r) / t)).hasDerivAt.comp p hdp).smul_const (b r)
    change HasDerivAt (fun q : ℝ => ρ ((q - r) / t) • b r)
      ((deriv ρ ((p - r) / t) * (1 / t)) • b r) p at h
    simpa only [mul_one_div] using h
  · exact mem_ball_self (by norm_num)

private theorem holderWith_integral_comp_re_sub_im_mul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) {K α : ℝ≥0} (hH : HolderWith K α b) :
    HolderWith (K * (∫ q : ℝ, ‖ρ q‖ * (1 + ‖q‖) ^ (α : ℝ)).toNNReal) α
      (fun z : ℂ => ∫ q : ℝ, ρ q • b (z.re - z.im * q)) := by
  have hi (z : ℂ) : Integrable (fun q : ℝ => ρ q • b (z.re - z.im * q)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hρ.smul (hb.comp (continuous_const.sub (continuous_const.mul continuous_id)))
    · exact hc.smul_right
  have hw : Continuous (fun q : ℝ => ‖ρ q‖ * (1 + ‖q‖) ^ (α : ℝ)) := by
    apply hρ.norm.mul
    exact (continuous_const.add continuous_norm).rpow_const (fun _ => Or.inr α.coe_nonneg)
  have hwi : Integrable (fun q : ℝ => ‖ρ q‖ * (1 + ‖q‖) ^ (α : ℝ)) :=
    hw.integrable_of_hasCompactSupport hc.norm.mul_right
  have hnon : 0 ≤ ∫ q : ℝ, ‖ρ q‖ * (1 + ‖q‖) ^ (α : ℝ) :=
    integral_nonneg fun q => by positivity
  intro z w
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [coe_nndist, NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ hnon]
  rw [dist_eq_norm, ← integral_sub (hi z) (hi w)]
  have hbound (q : ℝ) : ‖ρ q • b (z.re - z.im * q) - ρ q • b (w.re - w.im * q)‖ ≤
      (‖ρ q‖ * (1 + ‖q‖) ^ (α : ℝ)) * ((K : ℝ) * dist z w ^ (α : ℝ)) := by
    rw [← smul_sub, norm_smul]
    have hq : dist (z.re - z.im * q) (w.re - w.im * q) ≤ (1 + ‖q‖) * dist z w := by
      rw [Real.dist_eq, dist_eq_norm]
      have he : z.re - z.im * q - (w.re - w.im * q) = (z - w).re - (z - w).im * q := by
        simp only [Complex.sub_re, Complex.sub_im]
        ring
      rw [he]
      calc
        |(z - w).re - (z - w).im * q| ≤ |(z - w).re| + |(z - w).im * q| := abs_sub _ _
        _ = |(z - w).re| + |(z - w).im| * ‖q‖ := by rw [abs_mul, Real.norm_eq_abs]
        _ ≤ ‖z - w‖ + ‖z - w‖ * ‖q‖ := by
          exact add_le_add (Complex.abs_re_le_norm _)
            (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (norm_nonneg _))
        _ = (1 + ‖q‖) * ‖z - w‖ := by ring
    have hh := hH.dist_le_of_le hq
    rw [dist_eq_norm] at hh
    calc
      ‖ρ q‖ * ‖b (z.re - z.im * q) - b (w.re - w.im * q)‖ ≤
          ‖ρ q‖ * ((K : ℝ) * ((1 + ‖q‖) * dist z w) ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = _ := by rw [Real.mul_rpow (by positivity) dist_nonneg]; ring
  calc
    ‖∫ q : ℝ, ρ q • b (z.re - z.im * q) - ρ q • b (w.re - w.im * q)‖ ≤
        ∫ q : ℝ, (‖ρ q‖ * (1 + ‖q‖) ^ (α : ℝ)) * ((K : ℝ) * dist z w ^ (α : ℝ)) :=
      norm_integral_le_of_norm_le (hwi.mul_const _) (Eventually.of_forall hbound)
    _ = _ := by rw [integral_mul_const]; ring

private theorem contDiffOn_integral_scaled_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ n ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : LocallyIntegrable b volume) :
    ContDiffOn ℝ n (fun z : ℂ => ∫ r : ℝ, ρ ((z.re - r) / z.im) • b r)
      {z : ℂ | z.im ≠ 0} := by
  obtain ⟨R, hR, hRbound⟩ := hc.isBounded.exists_pos_norm_le
  intro z hz
  let T : ℝ := |z.im| + 1
  let S : Set ℂ := {w | w.im ≠ 0 ∧ |w.im| < T}
  have hS : IsOpen S := (isOpen_ne.preimage Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hzS : z ∈ S := ⟨hz, by dsimp [T]; linarith⟩
  have hzero (p : ℂ) (x : ℝ) (hp : p ∈ S) (hx : x ∉ closedBall 0 (T * R)) :
      ρ (x / p.im) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle := hRbound _ hmem
    rw [norm_div, Real.norm_eq_abs] at hle
    have hmul : ‖x‖ ≤ R * |p.im| := (div_le_iff₀ (abs_pos.mpr hp.1)).mp hle
    apply hx
    rw [mem_closedBall, dist_zero_right]
    exact hmul.trans (by nlinarith [hp.2])
  have harg : ContDiffOn ℝ n (fun q : ℂ × ℝ => q.2 / q.1.im) (S ×ˢ univ) :=
    (contDiff_snd.contDiffOn : ContDiffOn ℝ n (fun q : ℂ × ℝ => q.2) (S ×ˢ univ)).div (Complex.imCLM.contDiff.comp contDiff_fst).contDiffOn (fun q hq => hq.1.1)
  have hg : ContDiffOn ℝ n (fun q : ℂ × ℝ => ρ (q.2 / q.1.im)) (S ×ˢ univ) :=
    hρ.comp_contDiffOn harg
  have h := contDiffOn_convolution_right_with_param_comp (μ := (volume : Measure ℝ))
    (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip
    (v := fun p : ℂ => p.re) Complex.reCLM.contDiff.contDiffOn
    hS (isCompact_closedBall 0 (T * R)) hzero hb hg
  have he : (fun p : ℂ => (b ⋆[(ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip, volume]
      (fun r : ℝ => ρ (r / p.im))) p.re) =
      (fun p : ℂ => ∫ r : ℝ, ρ ((p.re - r) / p.im) • b r) := by
    rfl
  rw [he] at h
  exact ((h z hzS).contDiffAt (hS.mem_nhds hzS)).contDiffWithinAt

private theorem continuous_integral_comp_re_sub_im_mul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) :
    Continuous (fun z : ℂ => ∫ q : ℝ, ρ q • b (z.re - z.im * q)) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support hc
  · apply Continuous.continuousOn
    exact (hρ.comp continuous_snd).smul (hb.comp
      ((Complex.continuous_re.comp continuous_fst).sub
        ((Complex.continuous_im.comp continuous_fst).mul continuous_snd)))
  · intro p q hp hq
    rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]

def quadraticBoundaryLifting {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ → ℝ) (b : ℝ → F) (z : ℂ) : F :=
  (z.im ^ 2 / 2) • ∫ q : ℝ, ρ q • b (z.re - z.im * q)

private theorem quadraticBoundaryLifting_of_im_pos
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ → ℝ) (b : ℝ → F) {z : ℂ} (hz : 0 < z.im) :
    quadraticBoundaryLifting ρ b z =
      (z.im / 2) • ∫ r : ℝ, ρ ((z.re - r) / z.im) • b r := by
  rw [integral_scaled_kernel_eq ρ b z.re hz, smul_smul]
  unfold quadraticBoundaryLifting
  congr 1
  ring

theorem quadraticBoundaryLifting_real
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ → ℝ) (b : ℝ → F) (s : ℝ) : quadraticBoundaryLifting ρ b (s : ℂ) = 0 := by
  simp [quadraticBoundaryLifting]

theorem contDiffOn_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ n ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : LocallyIntegrable b volume) :
    ContDiffOn ℝ n (quadraticBoundaryLifting ρ b) {z : ℂ | 0 < z.im} := by
  have h := ((Complex.imCLM.contDiff.div_const 2).contDiffOn).smul
    ((contDiffOn_integral_scaled_kernel hρ hc hb).mono (t := {z : ℂ | 0 < z.im}) (fun z hz => ne_of_gt hz))
  exact h.congr (fun z hz => quadraticBoundaryLifting_of_im_pos ρ b hz)

theorem continuous_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) :
    Continuous (quadraticBoundaryLifting ρ b) := by
  exact ((Complex.continuous_im.pow 2).div_const 2).smul
    (continuous_integral_comp_re_sub_im_mul hρ hc hb)

private theorem hasDerivAt_quadraticBoundaryLifting_normal
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ) {b : ℝ → F}
    (hb : Continuous b) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => quadraticBoundaryLifting ρ b ⟨s, t⟩)
      ((t / 2) • ∫ q : ℝ, (ρ q - q * deriv ρ q) • b (s - t * q)) t := by
  have hd := hasDerivAt_quadratic_boundary_kernel_integral hρ hρc hb s ht.ne'
  have he : (∫ r : ℝ, ((ρ ((s - r) / t) - (s - r) / t * deriv ρ ((s - r) / t)) / 2) • b r) =
      (t / 2) • ∫ q : ℝ, (ρ q - q * deriv ρ q) • b (s - t * q) := by
    rw [integral_scaled_kernel_eq (fun q => (ρ q - q * deriv ρ q) / 2) b s ht]
    simp_rw [div_eq_inv_mul, mul_smul, integral_smul, smul_smul]
    congr 1
    ring
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)] with p hp
  rw [quadraticBoundaryLifting_of_im_pos ρ b (z := ⟨s, p⟩) hp, ← integral_smul]
  congr 1
  ext r
  exact (mul_smul (p / 2) (ρ ((s - r) / p)) (b r)).symm

private theorem hasDerivAt_quadraticBoundaryLifting_tangent
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ) {b : ℝ → F}
    (hb : Continuous b) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => quadraticBoundaryLifting ρ b ⟨s, t⟩)
      ((t / 2) • ∫ q : ℝ, deriv ρ q • b (s - t * q)) s := by
  have hd := (hasDerivAt_integral_scaled_kernel hρ hρc hb s t).const_smul (t / 2)
  have he : (t / 2) • (∫ r : ℝ, (deriv ρ ((s - r) / t) / t) • b r) =
      (t / 2) • ∫ q : ℝ, deriv ρ q • b (s - t * q) := by
    rw [integral_scaled_kernel_eq (fun q => deriv ρ q / t) b s ht]
    simp_rw [div_eq_inv_mul, mul_smul, integral_smul, smul_smul]
    congr 1
    field_simp [ht.ne']
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun p => quadraticBoundaryLifting_of_im_pos ρ b ht

private def quadraticBoundaryLiftingDerivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ → ℝ) (b : ℝ → F) (z : ℂ) : ℂ →L[ℝ] F :=
  Complex.reCLM.smulRight ((z.im / 2) • ∫ q : ℝ, deriv ρ q • b (z.re - z.im * q)) +
    Complex.imCLM.smulRight ((z.im / 2) • ∫ q : ℝ, (ρ q - q * deriv ρ q) • b (z.re - z.im * q))

private theorem fderiv_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) {z : ℂ} (hz : 0 < z.im) :
    fderiv ℝ (quadraticBoundaryLifting ρ b) z = quadraticBoundaryLiftingDerivative ρ b z := by
  have hdiff := ((contDiffOn_quadraticBoundaryLifting hρ hρc hb.locallyIntegrable z hz).contDiffAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).differentiableAt one_ne_zero
  have hlineS : HasDerivAt (fun r : ℝ => (⟨r, z.im⟩ : ℂ)) 1 z.re := by
    have he : (fun r : ℝ => (⟨r, z.im⟩ : ℂ)) = (fun r : ℝ => (r : ℂ) + (z.im : ℂ) * Complex.I) := by
      funext r
      apply Complex.ext <;> simp
    rw [he]
    have h := (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * Complex.I)
    change HasDerivAt (fun r : ℝ => (r : ℂ) + (z.im : ℂ) * Complex.I) (Complex.ofRealCLM 1) z.re at h
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using h
  have hlineT : HasDerivAt (fun r : ℝ => (⟨z.re, r⟩ : ℂ)) Complex.I z.im := by
    have he : (fun r : ℝ => (⟨z.re, r⟩ : ℂ)) = (fun r : ℝ => (z.re : ℂ) + (r : ℂ) * Complex.I) := by
      funext r
      apply Complex.ext <;> simp
    rw [he]
    have h := ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add (z.re : ℂ)
    change HasDerivAt (fun r : ℝ => (z.re : ℂ) + (r : ℂ) * Complex.I) (Complex.ofRealCLM 1 * Complex.I) z.im at h
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h
  have hds : HasDerivAt (fun r : ℝ => quadraticBoundaryLifting ρ b ⟨r, z.im⟩)
      (fderiv ℝ (quadraticBoundaryLifting ρ b) z 1) z.re := by
    have h := HasFDerivAt.comp_hasDerivAt (l := quadraticBoundaryLifting ρ b)
      (l' := fderiv ℝ (quadraticBoundaryLifting ρ b) z) (f := fun r : ℝ => (⟨r, z.im⟩ : ℂ))
      z.re hdiff.hasFDerivAt hlineS
    change HasDerivAt (fun r : ℝ => quadraticBoundaryLifting ρ b ⟨r, z.im⟩)
      (fderiv ℝ (quadraticBoundaryLifting ρ b) z 1) z.re at h
    exact h
  have hdt : HasDerivAt (fun r : ℝ => quadraticBoundaryLifting ρ b ⟨z.re, r⟩)
      (fderiv ℝ (quadraticBoundaryLifting ρ b) z Complex.I) z.im := by
    have h := HasFDerivAt.comp_hasDerivAt (l := quadraticBoundaryLifting ρ b)
      (l' := fderiv ℝ (quadraticBoundaryLifting ρ b) z) (f := fun r : ℝ => (⟨z.re, r⟩ : ℂ))
      z.im hdiff.hasFDerivAt hlineT
    change HasDerivAt (fun r : ℝ => quadraticBoundaryLifting ρ b ⟨z.re, r⟩)
      (fderiv ℝ (quadraticBoundaryLifting ρ b) z Complex.I) z.im at h
    exact h
  have hs := hds.unique (hasDerivAt_quadraticBoundaryLifting_tangent hρ hρc hb z.re hz)
  have ht := hdt.unique (hasDerivAt_quadraticBoundaryLifting_normal hρ hρc hb z.re hz)
  apply ContinuousLinearMap.ext
  intro v
  have he : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    fderiv ℝ (quadraticBoundaryLifting ρ b) z v =
        v.re • fderiv ℝ (quadraticBoundaryLifting ρ b) z 1 +
          v.im • fderiv ℝ (quadraticBoundaryLifting ρ b) z Complex.I := by
      conv_lhs => rw [he]
      rw [map_add, map_smul, map_smul]
    _ = quadraticBoundaryLiftingDerivative ρ b z v := by
      rw [hs, ht]
      rfl

private theorem continuous_quadraticBoundaryLiftingDerivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) :
    Continuous (quadraticBoundaryLiftingDerivative ρ b) := by
  have hs := continuous_integral_comp_re_sub_im_mul hρ.continuous_deriv_one hc.deriv hb
  have ht := continuous_integral_comp_re_sub_im_mul
    (hρ.continuous.sub (continuous_id.mul hρ.continuous_deriv_one)) (hc.sub hc.deriv.mul_left) hb
  exact (((ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.reCLM).continuous.comp
    ((Complex.continuous_im.div_const 2).smul hs)).add
    (((ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.imCLM).continuous.comp
      ((Complex.continuous_im.div_const 2).smul ht))

private theorem hasFDerivWithinAt_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) (z : ℂ) :
    HasFDerivWithinAt (quadraticBoundaryLifting ρ b) (quadraticBoundaryLiftingDerivative ρ b z)
      {w : ℂ | 0 ≤ w.im} z := by
  have hs : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  rw [← Complex.closure_setOfPred_lt_im]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    ((contDiffOn_quadraticBoundaryLifting hρ hρc hb.locallyIntegrable).differentiableOn one_ne_zero)
    (convex_halfSpace_im_gt 0) hs
    (fun w _ => (continuous_quadraticBoundaryLifting hρ.continuous hρc hb).continuousWithinAt)
  apply (tendsto_congr' (show fderiv ℝ (quadraticBoundaryLifting ρ b) =ᶠ[𝓝[{w : ℂ | 0 < w.im}] z]
    quadraticBoundaryLiftingDerivative ρ b from ?_)).mpr
    ((continuous_quadraticBoundaryLiftingDerivative hρ hρc hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with w hw using fderiv_quadraticBoundaryLifting hρ hρc hb hw

theorem contDiffOn_one_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) :
    ContDiffOn ℝ 1 (quadraticBoundaryLifting ρ b) {z : ℂ | 0 ≤ z.im} := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt (by simp : (0 : ℕ∞ω) ≠ ∞)]
  intro z hz
  refine ⟨{z : ℂ | 0 ≤ z.im}, ?_, by simp, quadraticBoundaryLiftingDerivative ρ b, ?_, ?_⟩
  · simpa only [insert_eq_of_mem hz] using
      (self_mem_nhdsWithin : {z : ℂ | 0 ≤ z.im} ∈ 𝓝[{z : ℂ | 0 ≤ z.im}] z)
  · intro w hw
    exact hasFDerivWithinAt_quadraticBoundaryLifting hρ hρc hb w
  · exact contDiffOn_zero.mpr (continuous_quadraticBoundaryLiftingDerivative hρ hρc hb).continuousOn

theorem hasFDerivWithinAt_zero_quadraticBoundaryLifting_real
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) (s : ℝ) :
    HasFDerivWithinAt (quadraticBoundaryLifting ρ b) (0 : ℂ →L[ℝ] F) {z : ℂ | 0 ≤ z.im} (s : ℂ) := by
  simpa only [quadraticBoundaryLiftingDerivative, Complex.ofReal_im, zero_div, zero_smul,
    ContinuousLinearMap.smulRight_zero, add_zero] using
    hasFDerivWithinAt_quadraticBoundaryLifting hρ hρc hb (s : ℂ)

private theorem hasFDerivAt_linear_boundary_average
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (fun w : ℂ => (w.im / 2) • ∫ q : ℝ, ρ q • b (w.re - w.im * q))
      (Complex.reCLM.smulRight ((1 / 2 : ℝ) • ∫ q : ℝ, deriv ρ q • b (z.re - z.im * q)) +
        Complex.imCLM.smulRight ((-1 / 2 : ℝ) • ∫ q : ℝ, (q * deriv ρ q) • b (z.re - z.im * q))) z := by
  have hQ : HasFDerivAt (quadraticBoundaryLifting ρ b) (quadraticBoundaryLiftingDerivative ρ b z) z := by
    rw [← fderiv_quadraticBoundaryLifting hρ hρc hb hz]
    exact (((contDiffOn_quadraticBoundaryLifting hρ hρc hb.locallyIntegrable) z hz).contDiffAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hi := (hasDerivAt_inv hz.ne').comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hd := hi.smul hQ
  have hB : Continuous (fun q : ℝ => b (z.re - z.im * q)) := by fun_prop
  have hi0 : Integrable (fun q : ℝ => ρ q • b (z.re - z.im * q)) :=
    (hρ.continuous.smul hB).integrable_of_hasCompactSupport hρc.smul_right
  have hiq : Integrable (fun q : ℝ => (q * deriv ρ q) • b (z.re - z.im * q)) :=
    ((continuous_id.mul hρ.continuous_deriv_one).smul hB).integrable_of_hasCompactSupport hρc.deriv.mul_left.smul_right
  have hsub : (∫ q : ℝ, (ρ q - q * deriv ρ q) • b (z.re - z.im * q)) =
      (∫ q : ℝ, ρ q • b (z.re - z.im * q)) - (∫ q : ℝ, (q * deriv ρ q) • b (z.re - z.im * q)) := by
    simp_rw [sub_smul]
    exact integral_sub hi0 hiq
  have he : z.im⁻¹ • quadraticBoundaryLiftingDerivative ρ b z +
      ((-(z.im ^ 2)⁻¹) • Complex.imCLM).smulRight (quadraticBoundaryLifting ρ b z) =
      Complex.reCLM.smulRight ((1 / 2 : ℝ) • ∫ q : ℝ, deriv ρ q • b (z.re - z.im * q)) +
        Complex.imCLM.smulRight ((-1 / 2 : ℝ) • ∫ q : ℝ, (q * deriv ρ q) • b (z.re - z.im * q)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [quadraticBoundaryLiftingDerivative, quadraticBoundaryLifting,
      add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, hsub, smul_add, smul_sub, smul_smul]
    have h1 : z.im⁻¹ * (v.re * (z.im / 2)) = v.re * (1 / 2) := by field_simp [hz.ne']
    have h2 : z.im⁻¹ * (v.im * (z.im / 2)) = v.im * (1 / 2) := by field_simp [hz.ne']
    have h3 : (-(z.im ^ 2)⁻¹ * v.im) * (z.im ^ 2 / 2) = -(v.im * (1 / 2)) := by field_simp [hz.ne']
    rw [h1, h2, h3]
    module
  change HasFDerivAt (fun w : ℂ => w.im⁻¹ • quadraticBoundaryLifting ρ b w)
    (z.im⁻¹ • quadraticBoundaryLiftingDerivative ρ b z +
      ((-(z.im ^ 2)⁻¹) • Complex.imCLM).smulRight (quadraticBoundaryLifting ρ b z)) z at hd
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hz] with w hw
  unfold quadraticBoundaryLifting
  rw [smul_smul]
  congr 1
  field_simp [ne_of_gt hw]

private def quadraticBoundaryLiftingHessian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ → ℝ) (b : ℝ → F) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] F :=
  Complex.reCLM.smulRight
    (Complex.reCLM.smulRight ((1 / 2 : ℝ) • ∫ q : ℝ, deriv (deriv ρ) q • b (z.re - z.im * q)) +
      Complex.imCLM.smulRight ((-1 / 2 : ℝ) • ∫ q : ℝ, (q * deriv (deriv ρ) q) • b (z.re - z.im * q))) +
    Complex.imCLM.smulRight
      (Complex.reCLM.smulRight ((-1 / 2 : ℝ) • ∫ q : ℝ, (q * deriv (deriv ρ) q) • b (z.re - z.im * q)) +
        Complex.imCLM.smulRight ((1 / 2 : ℝ) • ∫ q : ℝ, (q ^ 2 * deriv (deriv ρ) q) • b (z.re - z.im * q)))

private theorem hasFDerivAt_quadraticBoundaryLiftingDerivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (quadraticBoundaryLiftingDerivative ρ b) (quadraticBoundaryLiftingHessian ρ b z) z := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hρd : ContDiff ℝ 1 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ).2.2
  let k : ℝ → ℝ := fun q => ρ q - q * deriv ρ q
  have hk : ContDiff ℝ 1 k := hρ1.sub (contDiff_id.mul hρd)
  have hkc : HasCompactSupport k := hρc.sub hρc.deriv.mul_left
  have hdk : deriv k = fun q : ℝ => -(q * deriv (deriv ρ) q) := by
    funext q
    have h := (hρ1.differentiable one_ne_zero q).hasDerivAt.sub
      ((hasDerivAt_id q).mul (hρd.differentiable one_ne_zero q).hasDerivAt)
    change HasDerivAt k (deriv ρ q - (1 * deriv ρ q + q * deriv (deriv ρ) q)) q at h
    rw [h.deriv]
    ring
  have hs := hasFDerivAt_linear_boundary_average hρd hρc.deriv hb hz
  have ht := hasFDerivAt_linear_boundary_average hk hkc hb hz
  rw [hdk] at ht
  have heq (q : ℝ) : q * -(q * deriv (deriv ρ) q) = -(q ^ 2 * deriv (deriv ρ) q) := by ring
  simp_rw [heq, neg_smul, integral_neg, smul_neg, neg_div, neg_smul, neg_neg] at ht
  let A := (ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.reCLM
  let B := (ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.imCLM
  have hd := (A.hasFDerivAt.comp z hs).add (B.hasFDerivAt.comp z ht)
  change HasFDerivAt (quadraticBoundaryLiftingDerivative ρ b)
    (A.comp (Complex.reCLM.smulRight ((1 / 2 : ℝ) • ∫ q : ℝ, deriv (deriv ρ) q • b (z.re - z.im * q)) +
      Complex.imCLM.smulRight ((-1 / 2 : ℝ) • ∫ q : ℝ, (q * deriv (deriv ρ) q) • b (z.re - z.im * q))) +
    B.comp (Complex.reCLM.smulRight (-((1 / 2 : ℝ) • ∫ q : ℝ, (q * deriv (deriv ρ) q) • b (z.re - z.im * q))) +
      Complex.imCLM.smulRight ((1 / 2 : ℝ) • ∫ q : ℝ, (q ^ 2 * deriv (deriv ρ) q) • b (z.re - z.im * q)))) z at hd
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [quadraticBoundaryLiftingHessian, A, B, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  module

private theorem continuous_quadraticBoundaryLiftingHessian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) : Continuous (quadraticBoundaryLiftingHessian ρ b) := by
  have hρd : ContDiff ℝ 1 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ).2.2
  have h0 := (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_integral_comp_re_sub_im_mul
    hρd.continuous_deriv_one hc.deriv.deriv hb)
  have h1 := (continuous_const (y := (-1 / 2 : ℝ))).smul (continuous_integral_comp_re_sub_im_mul
    (continuous_id.mul hρd.continuous_deriv_one) hc.deriv.deriv.mul_left hb)
  have h2 := (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_integral_comp_re_sub_im_mul
    ((continuous_id.pow 2).mul hρd.continuous_deriv_one) hc.deriv.deriv.mul_left hb)
  exact (((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] F)) Complex.reCLM).continuous.comp
      ((((ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.reCLM).continuous.comp h0).add
        (((ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.imCLM).continuous.comp h1))).add
    (((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] F)) Complex.imCLM).continuous.comp
      ((((ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.reCLM).continuous.comp h1).add
        (((ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.imCLM).continuous.comp h2)))

private theorem hasFDerivWithinAt_quadraticBoundaryLiftingDerivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) (z : ℂ) :
    HasFDerivWithinAt (quadraticBoundaryLiftingDerivative ρ b) (quadraticBoundaryLiftingHessian ρ b z)
      {w : ℂ | 0 ≤ w.im} z := by
  have hs : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  rw [← Complex.closure_setOfPred_lt_im]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun w hw => (hasFDerivAt_quadraticBoundaryLiftingDerivative hρ hρc hb hw).differentiableAt.differentiableWithinAt)
    (convex_halfSpace_im_gt 0) hs
    (fun w _ => (continuous_quadraticBoundaryLiftingDerivative hρ1 hρc hb).continuousWithinAt)
  apply (tendsto_congr' (show fderiv ℝ (quadraticBoundaryLiftingDerivative ρ b) =ᶠ[𝓝[{w : ℂ | 0 < w.im}] z]
    quadraticBoundaryLiftingHessian ρ b from ?_)).mpr
    ((continuous_quadraticBoundaryLiftingHessian hρ hρc hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with w hw using
    (hasFDerivAt_quadraticBoundaryLiftingDerivative hρ hρc hb hw).fderiv

private theorem contDiffOn_one_quadraticBoundaryLiftingDerivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) :
    ContDiffOn ℝ 1 (quadraticBoundaryLiftingDerivative ρ b) {z : ℂ | 0 ≤ z.im} := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt (by simp : (0 : ℕ∞ω) ≠ ∞)]
  intro z hz
  refine ⟨{z : ℂ | 0 ≤ z.im}, ?_, by simp, quadraticBoundaryLiftingHessian ρ b, ?_, ?_⟩
  · simpa only [insert_eq_of_mem hz] using
      (self_mem_nhdsWithin : {z : ℂ | 0 ≤ z.im} ∈ 𝓝[{z : ℂ | 0 ≤ z.im}] z)
  · intro w hw
    exact hasFDerivWithinAt_quadraticBoundaryLiftingDerivative hρ hρc hb w
  · exact contDiffOn_zero.mpr (continuous_quadraticBoundaryLiftingHessian hρ hρc hb).continuousOn

theorem contDiffOn_two_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) :
    ContDiffOn ℝ 2 (quadraticBoundaryLifting ρ b) {z : ℂ | 0 ≤ z.im} := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt (by simp : (1 : ℕ∞ω) ≠ ∞)]
  intro z hz
  refine ⟨{z : ℂ | 0 ≤ z.im}, ?_, by simp, quadraticBoundaryLiftingDerivative ρ b, ?_, ?_⟩
  · simpa only [insert_eq_of_mem hz] using
      (self_mem_nhdsWithin : {z : ℂ | 0 ≤ z.im} ∈ 𝓝[{z : ℂ | 0 ≤ z.im}] z)
  · intro w hw
    exact hasFDerivWithinAt_quadraticBoundaryLifting (hρ.of_le (by norm_num)) hρc hb w
  · exact contDiffOn_one_quadraticBoundaryLiftingDerivative hρ hρc hb

private theorem quadraticBoundaryLiftingHessian_real
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hc : HasCompactSupport ρ)
    (b : ℝ → F) (s : ℝ) :
    quadraticBoundaryLiftingHessian ρ b (s : ℂ) =
      Complex.imCLM.smulRight (Complex.imCLM.smulRight ((∫ q : ℝ, ρ q) • b s)) := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ).2.2
  have he : (1 / 2 : ℝ) * (2 * ∫ q : ℝ, ρ q) = ∫ q : ℝ, ρ q := by ring
  simp only [quadraticBoundaryLiftingHessian, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    integral_smul_const, integral_deriv_compact_kernel hd hc.deriv,
    integral_mul_deriv_compact_kernel hd hc.deriv, integral_deriv_compact_kernel hρ1 hc,
    integral_sq_mul_deriv_deriv_compact_kernel hρ hc, neg_zero, zero_smul, smul_zero,
    ContinuousLinearMap.smulRight_zero, zero_add, add_zero, smul_smul, he]

private theorem uniqueDiffOn_nonneg_im : UniqueDiffOn ℝ {z : ℂ | 0 ≤ z.im} := by
  apply uniqueDiffOn_convex (convex_halfSpace_im_ge 0)
  refine ⟨Complex.I, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hH : {z : ℂ | 0 < z.im} ∈ 𝓝 Complex.I :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)
  exact mem_of_superset hH (fun z hz => (show 0 ≤ z.im from hz.le))

private theorem fderivWithin_fderivWithin_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) {z : ℂ} (hz : 0 ≤ z.im) :
    fderivWithin ℝ (fderivWithin ℝ (quadraticBoundaryLifting ρ b) {w : ℂ | 0 ≤ w.im})
      {w : ℂ | 0 ≤ w.im} z = quadraticBoundaryLiftingHessian ρ b z := by
  have he : EqOn (fderivWithin ℝ (quadraticBoundaryLifting ρ b) {w : ℂ | 0 ≤ w.im})
      (quadraticBoundaryLiftingDerivative ρ b) {w : ℂ | 0 ≤ w.im} := by
    intro w hw
    exact (hasFDerivWithinAt_quadraticBoundaryLifting (hρ.of_le (by norm_num)) hρc hb w).fderivWithin
      (uniqueDiffOn_nonneg_im w hw)
  rw [fderivWithin_congr' he hz]
  exact (hasFDerivWithinAt_quadraticBoundaryLiftingDerivative hρ hρc hb z).fderivWithin
    (uniqueDiffOn_nonneg_im z hz)

theorem fderivWithin_two_quadraticBoundaryLifting_real
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) (s : ℝ) :
    fderivWithin ℝ (fderivWithin ℝ (quadraticBoundaryLifting ρ b) {w : ℂ | 0 ≤ w.im})
      {w : ℂ | 0 ≤ w.im} (s : ℂ) =
      Complex.imCLM.smulRight (Complex.imCLM.smulRight ((∫ q : ℝ, ρ q) • b s)) := by
  rw [fderivWithin_fderivWithin_quadraticBoundaryLifting hρ hρc hb
    (by simp : 0 ≤ (s : ℂ).im), quadraticBoundaryLiftingHessian_real hρ hρc]

theorem laplacianWithin_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) {z : ℂ} (hz : 0 ≤ z.im) :
    InnerProductSpace.laplacianWithin (quadraticBoundaryLifting ρ b) {w : ℂ | 0 ≤ w.im} z =
      ∫ q : ℝ, (((1 + q ^ 2) / 2) * deriv (deriv ρ) q) • b (z.re - z.im * q) := by
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_complexPlane _ uniqueDiffOn_nonneg_im hz]
  simp only [iteratedFDerivWithin_two_apply _ uniqueDiffOn_nonneg_im hz,
    fderivWithin_fderivWithin_quadraticBoundaryLifting hρ hρc hb hz,
    quadraticBoundaryLiftingHessian, add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    one_smul, zero_smul, zero_add, add_zero]
  have hd : ContDiff ℝ 1 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ).2.2
  have hB : Continuous (fun q : ℝ => b (z.re - z.im * q)) := by fun_prop
  have h0 : Integrable (fun q : ℝ => deriv (deriv ρ) q • b (z.re - z.im * q)) :=
    (hd.continuous_deriv_one.smul hB).integrable_of_hasCompactSupport hρc.deriv.deriv.smul_right
  have h2 : Integrable (fun q : ℝ => (q ^ 2 * deriv (deriv ρ) q) • b (z.re - z.im * q)) :=
    (((continuous_id.pow 2).mul hd.continuous_deriv_one).smul hB).integrable_of_hasCompactSupport hρc.deriv.deriv.mul_left.smul_right
  rw [← smul_add, ← integral_add h0 h2, ← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    dsimp only
    rw [← add_smul, smul_smul]
    congr 1
    ring

theorem laplacianWithin_quadraticBoundaryLifting_real
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) (s : ℝ) :
    InnerProductSpace.laplacianWithin (quadraticBoundaryLifting ρ b) {w : ℂ | 0 ≤ w.im} (s : ℂ) =
      (∫ q : ℝ, ρ q) • b s := by
  rw [laplacianWithin_quadraticBoundaryLifting hρ hρc hb (by simp : 0 ≤ (s : ℂ).im)]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, integral_smul_const,
    integral_quadratic_laplacian_kernel hρ hρc]

private theorem holderWith_clm_comp
    {X E F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : X → E} {K α : ℝ≥0} (hf : HolderWith K α f) :
    HolderWith (‖L‖₊ * K) α (fun x => L (f x)) := by
  simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul, Function.comp_def] using
    L.lipschitzWith.holderWith.comp hf

private theorem exists_holderWith_quadraticBoundaryLiftingHessian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) {K α : ℝ≥0} (hH : HolderWith K α b) :
    ∃ C : ℝ≥0, HolderWith C α (quadraticBoundaryLiftingHessian ρ b) := by
  have hd : ContDiff ℝ 1 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ).2.2
  have h0 := (holderWith_integral_comp_re_sub_im_mul hd.continuous_deriv_one hc.deriv.deriv hb hH).smul (1 / 2 : ℝ)
  have h1 := (holderWith_integral_comp_re_sub_im_mul
    (continuous_id.mul hd.continuous_deriv_one) hc.deriv.deriv.mul_left hb hH).smul (-1 / 2 : ℝ)
  have h2 := (holderWith_integral_comp_re_sub_im_mul
    ((continuous_id.pow 2).mul hd.continuous_deriv_one) hc.deriv.deriv.mul_left hb hH).smul (1 / 2 : ℝ)
  let A := (ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.reCLM
  let B := (ContinuousLinearMap.smulRightL ℝ ℂ F) Complex.imCLM
  let A' := (ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] F)) Complex.reCLM
  let B' := (ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] F)) Complex.imCLM
  have hs := (holderWith_clm_comp A h0).add (holderWith_clm_comp B h1)
  have ht := (holderWith_clm_comp A h1).add (holderWith_clm_comp B h2)
  have hs' := holderWith_clm_comp (X := ℂ) (E := ℂ →L[ℝ] F)
    (F := ℂ →L[ℝ] ℂ →L[ℝ] F) A' hs
  have ht' := holderWith_clm_comp (X := ℂ) (E := ℂ →L[ℝ] F)
    (F := ℂ →L[ℝ] ℂ →L[ℝ] F) B' ht
  have h := hs'.add ht'
  exact ⟨_, h⟩

theorem exists_holderOnWith_fderivWithin_two_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b)
    {K α : ℝ≥0} (hH : HolderWith K α b) :
    ∃ C : ℝ≥0, HolderOnWith C α
      (fderivWithin ℝ (fderivWithin ℝ (quadraticBoundaryLifting ρ b) {w : ℂ | 0 ≤ w.im})
        {w : ℂ | 0 ≤ w.im}) {w : ℂ | 0 ≤ w.im} := by
  obtain ⟨C, hC⟩ := exists_holderWith_quadraticBoundaryLiftingHessian hρ hρc hb hH
  refine ⟨C, ?_⟩
  intro z hz w hw
  rw [fderivWithin_fderivWithin_quadraticBoundaryLifting hρ hρc hb hz,
    fderivWithin_fderivWithin_quadraticBoundaryLifting hρ hρc hb hw]
  exact hC z w

theorem exists_holderOnWith_laplacianWithin_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) {K α : ℝ≥0} (hH : HolderWith K α b) :
    ∃ C : ℝ≥0, HolderOnWith C α
      (InnerProductSpace.laplacianWithin (quadraticBoundaryLifting ρ b) {w : ℂ | 0 ≤ w.im})
      {w : ℂ | 0 ≤ w.im} := by
  have hd : ContDiff ℝ 1 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ).2.2
  have hk : Continuous (fun q : ℝ => ((1 + q ^ 2) / 2) * deriv (deriv ρ) q) :=
    ((continuous_const.add (continuous_id.pow 2)).div_const 2).mul hd.continuous_deriv_one
  have h := holderWith_integral_comp_re_sub_im_mul hk hρc.deriv.deriv.mul_left hb hH
  refine ⟨K * (∫ q : ℝ, ‖((1 + q ^ 2) / 2) * deriv (deriv ρ) q‖ *
    (1 + ‖q‖) ^ (α : ℝ)).toNNReal, ?_⟩
  intro z hz w hw
  rw [laplacianWithin_quadraticBoundaryLifting hρ hρc hb hz,
    laplacianWithin_quadraticBoundaryLifting hρ hρc hb hw]
  exact h z w

theorem hasCompactSupport_smul_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ ζ : ℝ → ℝ} (hρ : HasCompactSupport ρ) (hζ : HasCompactSupport ζ)
    {b : ℝ → F} (hb : HasCompactSupport b) :
    HasCompactSupport (fun z : ℂ => ζ z.im • quadraticBoundaryLifting ρ b z) := by
  obtain ⟨R, hR, hRbound⟩ := hρ.isBounded.exists_pos_norm_le
  obtain ⟨T, hT, hTbound⟩ := hζ.isBounded.exists_pos_norm_le
  obtain ⟨A, hA, hAbound⟩ := hb.isBounded.exists_pos_norm_le
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (A + T * R + T))
  intro z hz
  by_cases hζz : ζ z.im = 0
  · rw [hζz, zero_smul]
  have ht : |z.im| ≤ T := hTbound _ (subset_tsupport _ hζz)
  have hi : (∫ q : ℝ, ρ q • b (z.re - z.im * q)) = 0 := by
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun q => by
      change ρ q • b (z.re - z.im * q) = 0
      by_cases hρq : ρ q = 0
      · rw [hρq, zero_smul]
      have hq : |q| ≤ R := hRbound _ (subset_tsupport _ hρq)
      have hbq : b (z.re - z.im * q) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hr : |z.re - z.im * q| ≤ A := hAbound _ hmem
        have hs : |z.re| ≤ A + T * R := by
          calc
            |z.re| = |(z.re - z.im * q) + z.im * q| := by congr 1; ring
            _ ≤ |z.re - z.im * q| + |z.im * q| := by
              simpa only [Real.norm_eq_abs] using norm_add_le (z.re - z.im * q) (z.im * q)
            _ ≤ A + T * R := add_le_add hr (by
              rw [abs_mul]
              exact mul_le_mul ht hq (abs_nonneg _) hT.le)
        apply hz
        rw [mem_closedBall, dist_zero_right]
        exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hs ht)
      rw [hbq, smul_zero]
  simp only [quadraticBoundaryLifting, hi, smul_zero]

private theorem contDiffOn_two_laplacian_trace_lifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : ℝ → F} (hb : Continuous b) (hc : HasCompactSupport b)
    (η : ContDiffBump (0 : ℝ)) :
    let L : ℂ → F := fun z => η z.im • quadraticBoundaryLifting (η.normed volume) b z
    HasCompactSupport L ∧
      ContDiffOn ℝ 2 L {z : ℂ | 0 ≤ z.im} ∧
      ContDiffOn ℝ ∞ L {z : ℂ | 0 < z.im} ∧
      ∀ s : ℝ, L (s : ℂ) = 0 ∧
        HasFDerivWithinAt L (0 : ℂ →L[ℝ] F) {z : ℂ | 0 ≤ z.im} (s : ℂ) ∧
        InnerProductSpace.laplacianWithin L {z : ℂ | 0 ≤ z.im} (s : ℂ) = b s := by
  let ρ : ℝ → ℝ := η.normed volume
  let L : ℂ → F := fun z => η z.im • quadraticBoundaryLifting ρ b z
  have hL : HasCompactSupport L :=
    hasCompactSupport_smul_quadraticBoundaryLifting η.hasCompactSupport_normed η.hasCompactSupport hc
  have hC2 : ContDiffOn ℝ 2 L {z : ℂ | 0 ≤ z.im} :=
    (η.contDiff.comp Complex.imCLM.contDiff).contDiffOn.smul
      (contDiffOn_two_quadraticBoundaryLifting η.contDiff_normed η.hasCompactSupport_normed hb)
  have hCinf : ContDiffOn ℝ ∞ L {z : ℂ | 0 < z.im} :=
    (η.contDiff.comp Complex.imCLM.contDiff).contDiffOn.smul
      (contDiffOn_quadraticBoundaryLifting η.contDiff_normed η.hasCompactSupport_normed hb.locallyIntegrable)
  refine ⟨hL, hC2, hCinf, ?_⟩
  intro s
  have he : L =ᶠ[𝓝 (s : ℂ)] quadraticBoundaryLifting ρ b := by
    have ht : Tendsto Complex.im (𝓝 (s : ℂ)) (𝓝 0) := by
      simpa only [Complex.ofReal_im] using Complex.continuous_im.continuousAt.tendsto (x := (s : ℂ))
    filter_upwards [ht.eventually η.eventuallyEq_one] with z hz
    change η z.im = (1 : ℝ) at hz
    change η z.im • quadraticBoundaryLifting ρ b z = quadraticBoundaryLifting ρ b z
    rw [hz, one_smul]
  have hew : L =ᶠ[𝓝[{z : ℂ | 0 ≤ z.im}] (s : ℂ)] quadraticBoundaryLifting ρ b :=
    he.filter_mono nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_⟩
  · change L (s : ℂ) = 0
    rw [he.eq_of_nhds, quadraticBoundaryLifting_real]
  · exact (hasFDerivWithinAt_zero_quadraticBoundaryLifting_real η.contDiff_normed
      η.hasCompactSupport_normed hb s).congr_of_eventuallyEq hew he.eq_of_nhds
  · change InnerProductSpace.laplacianWithin L {z : ℂ | 0 ≤ z.im} (s : ℂ) = b s
    rw [(InnerProductSpace.laplacianWithin_congr_nhdsWithin hew uniqueDiffOn_nonneg_im).eq_of_nhdsWithin
      (by simp : (s : ℂ) ∈ {z : ℂ | 0 ≤ z.im}),
      laplacianWithin_quadraticBoundaryLifting_real η.contDiff_normed η.hasCompactSupport_normed hb s]
    rw [show (∫ q : ℝ, ρ q) = 1 from η.integral_normed, one_smul]

theorem exists_contDiffOn_two_laplacian_trace_lifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : ℝ → F} (hb : Continuous b) (hc : HasCompactSupport b) :
    ∃ L : ℂ → F, HasCompactSupport L ∧
      ContDiffOn ℝ 2 L {z : ℂ | 0 ≤ z.im} ∧
      ContDiffOn ℝ ∞ L {z : ℂ | 0 < z.im} ∧
      ∀ s : ℝ, L (s : ℂ) = 0 ∧
        HasFDerivWithinAt L (0 : ℂ →L[ℝ] F) {z : ℂ | 0 ≤ z.im} (s : ℂ) ∧
        InnerProductSpace.laplacianWithin L {z : ℂ | 0 ≤ z.im} (s : ℂ) = b s := by
  exact ⟨_, contDiffOn_two_laplacian_trace_lifting hb hc
    (⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))⟩

private theorem exists_holderWith_smul_comp_im_of_norm_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
    {f : ℂ → F} {N K α : ℝ≥0} (hf : HolderWith K α f)
    (hN : ∀ z, ‖f z‖ ≤ N) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderWith C α (fun z : ℂ => a z.im • f z) := by
  obtain ⟨M, A, hM, hA⟩ := Schauder.exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport ha hc hα
  have hp : HolderWith (A * ‖Complex.imCLM‖₊ ^ (α : ℝ)) α (fun z : ℂ => a z.im) := by
    simpa only [mul_one, Function.comp_def, Complex.imCLM_apply] using
      hA.comp Complex.imCLM.lipschitzWith.holderWith
  have h := Schauder.holderWith_smul_of_norm_le hp hf (fun z => hM z.im) hN
  exact ⟨_, h⟩

private theorem norm_integral_comp_re_sub_im_mul_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} {M : ℝ} (hM : ∀ x, ‖b x‖ ≤ M) (z : ℂ) :
    ‖∫ q : ℝ, ρ q • b (z.re - z.im * q)‖ ≤ (∫ q : ℝ, ‖ρ q‖) * M := by
  have hi : Integrable (fun q : ℝ => ‖ρ q‖) volume :=
    hρ.norm.integrable_of_hasCompactSupport hc.norm
  calc
    ‖∫ q : ℝ, ρ q • b (z.re - z.im * q)‖ ≤ ∫ q : ℝ, ‖ρ q‖ * M := by
      apply norm_integral_le_of_norm_le (hi.mul_const M)
      exact Eventually.of_forall fun q => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    _ = _ := integral_mul_const M (fun q : ℝ => ‖ρ q‖)

private theorem exists_holderWith_weighted_boundary_average
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a ρ : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a)
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    {b : ℝ → F} (hb : Continuous b) (hbc : HasCompactSupport b)
    {K α : ℝ≥0} (hH : HolderWith K α b) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderWith C α
      (fun z : ℂ => a z.im • ∫ q : ℝ, ρ q • b (z.re - z.im * q)) := by
  obtain ⟨B, hB⟩ := hbc.exists_bound_of_continuous hb
  have hA := holderWith_integral_comp_re_sub_im_mul hρ hc hb hH
  have hN (z : ℂ) : ‖∫ q : ℝ, ρ q • b (z.re - z.im * q)‖ ≤
      ((∫ q : ℝ, ‖ρ q‖) * max B 0).toNNReal :=
    (norm_integral_comp_re_sub_im_mul_le hρ hc
      (fun x => (hB x).trans (le_max_left _ _)) z).trans (Real.le_coe_toNNReal _)
  exact exists_holderWith_smul_comp_im_of_norm_le ha hac hA hN hα

private def boundaryLiftingLaplacian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ ζ : ℝ → ℝ) (b : ℝ → F) (z : ℂ) : F :=
  ζ z.im • (∫ q : ℝ, (((1 + q ^ 2) / 2) * deriv (deriv ρ) q) • b (z.re - z.im * q)) +
    (z.im * deriv ζ z.im) • (∫ q : ℝ, (ρ q - q * deriv ρ q) • b (z.re - z.im * q)) +
    (z.im ^ 2 / 2 * deriv (deriv ζ) z.im) • (∫ q : ℝ, ρ q • b (z.re - z.im * q))

private theorem exists_holderWith_boundaryLiftingLaplacian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ ζ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    (hζ : ContDiff ℝ 3 ζ) (hζc : HasCompactSupport ζ)
    {b : ℝ → F} (hb : Continuous b) (hbc : HasCompactSupport b)
    {K α : ℝ≥0} (hH : HolderWith K α b) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderWith C α (boundaryLiftingLaplacian ρ ζ b) := by
  have hρd : ContDiff ℝ 1 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ).2.2
  have hζd : ContDiff ℝ 2 (deriv ζ) := (contDiff_succ_iff_deriv.mp hζ).2.2
  have hζdd : ContDiff ℝ 1 (deriv (deriv ζ)) := (contDiff_succ_iff_deriv.mp hζd).2.2
  obtain ⟨C0, h0⟩ := exists_holderWith_weighted_boundary_average
    (hζ.of_le (by norm_num)) hζc
    (((continuous_const.add (continuous_id.pow 2)).div_const 2).mul hρd.continuous_deriv_one)
    hρc.deriv.deriv.mul_left hb hbc hH hα
  obtain ⟨C1, h1⟩ := exists_holderWith_weighted_boundary_average
    (contDiff_id.mul (hζd.of_le (by norm_num))) hζc.deriv.mul_left
    (hρ.continuous.sub (continuous_id.mul hρd.continuous))
    (hρc.sub hρc.deriv.mul_left) hb hbc hH hα
  obtain ⟨C2, h2⟩ := exists_holderWith_weighted_boundary_average
    (((contDiff_id.pow 2).div_const 2).mul hζdd) hζc.deriv.deriv.mul_left
    hρ.continuous hρc hb hbc hH hα
  exact ⟨C0 + C1 + C2, (h0.add h1).add h2⟩

private theorem laplacian_comp_im
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 2 ζ) (z : ℂ) :
    Laplacian.laplacian (fun w : ℂ => ζ w.im) z = deriv (deriv ζ) z.im := by
  have hi : fderiv ℝ Complex.im = fun _ : ℂ => Complex.imCLM := by
    funext w
    exact Complex.imCLM.fderiv
  have hzero : Laplacian.laplacian Complex.im z = 0 := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      iteratedFDeriv_two_apply, hi, fderiv_const_apply, zero_apply, add_zero]
  have h := laplacian_comp_scalar (f := Complex.im) (φ := ζ)
    Complex.imCLM.contDiff.contDiffAt (hζ.contDiffAt (x := z.im))
  simpa only [Function.comp_def, hzero, hi, Complex.imCLM_apply, Complex.one_im,
    Complex.I_im, zero_pow (by norm_num : (2 : ℕ) ≠ 0), one_pow, zero_add,
    mul_zero, mul_one] using h

private theorem gradient_comp_im
    {ζ : ℝ → ℝ} (hζ : Differentiable ℝ ζ) (z : ℂ) :
    gradient (fun w : ℂ => ζ w.im) z = deriv ζ z.im • Complex.I := by
  have hd := (hζ z.im).hasDerivAt.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  change HasFDerivAt (fun w : ℂ => ζ w.im) (deriv ζ z.im • Complex.imCLM) z at hd
  apply Complex.ext
  · simp only [gradient_complex_re, hd.fderiv, smul_apply, Complex.imCLM_apply,
      Complex.one_im, smul_eq_mul, mul_zero, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      zero_mul, zero_sub, neg_zero]
  · simp only [gradient_complex_im, hd.fderiv, smul_apply, Complex.imCLM_apply,
      Complex.I_im, smul_eq_mul, mul_one, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, zero_mul, add_zero]

private theorem laplacian_smul_quadraticBoundaryLifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ ζ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    (hζ : ContDiff ℝ 2 ζ) {b : ℝ → F} (hb : Continuous b) {z : ℂ} (hz : 0 < z.im) :
    Laplacian.laplacian (fun w : ℂ => ζ w.im • quadraticBoundaryLifting ρ b w) z =
      boundaryLiftingLaplacian ρ ζ b z := by
  have hQ : ContDiffAt ℝ 2 (quadraticBoundaryLifting ρ b) z :=
    (contDiffOn_quadraticBoundaryLifting hρ hρc hb.locallyIntegrable z hz).contDiffAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
  have he : InnerProductSpace.laplacianWithin (quadraticBoundaryLifting ρ b)
      {w : ℂ | 0 ≤ w.im} z = Laplacian.laplacian (quadraticBoundaryLifting ρ b) z := by
    rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_complexPlane _ uniqueDiffOn_nonneg_im hz.le,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_nonneg_im hQ hz.le]
  have hΔ := (laplacianWithin_quadraticBoundaryLifting hρ hρc hb hz.le)
  rw [he] at hΔ
  have hζi : ContDiffAt ℝ 2 (fun w : ℂ => ζ w.im) z :=
    (hζ.comp Complex.imCLM.contDiff).contDiffAt
  rw [hζi.laplacian_fun_smul hQ,
    hΔ, gradient_comp_im (hζ.differentiable (by norm_num)), laplacian_comp_im hζ,
    fderiv_quadraticBoundaryLifting (hρ.of_le (by norm_num)) hρc hb hz]
  simp only [quadraticBoundaryLiftingDerivative, quadraticBoundaryLifting,
    boundaryLiftingLaplacian, add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub,
    add_zero, smul_smul]
  module

theorem exists_holderOnWith_laplacianWithin_lifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : ℝ → F} (hb : Continuous b) (hc : HasCompactSupport b)
    {K α : ℝ≥0} (hH : HolderWith K α b) (hα : α ≤ 1) :
    ∃ L : ℂ → F, HasCompactSupport L ∧
      ContDiffOn ℝ 2 L {z : ℂ | 0 ≤ z.im} ∧
      ContDiffOn ℝ ∞ L {z : ℂ | 0 < z.im} ∧
      (∀ s : ℝ, L (s : ℂ) = 0 ∧
        HasFDerivWithinAt L (0 : ℂ →L[ℝ] F) {z : ℂ | 0 ≤ z.im} (s : ℂ) ∧
        InnerProductSpace.laplacianWithin L {z : ℂ | 0 ≤ z.im} (s : ℂ) = b s) ∧
      ∃ C : ℝ≥0, HolderOnWith C α
        (InnerProductSpace.laplacianWithin L {z : ℂ | 0 ≤ z.im}) {z : ℂ | 0 ≤ z.im} := by
  let η : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let ρ : ℝ → ℝ := η.normed volume
  let L : ℂ → F := fun z => η z.im • quadraticBoundaryLifting ρ b z
  obtain ⟨hL, hC2, hCinf, hjet⟩ := contDiffOn_two_laplacian_trace_lifting hb hc η
  obtain ⟨C, hG⟩ := exists_holderWith_boundaryLiftingLaplacian (ρ := ρ) (ζ := (η : ℝ → ℝ))
    η.contDiff_normed η.hasCompactSupport_normed η.contDiff η.hasCompactSupport hb hc hH hα
  refine ⟨L, hL, hC2, hCinf, hjet, C, ?_⟩
  have heq : EqOn (InnerProductSpace.laplacianWithin L {z : ℂ | 0 ≤ z.im})
      (boundaryLiftingLaplacian ρ (η : ℝ → ℝ) b) {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    change 0 ≤ z.im at hz
    rcases hz.eq_or_lt with hz0 | hzpos
    · have he : (z.re : ℂ) = z := by
        apply Complex.ext
        · rfl
        · exact hz0
      rw [← he, (hjet z.re).2.2]
      have hη0 : η (0 : ℝ) = 1 := η.eventuallyEq_one.eq_of_nhds
      simp only [boundaryLiftingLaplacian, Complex.ofReal_im, Complex.ofReal_re,
        zero_mul, sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div,
        zero_smul, add_zero, hη0, one_smul, integral_smul_const]
      rw [integral_quadratic_laplacian_kernel η.contDiff_normed η.hasCompactSupport_normed,
        η.integral_normed, one_smul]
    · have hLc : ContDiffAt ℝ 2 L z :=
        hC2.contDiffAt (mem_of_superset
          ((isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hzpos)
          (fun w hw => (show 0 < w.im from hw).le))
      rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_complexPlane _ uniqueDiffOn_nonneg_im hz]
      simp only [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_nonneg_im hLc hz]
      rw [← congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane L) z]
      exact laplacian_smul_quadraticBoundaryLifting η.contDiff_normed
        η.hasCompactSupport_normed η.contDiff hb hzpos
  intro z hz w hw
  rw [heq hz, heq hw]
  exact hG z w

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/BoundaryLifting.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/InteriorGradient.lean ======
section


open Filter Set InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

open Parabolic.Euclidean

private theorem norm_lapEval_le
    {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : V →L[ℝ] V →L[ℝ] F) :
    ‖lapEval A‖ ≤ Module.finrank ℝ V * ‖A‖ := by
  have h := lapEval_dist_le A 0
  have hd : dist A 0 = ‖A‖ := dist_zero_right A
  rw [map_zero, dist_zero_right, hd] at h
  exact h

private theorem norm_laplacian_ballCutoff_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {c : V} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (x : V) :
    ‖Laplacian.laplacian (ballCutoff c r R) x‖ ≤
      Module.finrank ℝ V * ballCutoffFDeriv2Bound r R := by
  have he : Laplacian.laplacian (ballCutoff c r R) x =
      lapEval (ballCutoffFDeriv2 c r R x) := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      fderiv_ballCutoff, fderiv_ballCutoffFDeriv, lapEval_apply]
  have hl : ‖lapEval (ballCutoffFDeriv2 c r R x)‖ ≤
      Module.finrank ℝ V * ‖ballCutoffFDeriv2 c r R x‖ :=
    norm_lapEval_le (ballCutoffFDeriv2 c r R x)
  rw [he]
  exact hl.trans (mul_le_mul_of_nonneg_left (norm_ballCutoffFDeriv2_le hr hrR x)
    (Nat.cast_nonneg _))

private theorem exists_weighted_max_ball
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {u : X → ℝ} {c : X} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (Metric.closedBall c R)) (hc : 0 < u c) :
    ∃ q ∈ Metric.ball c R, 0 < u q ∧
      R * u c ≤ (R - dist q c) * u q ∧
      ∀ y ∈ Metric.ball q ((R - dist q c) / 2),
        y ∈ Metric.ball c R ∧ u y ≤ 2 * u q := by
  have hcont : ContinuousOn (fun x => (R - dist x c) * u x) (Metric.closedBall c R) :=
    (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).mul hu
  obtain ⟨q, hq, hmax⟩ := (isCompact_closedBall c R).exists_isMaxOn
    ⟨c, Metric.mem_closedBall_self hR.le⟩ hcont
  have hmaxc : R * u c ≤ (R - dist q c) * u q := by
    have h := hmax (Metric.mem_closedBall_self hR.le)
    change (R - dist c c) * u c ≤ (R - dist q c) * u q at h
    simpa only [dist_self, sub_zero] using h
  have hpos : 0 < (R - dist q c) * u q := (mul_pos hR hc).trans_le hmaxc
  have hdist : dist q c ≤ R := Metric.mem_closedBall.mp hq
  have hρ : 0 < R - dist q c := by
    by_contra hn
    have he : R - dist q c = 0 := by linarith
    rw [he, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have huq : 0 < u q := (mul_pos_iff_of_pos_left hρ).mp hpos
  refine ⟨q, Metric.mem_ball.mpr (by linarith), huq, hmaxc, ?_⟩
  intro y hy
  have hyq : dist y q < (R - dist q c) / 2 := Metric.mem_ball.mp hy
  have hyc : dist y c < R := by linarith [dist_triangle y q c]
  refine ⟨Metric.mem_ball.mpr hyc, ?_⟩
  have hm : (R - dist y c) * u y ≤ (R - dist q c) * u q :=
    hmax (Metric.mem_closedBall.mpr hyc.le)
  have hweight : (R - dist q c) / 2 ≤ R - dist y c := by
    linarith [dist_triangle y q c]
  by_cases hy0 : 0 ≤ u y
  · have hm' := mul_le_mul_of_nonneg_right hweight hy0
    nlinarith [hm]
  · linarith

private theorem not_le_of_large_gradient
    {A n x s : ℝ} (hA : 1 ≤ A) (hn : 0 ≤ n)
    (hx : 65536 * A * (n + 1) ≤ x) (hs : s ≤ 1 / 8) :
    ¬ (1 ≤ 1 / 8 + s + 1024 * A / x + 2560 * A * n / x ^ 2) := by
  have hAn : 0 ≤ A * n := mul_nonneg (by linarith) hn
  have hx1 : 1 ≤ x := by nlinarith only [hA, hAn, hx]
  have hx0 : 0 < x := by linarith
  have h1 : 1024 * A / x ≤ 1 / 8 := by
    rw [div_le_iff₀ hx0]
    nlinarith only [hA, hAn, hx]
  have hx2 : x ≤ x ^ 2 := by nlinarith only [hx1]
  have h2 : 2560 * A * n / x ^ 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ (sq_pos_of_pos hx0)]
    nlinarith only [hA, hAn, hx, hx2]
  intro h
  linarith

private theorem gradient_normalization
    {a δ L ρ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0) (hL : L ≠ 0) (hρ : ρ ≠ 0)
    (C β k n : ℝ) :
    (((8 * a * δ / L)⁻¹ * C * δ +
      2 * (4 * β * L ^ 2 + 2 * (32 * k / (3 * ρ)) * (2 * L) +
        n * (1408 * k / (9 * ρ ^ 2)) * δ) * C * (8 * a * δ / L)) / L) =
      C / (8 * a) + 64 * a * C * β * δ +
        (2048 / 3) * a * C * k / (ρ * L / δ) +
        (22528 / 9) * a * C * n * k / (ρ * L / δ) ^ 2 := by
  field_simp
  ring

private theorem ballCutoffFDerivBound_eighth {ρ : ℝ} (hρ : ρ ≠ 0) :
    ballCutoffFDerivBound (ρ / 8) (ρ / 4) = 32 * CutoffProfile.derivBound / (3 * ρ) := by
  unfold ballCutoffFDerivBound
  field_simp
  ring

private theorem ballCutoffFDeriv2Bound_eighth {ρ : ℝ} (hρ : ρ ≠ 0) :
    ballCutoffFDeriv2Bound (ρ / 8) (ρ / 4) = 1408 * CutoffProfile.derivBound / (9 * ρ ^ 2) := by
  unfold ballCutoffFDeriv2Bound
  field_simp
  ring

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem norm_fderiv_center_le_of_laplacian_bound
    {f : V → F} {c : V} {R t M D B : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hf : ContDiffOn ℝ 2 f (Metric.ball c R))
    (hM : ∀ x ∈ Metric.ball c R, ‖f x‖ ≤ M)
    (hD : ∀ x ∈ Metric.ball c R, ‖fderiv ℝ f x‖ ≤ D)
    (hB : ∀ x ∈ Metric.ball c R, ‖Laplacian.laplacian f x‖ ≤ B) :
    ‖fderiv ℝ f c‖ ≤ (Real.sqrt t)⁻¹ * heatC1 V * M +
      2 * (B + 2 * ballCutoffFDerivBound (R / 4) (R / 2) * D +
        Module.finrank ℝ V * ballCutoffFDeriv2Bound (R / 4) (R / 2) * M) *
        heatC1 V * Real.sqrt t := by
  let χ := ballCutoff c (R / 4) (R / 2)
  let g : V → F := fun x => χ x • f x
  have hr : 0 ≤ R / 4 := by positivity
  have hrR : R / 4 < R / 2 := by linarith
  have hχ : ContDiff ℝ 2 χ := (ballCutoff_contDiff c (R / 4) (R / 2)).of_le (by
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  have hsupp : tsupport g ⊆ Metric.closedBall c (R / 2) :=
    (tsupport_smul_subset_left χ f).trans (ballCutoff_tsupport_subset_closedBall hr hrR)
  have hsupp' : tsupport g ⊆ Metric.ball c R := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hsupp hx)).trans_lt (by linarith))
  have hg : ContDiff ℝ 2 g :=
    (hχ.contDiffOn.smul hf).contDiff_of_tsupport_subset Metric.isOpen_ball hsupp'
  have hgcs : HasCompactSupport g := (ballCutoff_hasCompactSupport hr hrR).smul_right
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans (hM c hc)
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ f c)).trans (hD c hc)
  have hB0 : 0 ≤ B := (norm_nonneg (Laplacian.laplacian f c)).trans (hB c hc)
  have hK1 := ballCutoffFDerivBound_nonneg hr hrR
  have hK2 := ballCutoffFDeriv2Bound_nonneg hr hrR
  have hχnorm (x : V) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ballCutoff_mem_Icc c (R / 4) (R / 2) x).1]
    exact (ballCutoff_mem_Icc c (R / 4) (R / 2) x).2
  have hgnorm (x : V) : ‖g x‖ ≤ M := by
    by_cases hx : x ∈ Metric.ball c R
    · calc
        ‖g x‖ = ‖χ x‖ * ‖f x‖ := norm_smul _ _
        _ ≤ 1 * M := mul_le_mul (hχnorm x) (hM x hx) (norm_nonneg _) (by norm_num)
        _ = M := one_mul M
    · have he : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp' h))
      simpa only [he, norm_zero] using hM0
  have hχD (x : V) : ‖fderiv ℝ χ x‖ ≤ ballCutoffFDerivBound (R / 4) (R / 2) := by
    rw [show χ = ballCutoff c (R / 4) (R / 2) from rfl, fderiv_ballCutoff]
    exact norm_ballCutoffFDeriv_le hr hrR x
  have hχB (x : V) : ‖Laplacian.laplacian χ x‖ ≤
      Module.finrank ℝ V * ballCutoffFDeriv2Bound (R / 4) (R / 2) :=
    norm_laplacian_ballCutoff_le hr hrR x
  have hgB (x : V) : ‖Laplacian.laplacian g x‖ ≤
      B + 2 * ballCutoffFDerivBound (R / 4) (R / 2) * D +
        Module.finrank ℝ V * ballCutoffFDeriv2Bound (R / 4) (R / 2) * M := by
    by_cases hx : x ∈ Metric.ball c R
    · have hh := hχ.contDiffAt.norm_laplacian_fun_smul_le
        ((hf x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx))
      have hm := mul_le_mul (hχnorm x) (hB x hx) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have hd := mul_le_mul (hχD x) (hD x hx) (norm_nonneg _) hK1
      have hb := mul_le_mul (hχB x) (hM x hx) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hK2)
      dsimp [g] at *
      nlinarith only [hh, hm, hd, hb]
    · have hz : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
        (fun h => hx (hsupp' h))
      have he := (laplacian_congr_nhds hz).self_of_nhds
      rw [he]
      change ‖Laplacian.laplacian (fun _ : V => (0 : F)) x‖ ≤ _
      simp only [laplacian_const, Pi.zero_apply, norm_zero]
      positivity
  have heq : g =ᶠ[𝓝 c] f := by
    filter_upwards [Metric.ball_mem_nhds c (by positivity : 0 < R / 4)] with x hx
    dsimp [g, χ]
    rw [ballCutoff_eq_one_of_mem_closedBall hr hrR (Metric.ball_subset_closedBall hx), one_smul]
  rw [← heq.fderiv_eq]
  exact norm_fderiv_le_of_laplacian_bound hg hgcs ht hgnorm hgB c


omit [MeasurableSpace V] [BorelSpace V] in
theorem exists_pos_norm_fderiv_le_of_quadratic_laplacian_bound :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (f : V → F) (c : V) (R β δ : ℝ), 0 < R → 0 ≤ β → β * δ ≤ ε →
        ContDiffOn ℝ 2 f (Metric.ball c R) →
        (∀ x ∈ Metric.ball c R, ‖f x‖ ≤ δ) →
        (∀ x ∈ Metric.ball c R, ‖Laplacian.laplacian f x‖ ≤ β * ‖fderiv ℝ f x‖ ^ 2) →
        R * ‖fderiv ℝ f c‖ ≤ C * δ := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let a : ℝ := heatC1 V + 1
  let k : ℝ := CutoffProfile.derivBound + 1
  let n : ℝ := Module.finrank ℝ V
  let A : ℝ := a ^ 2 * k
  let T : ℝ := 65536 * A * (n + 1)
  have hC0 := heatC1_nonneg (V := V)
  have hk0 := CutoffProfile.derivBound_nonneg
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hk : 1 ≤ k := by dsimp [k]; linarith
  have ha0 : 0 < a := by linarith
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg (a - 1)]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨(512 * a ^ 2)⁻¹, by positivity, 2 * T, by positivity, ?_⟩
  intro f c R β δ hR hβ hsmall hf hbound hΔ
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hδ0 : 0 ≤ δ := (norm_nonneg (f c)).trans (hbound c hc)
  by_cases hδzero : δ = 0
  · have he : f =ᶠ[𝓝 c] 0 := by
      filter_upwards [Metric.ball_mem_nhds c hR] with x hx
      exact norm_le_zero_iff.mp (by simpa [hδzero] using hbound x hx)
    have hd : fderiv ℝ f c = 0 := by
      rw [he.fderiv_eq]
      exact fderiv_const_apply (0 : F)
    simp [hd, hδzero]
  have hδ : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδzero)
  by_contra hbad
  have hbad' : 2 * T * δ < R * ‖fderiv ℝ f c‖ := lt_of_not_ge hbad
  have hdc : 0 < ‖fderiv ℝ f c‖ := by nlinarith [mul_pos hT hδ]
  have hu : ContinuousOn (fun x => ‖fderiv ℝ f x‖) (Metric.closedBall c (R / 2)) := by
    intro x hx
    have hxb : x ∈ Metric.ball c R := Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
    exact (((hf x hxb).contDiffAt (Metric.isOpen_ball.mem_nhds hxb)).fderiv_right
      (m := 1) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨q, hq, hL, hmax, hnear⟩ := exists_weighted_max_ball
    (R := R / 2) (by positivity) hu hdc
  let ρ : ℝ := R / 2 - dist q c
  let L : ℝ := ‖fderiv ℝ f q‖
  have hρ : 0 < ρ := sub_pos.mpr (Metric.mem_ball.mp hq)
  have hL0 : 0 < L := hL
  have hmax' : T * δ ≤ ρ * L := by dsimp [ρ, L]; nlinarith only [hmax, hbad']
  have hsub : Metric.ball q (ρ / 2) ⊆ Metric.ball c R := by
    intro y hy
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp (hnear y hy).1).trans (by linarith))
  have hD : ∀ y ∈ Metric.ball q (ρ / 2), ‖fderiv ℝ f y‖ ≤ 2 * L :=
    fun y hy => (hnear y hy).2
  have hB : ∀ y ∈ Metric.ball q (ρ / 2),
      ‖Laplacian.laplacian f y‖ ≤ 4 * β * L ^ 2 := by
    intro y hy
    have hs : ‖fderiv ℝ f y‖ ^ 2 ≤ (2 * L) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hD y hy)
    have hm := mul_le_mul_of_nonneg_left hs hβ
    exact (hΔ y (hsub hy)).trans (by nlinarith only [hm])
  let τ : ℝ := 8 * a * δ / L
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hg := norm_fderiv_center_le_of_laplacian_bound
    (c := q) (R := ρ / 2) (t := τ ^ 2) (M := δ) (D := 2 * L) (B := 4 * β * L ^ 2)
    (by positivity) (sq_pos_of_pos hτ) (hf.mono hsub)
    (fun y hy => hbound y (hsub hy)) hD hB
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hτ] at hg
  have hk1 : ballCutoffFDerivBound ((ρ / 2) / 4) ((ρ / 2) / 2) =
      32 * CutoffProfile.derivBound / (3 * ρ) := by
    simpa only [div_div, show (2 * 4 : ℝ) = 8 by norm_num,
      show (2 * 2 : ℝ) = 4 by norm_num] using ballCutoffFDerivBound_eighth hρ.ne'
  have hk2 : ballCutoffFDeriv2Bound ((ρ / 2) / 4) ((ρ / 2) / 2) =
      1408 * CutoffProfile.derivBound / (9 * ρ ^ 2) := by
    simpa only [div_div, show (2 * 4 : ℝ) = 8 by norm_num,
      show (2 * 2 : ℝ) = 4 by norm_num] using ballCutoffFDeriv2Bound_eighth hρ.ne'
  rw [hk1, hk2] at hg
  let x : ℝ := ρ * L / δ
  have hx : 0 < x := by dsimp [x]; positivity
  have hxT : 65536 * A * (n + 1) ≤ x := (le_div_iff₀ hδ).2 hmax'
  have hg' : 1 ≤ heatC1 V / (8 * a) + 64 * a * heatC1 V * β * δ +
      (2048 / 3) * a * heatC1 V * CutoffProfile.derivBound / x +
      (22528 / 9) * a * heatC1 V * n * CutoffProfile.derivBound / x ^ 2 := by
    have hh : 1 ≤ (τ⁻¹ * heatC1 V * δ +
        2 * (4 * β * L ^ 2 + 2 * (32 * CutoffProfile.derivBound / (3 * ρ)) * (2 * L) +
          n * (1408 * CutoffProfile.derivBound / (9 * ρ ^ 2)) * δ) * heatC1 V * τ) / L :=
      (le_div_iff₀ hL0).2 (by simpa only [one_mul] using hg)
    exact hh.trans_eq (gradient_normalization ha0.ne' hδ.ne' hL0.ne' hρ.ne'
      (heatC1 V) β CutoffProfile.derivBound n)
  have hCa : heatC1 V ≤ a := by dsimp [a]; linarith
  have hka : CutoffProfile.derivBound ≤ k := by dsimp [k]; linarith
  have hac : a * heatC1 V ≤ a ^ 2 := by nlinarith
  have hak : a * heatC1 V * CutoffProfile.derivBound ≤ A :=
    mul_le_mul hac hka hk0 (sq_nonneg a)
  have hlead : heatC1 V / (8 * a) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity : 0 < 8 * a)]
    linarith
  have hquad : 64 * a * heatC1 V * β * δ ≤ 64 * a ^ 2 * β * δ := by
    have hh := mul_le_mul_of_nonneg_right hac (mul_nonneg hβ hδ.le)
    nlinarith only [hh]
  have hcross : (2048 / 3) * a * heatC1 V * CutoffProfile.derivBound / x ≤
      1024 * A / x := by
    apply div_le_div_of_nonneg_right _ hx.le
    nlinarith only [hak, hA]
  have hlast : (22528 / 9) * a * heatC1 V * n * CutoffProfile.derivBound / x ^ 2 ≤
      2560 * A * n / x ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg x)
    have hh := mul_le_mul_of_nonneg_right hak hn
    have hAn := mul_nonneg (by linarith : 0 ≤ A) hn
    nlinarith only [hh, hAn]
  have hs : 64 * a ^ 2 * β * δ ≤ 1 / 8 := by
    rw [← one_div] at hsmall
    have hh := (le_div_iff₀ (by positivity : 0 < 512 * a ^ 2)).mp hsmall
    nlinarith only [hh]
  apply not_le_of_large_gradient hA hn hxT hs
  linarith only [hg', hlead, hquad, hcross, hlast]

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/InteriorGradient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/BoundaryGradient.lean ======
section


open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

private theorem exists_bound_fderiv_of_linear_boundary_growth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {R β K : ℝ} (hR : 0 < R) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hg : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖f z‖ ≤ K * z.im)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im →
      ‖Laplacian.laplacian f z‖ ≤ β * ‖fderiv ℝ f z‖ ^ 2) :
    ∃ r > (0 : ℝ), r < R ∧ ∃ C > (0 : ℝ),
      ∀ z : ℂ, ‖z‖ < r → 0 < z.im → ‖fderiv ℝ f z‖ ≤ C := by
  obtain ⟨ε, hε, C, hC, hint⟩ :=
    exists_pos_norm_fderiv_le_of_quadratic_laplacian_bound (V := ℂ) (F := F)
  let r := min (R / 4) (ε / (2 * β * K + 1))
  have hden : 0 < 2 * β * K + 1 := by positivity
  have hr : 0 < r := lt_min (by positivity) (div_pos hε hden)
  have hrR : r < R := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨r, hr, hrR, 4 * C * (K + 1), by positivity, ?_⟩
  intro z hz hzi
  have hzir : z.im < r := (Complex.im_le_norm z).trans_lt hz
  have hr4 : r ≤ R / 4 := min_le_left _ _
  have hsmall : β * (2 * K * z.im) ≤ ε := by
    have hh := (le_div_iff₀ hden).mp (min_le_right (R / 4) (ε / (2 * β * K + 1)))
    change r * (2 * β * K + 1) ≤ ε at hh
    have hm := mul_le_mul_of_nonneg_left hzir.le (mul_nonneg hβ hK)
    nlinarith only [hh, hm, hr]
  have hball (w : ℂ) (hw : w ∈ Metric.ball z (z.im / 2)) :
      ‖w‖ < R ∧ 0 < w.im ∧ w.im ≤ 2 * z.im := by
    have hdist : ‖w - z‖ < z.im / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have him := Complex.abs_im_le_norm (w - z)
    rw [Complex.sub_im, abs_le] at him
    have hn := norm_le_norm_sub_add w z
    constructor
    · linarith
    constructor <;> linarith
  have h := hint f z (z.im / 2) β (2 * K * z.im) (by positivity) hβ hsmall
    (fun w hw => (hd w (hball w hw).1 (hball w hw).2.1).contDiffWithinAt)
    (fun w hw => (hg w (hball w hw).1 (hball w hw).2.1).trans (by
      have hm := mul_le_mul_of_nonneg_left (hball w hw).2.2 hK
      nlinarith only [hm]))
    (fun w hw => hΔ w (hball w hw).1 (hball w hw).2.1)
  have hm : z.im * ‖fderiv ℝ f z‖ ≤ z.im * (4 * C * K) := by nlinarith only [h]
  have hD := le_of_mul_le_mul_left hm hzi
  have hCK : 4 * C * K ≤ 4 * C * (K + 1) := by nlinarith
  exact hD.trans hCK


theorem exists_bound_fderiv_near_zero_of_norm_laplacian_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖Laplacian.laplacian f z‖ ≤
      β * (fderiv ℝ f z).hilbertSchmidtInner (fderiv ℝ f z))
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → f z = 0) :
    ∃ r > (0 : ℝ), r < R ∧ ∃ C > (0 : ℝ),
      ∀ z : ℂ, ‖z‖ < r → 0 < z.im → ‖fderiv ℝ f z‖ ≤ C := by
  let δ : ℝ := 1 / (2 * (β + 1))
  have hden : 0 < 2 * (β + 1) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : β * δ < 1 := by
    have he : β * δ = β / (2 * (β + 1)) := by dsimp [δ]; ring
    rw [he]
    exact (div_lt_one hden).2 (by linarith)
  have h00 : (0 : ℂ) ∈ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} := by simp [hR.le]
  have hf0 : f 0 = 0 := hzero 0 (by simpa using hR.le) (by simp)
  obtain ⟨d, hd0, hcont⟩ := Metric.continuousWithinAt_iff.mp (hf 0 h00) δ hδ
  let ρ : ℝ := min (R / 2) (d / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρR : ρ < R := (min_le_left _ _).trans_lt (by linarith)
  have hρd : ρ < d := (min_le_right _ _).trans_lt (by linarith)
  have hbound : ∀ z : ℂ, ‖z‖ ≤ ρ → 0 ≤ z.im → ‖f z‖ ≤ δ := by
    intro z hz hi
    have hzS : z ∈ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} := ⟨hz.trans hρR.le, hi⟩
    have hdist : dist z 0 < d := by simpa only [dist_zero_right] using hz.trans_lt hρd
    have hh := hcont hzS hdist
    exact (by simpa only [hf0, dist_zero_right] using hh : ‖f z‖ < δ).le
  let K : ℝ := 2 * ρ * (δ + β / (2 * (1 - β * δ)) * δ ^ 2) / (ρ - ρ / 2) ^ 2
  have hK : 0 ≤ K := by
    have hb : 0 < 1 - β * δ := sub_pos.mpr hsmall
    dsimp [K]
    positivity
  have hg := norm_le_mul_im_of_norm_laplacian_le (R := ρ) (r := ρ / 2)
    hρ (by linarith) (hf.mono (fun z hz => ⟨hz.1.trans hρR.le, hz.2⟩))
    (fun z hz hi => hd z (hz.trans hρR) hi) hβ hsmall hbound
    (fun z hz hi => hΔ z (hz.trans hρR) hi)
    (fun z hz hi => hzero z (hz.trans hρR.le) hi)
  have hquad : ∀ z : ℂ, ‖z‖ < ρ / 2 → 0 < z.im →
      ‖Laplacian.laplacian f z‖ ≤ (2 * β) * ‖fderiv ℝ f z‖ ^ 2 := by
    intro z hz hi
    have hzR : ‖z‖ < R := hz.trans (by linarith)
    have hh := (fderiv ℝ f z).hilbertSchmidtInner_self_le_finrank_mul_norm_sq
    norm_num only [Complex.finrank_real_complex, Nat.cast_ofNat] at hh
    have hm := mul_le_mul_of_nonneg_left hh hβ
    exact (hΔ z hzR hi).trans (by nlinarith only [hm])
  obtain ⟨r, hr, hrρ, C, hC, hboundD⟩ := exists_bound_fderiv_of_linear_boundary_growth
    (R := ρ / 2) (β := 2 * β) (K := K) (by positivity) (by positivity) hK
    (fun z hz hi => hd z (hz.trans (by linarith)) hi)
    (fun z hz hi => hg z hz.le hi.le) hquad
  exact ⟨r, hr, hrρ.trans (by linarith), C, hC, hboundD⟩

private theorem halfDisk_subset_closure_open_halfDisk {r : ℝ} (hr : 0 < r) :
    {z : ℂ | ‖z‖ ≤ r / 2 ∧ 0 ≤ z.im} ⊆ closure {z : ℂ | ‖z‖ < r ∧ 0 < z.im} := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (r / 4) (ε / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 4 := min_le_left _ _
  have hδε : δ < ε := (min_le_right _ _).trans_lt (by linarith)
  let w := z + (δ : ℂ) * Complex.I
  have hi : ‖(δ : ℂ) * Complex.I‖ = δ := by simp [abs_of_pos hδ]
  have hwn : ‖w‖ < r := by
    have hh := norm_add_le z ((δ : ℂ) * Complex.I)
    rw [hi] at hh
    dsimp [w]
    linarith [hz.1]
  have hwi : 0 < w.im := by
    dsimp [w]
    simp only [Complex.mul_I_im, Complex.ofReal_re]
    linarith [hz.2]
  refine ⟨w, ⟨hwn, hwi⟩, ?_⟩
  have he : dist z w = δ := by
    dsimp [w]
    rw [dist_self_add_right]
    exact hi
  exact he.trans_lt hδε

theorem exists_lipschitzOnWith_near_zero_of_norm_laplacian_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖Laplacian.laplacian f z‖ ≤
      β * (fderiv ℝ f z).hilbertSchmidtInner (fderiv ℝ f z))
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → f z = 0) :
    ∃ r > (0 : ℝ), r < R ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  obtain ⟨r, hr, hrR, C, hC, hbound⟩ :=
    exists_bound_fderiv_near_zero_of_norm_laplacian_le hR hβ hf hd hΔ hzero
  let S := {z : ℂ | ‖z‖ < r ∧ 0 < z.im}
  have hconv : Convex ℝ S := by
    simpa only [Metric.ball, dist_zero_right] using!
      (convex_ball (0 : ℂ) r).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)
  let K : ℝ≥0 := ⟨C, hC.le⟩
  have hLip : LipschitzOnWith K f S := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (s := S)
      (fun z hz => (hd z (hz.1.trans hrR) hz.2).differentiableAt (by norm_num)) _ hconv
    intro z hz
    exact_mod_cast hbound z hz.1 hz.2
  have hcl : closure S ⊆ {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
    have hs : S ⊆ {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := fun z hz => ⟨hz.1.le, hz.2.le⟩
    apply closure_minimal hs
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have hc : ContinuousOn f (closure S) := hf.mono (fun z hz =>
    ⟨(hcl hz).1.trans hrR.le, (hcl hz).2⟩)
  refine ⟨r / 2, by positivity, by linarith, K, ?_⟩
  exact (LipschitzOnWith.closure hc hLip).mono (halfDisk_subset_closure_open_halfDisk hr)

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/BoundaryGradient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/BoundaryRegularity.lean ======
section


noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.Analysis

theorem exists_holder_fderiv_oddReflection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {K B : ℝ} (hc : HasCompactSupport f)
    (hf : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ 2 f z)
    (hg : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ K * z.im)
    (hB : ∀ z : ℂ, 0 < z.im → ‖Laplacian.laplacian f z‖ ≤ B)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ContDiff ℝ 1 (oddReflection f) ∧
      HolderWith C α (fderiv ℝ (oddReflection f)) := by
  have hfc : ContinuousOn f {z : ℂ | 0 < z.im} :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hΔ : ContinuousOn (Laplacian.laplacian f) {z : ℂ | 0 < z.im} :=
    fun z hz => (hf z hz).continuousAt_laplacian.continuousWithinAt
  apply exists_holder_fderiv_of_bounded_weak_laplacian
    (continuous_oddReflection_of_norm_le_mul_im hfc hg)
    (hasCompactSupport_oddReflection hc) (aestronglyMeasurable_oddReflection hΔ)
    (oddReflection_norm_le_of_bound hB) ?_ hα hα1
  intro φ hφ hcφ
  exact integral_laplacian_smul_oddReflection hφ hcφ hf hg hB



theorem exists_contDiff_one_extension_of_norm_laplacian_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖Laplacian.laplacian f z‖ ≤
      β * (fderiv ℝ f z).hilbertSchmidtInner (fderiv ℝ f z))
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → f z = 0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ρ > (0 : ℝ), ρ < R ∧ ∃ u : ℂ → F, ∃ C : ℝ≥0,
      ContDiff ℝ 1 u ∧ HolderWith C α (fderiv ℝ u) ∧
        EqOn u f {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
  obtain ⟨r, hr, hrR, K, hLip⟩ :=
    exists_lipschitzOnWith_near_zero_of_norm_laplacian_le hR hβ hf hd hΔ hzero
  have hgrowth (z : ℂ) (hz : ‖z‖ ≤ r) (hi : 0 ≤ z.im) : ‖f z‖ ≤ K * z.im := by
    have hqn : ‖(z.re : ℂ)‖ ≤ ‖z‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_re_le_norm z
    have he : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hdist : ‖z - (z.re : ℂ)‖ = z.im := by
      rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi]
    have hh := hLip.norm_sub_le ⟨hz, hi⟩ ⟨hqn.trans hz, by simp⟩
    rw [hzero (z.re : ℂ) (hqn.trans (hz.trans hrR.le)) (by simp), sub_zero, hdist] at hh
    exact hh
  have hDf (z : ℂ) (hz : ‖z‖ < r) (hi : 0 < z.im) : ‖fderiv ℝ f z‖ ≤ K := by
    apply norm_fderiv_le_of_lipschitzOn ℝ _ hLip
    have hopen : IsOpen {z : ℂ | ‖z‖ < r ∧ 0 < z.im} :=
      (isOpen_lt continuous_norm (continuous_const (y := r))).inter
        (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
    exact mem_of_superset (hopen.mem_nhds ⟨hz, hi⟩) (fun w hw => ⟨hw.1.le, hw.2.le⟩)
  let χ : ℂ → ℝ := ballCutoff 0 (r / 4) (r / 2)
  have hχ : ContDiff ℝ 2 χ := (ballCutoff_contDiff _ _ _).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hcχ : HasCompactSupport χ := ballCutoff_hasCompactSupport (by positivity) (by linarith)
  have hsχ {z : ℂ} (hz : z ∈ tsupport χ) : ‖z‖ ≤ r / 2 := by
    simpa only [mem_closedBall, dist_zero_right] using
      ballCutoff_tsupport_subset_closedBall (by positivity : 0 ≤ r / 4)
        (by linarith : r / 4 < r / 2) hz
  have hnχ (z : ℂ) : ‖χ z‖ ≤ 1 := by
    have hh := ballCutoff_mem_Icc (0 : ℂ) (r / 4) (r / 2) z
    change 0 ≤ χ z ∧ χ z ≤ 1 at hh
    simpa only [Real.norm_eq_abs, abs_of_nonneg hh.1] using hh.2
  obtain ⟨D, hD⟩ := (hcχ.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv (by norm_num))
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ χ 0)).trans (hD 0)
  have hcχΔ : HasCompactSupport (Laplacian.laplacian χ) :=
    hcχ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset χ)
  have hχΔ : Continuous (Laplacian.laplacian χ) :=
    continuous_iff_continuousAt.mpr (fun _ => hχ.contDiffAt.continuousAt_laplacian)
  obtain ⟨A, hA⟩ := hcχΔ.exists_bound_of_continuous hχΔ
  have hA0 : 0 ≤ A := (norm_nonneg (Laplacian.laplacian χ 0)).trans (hA 0)
  let g : ℂ → F := χ • f
  have hgc : HasCompactSupport g := hcχ.smul_right
  have hgz (z : ℂ) (hz : z ∉ tsupport χ) : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    change χ w • f w = 0
    rw [hw, Pi.zero_apply, zero_smul]
  have hgd (z : ℂ) (hi : 0 < z.im) : ContDiffAt ℝ 2 g z := by
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.smul (hd z ((hsχ hz).trans_lt (by linarith)) hi)
    · exact contDiffAt_const.congr_of_eventuallyEq (hgz z hz)
  have hgg (z : ℂ) (hi : 0 < z.im) : ‖g z‖ ≤ K * z.im := by
    by_cases hz : z ∈ tsupport χ
    · change ‖χ z • f z‖ ≤ _
      rw [norm_smul]
      exact (mul_le_mul (hnχ z) (hgrowth z ((hsχ hz).trans (by linarith)) hi.le)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [(hgz z hz).eq_of_nhds]
      change ‖(0 : F)‖ ≤ _
      simp only [norm_zero]
      positivity
  let B : ℝ := 2 * β * (K : ℝ) ^ 2 + 2 * D * K + A * (K * r)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hgΔ (z : ℂ) (hi : 0 < z.im) : ‖Laplacian.laplacian g z‖ ≤ B := by
    by_cases hz : z ∈ tsupport χ
    · have hzr : ‖z‖ < r := (hsχ hz).trans_lt (by linarith)
      have hzd := hd z (hzr.trans hrR) hi
      have hfΔ : ‖Laplacian.laplacian f z‖ ≤ 2 * β * (K : ℝ) ^ 2 := by
        have hh := (fderiv ℝ f z).hilbertSchmidtInner_self_le_finrank_mul_norm_sq
        norm_num only [Complex.finrank_real_complex, Nat.cast_ofNat] at hh
        have hsq := sq_le_sq₀ (norm_nonneg (fderiv ℝ f z)) K.coe_nonneg
        have hm := mul_le_mul_of_nonneg_left (hh.trans
          (mul_le_mul_of_nonneg_left (hsq.mpr (hDf z hzr hi)) (by norm_num))) hβ
        exact (hΔ z (hzr.trans hrR) hi).trans (by nlinarith only [hm])
      have hfv : ‖f z‖ ≤ K * r := (hgrowth z hzr.le hi.le).trans
        (mul_le_mul_of_nonneg_left ((Complex.im_le_norm z).trans hzr.le) K.coe_nonneg)
      have hp := hχ.contDiffAt.norm_laplacian_fun_smul_le hzd
      change ‖Laplacian.laplacian g z‖ ≤ _ at hp
      apply hp.trans
      calc
        _ ≤ 1 * (2 * β * (K : ℝ) ^ 2) + 2 * D * K + A * (K * r) := by
          gcongr
          · exact hnχ z
          · exact hD z
          · exact hDf z hzr hi
          · exact hA z
        _ = B := by simp only [one_mul, B]
    · rw [(laplacian_congr_nhds (hgz z hz)).eq_of_nhds]
      change ‖Laplacian.laplacian (fun _ : ℂ => (0 : F)) z‖ ≤ B
      simpa only [laplacian_const, Pi.zero_apply, norm_zero] using hB0
  obtain ⟨C, hC1, hCh⟩ := exists_holder_fderiv_oddReflection hgc hgd hgg hgΔ hα hα1
  refine ⟨r / 4, by positivity, by linarith, oddReflection g, C, hC1, hCh, ?_⟩
  intro z hz
  have hg0 (w : ℂ) (hw : w.im = 0) : g w = 0 := by
    by_cases hws : w ∈ tsupport χ
    · change χ w • f w = 0
      rw [hzero w ((hsχ hws).trans (by linarith)) hw, smul_zero]
    · exact (hgz w hws).eq_of_nhds
  rw [oddReflection_eq_of_im_nonneg g hg0 hz.2]
  change χ z • f z = f z
  rw [show χ z = 1 from ballCutoff_eq_one_of_mem_closedBall (by positivity) (by linarith)
    (by simpa only [mem_closedBall, dist_zero_right] using hz.1), one_smul]

private theorem hasCompactSupport_evenReflection_of_laplacian_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℂ → F} (hc : HasCompactSupport f)
    (hg : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (hfg : ∀ z : ℂ, 0 < z.im → Laplacian.laplacian f z = g z) :
    HasCompactSupport (evenReflection g) := by
  have hcΔ : HasCompactSupport (Laplacian.laplacian f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset f)
  have hcR := hasCompactSupport_evenReflection hcΔ
  have hzero : EqOn (evenReflection g) (fun _ => 0) (tsupport (evenReflection (Laplacian.laplacian f)))ᶜ := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) (hU := hcR.isClosed.isOpen_compl)
      (hf := (continuous_evenReflection hg).continuousOn) (hg := continuousOn_const)
    filter_upwards [ae_restrict_of_ae (evenReflection_congr_ae hfg),
      ae_restrict_mem hcR.isClosed.measurableSet.compl] with z hz hzK
    rw [← hz, image_eq_zero_of_notMem_tsupport hzK]
  exact HasCompactSupport.intro hcR (fun z hz => hzero hz)

theorem exists_holder_iteratedFDeriv_two_evenReflection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : ℂ → F} (hc : HasCompactSupport f)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | 0 ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im})
    (hN : ∀ x : ℝ, fderivWithin ℝ f {z : ℂ | 0 ≤ z.im} x Complex.I = 0)
    (hfg : ∀ z : ℂ, 0 < z.im → Laplacian.laplacian f z = g z)
    {α K : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (hg : HolderOnWith K α g {z : ℂ | 0 ≤ z.im}) :
    ∃ C : ℝ≥0, ContDiff ℝ 2 (evenReflection f) ∧
      HolderWith C α (iteratedFDeriv ℝ 2 (evenReflection f)) := by
  have hgc := hg.continuousOn hα
  have hgext := continuous_evenReflection hgc
  have hcg := hasCompactSupport_evenReflection_of_laplacian_eq hc hgc hfg
  obtain ⟨B, hB⟩ := hcg.exists_bound_of_continuous hgext
  have hL : LocallyIntegrable (Laplacian.laplacian f) (volume.restrict {z : ℂ | 0 < z.im}) := by
    apply (hgext.locallyIntegrable.mono_measure (Measure.restrict_le_self)).congr
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const Complex.continuous_im).measurableSet] with z hz
    rw [evenReflection_of_im_nonneg g (show 0 < z.im from hz).le, hfg z hz]
  apply exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian
    (continuous_evenReflection hf.continuousOn) (hasCompactSupport_evenReflection hc)
    hB ?_ hα hα1 (holderWith_evenReflection hg)
  intro φ hφ hcφ
  rw [integral_laplacian_smul_evenReflection hφ hcφ hf hf2 hN hL]
  apply integral_congr_ae
  filter_upwards [evenReflection_congr_ae hfg] with z hz
  rw [hz]

private theorem upper_unique_diff : UniqueDiffOn ℝ {z : ℂ | 0 ≤ z.im} := by
  apply uniqueDiffOn_convex (convex_halfSpace_im_ge 0)
  refine ⟨Complex.I, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hH : {z : ℂ | 0 < z.im} ∈ 𝓝 Complex.I :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)
  exact mem_of_superset hH (fun z hz => (show 0 ≤ z.im from hz.le))

private theorem laplacianWithin_eq_at_of_contDiffAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {z : ℂ} (hz : 0 ≤ z.im) (hf : ContDiffAt ℝ 2 f z) :
    laplacianWithin f {w : ℂ | 0 ≤ w.im} z = Laplacian.laplacian f z := by
  rw [laplacianWithin_eq_iteratedFDerivWithin_complexPlane _ upper_unique_diff hz,
    laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDerivWithin_eq_iteratedFDeriv upper_unique_diff hf hz]

private theorem neumann_from_boundary_lifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : ℂ → F} (hc : HasCompactSupport L)
    (hC2 : ContDiffOn ℝ 2 L {z : ℂ | 0 ≤ z.im})
    (hN : ∀ s : ℝ, HasFDerivWithinAt L (0 : ℂ →L[ℝ] F)
      {z : ℂ | 0 ≤ z.im} (s : ℂ))
    {K α : ℝ≥0} (hH : HolderOnWith K α
      (laplacianWithin L {z : ℂ | 0 ≤ z.im}) {z : ℂ | 0 ≤ z.im})
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ContDiff ℝ 2 (evenReflection L) ∧
      HolderWith C α (iteratedFDeriv ℝ 2 (evenReflection L)) ∧
      EqOn (evenReflection L) L {z : ℂ | 0 ≤ z.im} := by
  have hC1 : ContDiffOn ℝ 1 L {z : ℂ | 0 ≤ z.im} := hC2.of_le (by norm_num)
  have hC2o : ContDiffOn ℝ 2 L {z : ℂ | 0 < z.im} :=
    hC2.mono (fun z hz => (show 0 ≤ z.im from hz.le))
  have hnormal (s : ℝ) : fderivWithin ℝ L {z : ℂ | 0 ≤ z.im} (s : ℂ) Complex.I = 0 := by
    rw [(hN s).fderivWithin (upper_unique_diff _ (by simp))]
    rfl
  have hLap (z : ℂ) (hz : 0 < z.im) : Laplacian.laplacian L z =
      laplacianWithin L {w : ℂ | 0 ≤ w.im} z := by
    exact (laplacianWithin_eq_at_of_contDiffAt hz.le ((hC2o z hz).contDiffAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz))).symm
  obtain ⟨C, hC, hHC⟩ := exists_holder_iteratedFDeriv_two_evenReflection hc hC1 hC2o
    hnormal hLap hα hα1 hH
  exact ⟨C, hC, hHC, fun z hz => evenReflection_of_im_nonneg L hz⟩

theorem exists_holder_iteratedFDeriv_two_laplacian_trace_lifting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : ℝ → F} (hc : HasCompactSupport b)
    {K α : ℝ≥0} (hH : HolderWith K α b) (hα : 0 < α) (hα1 : α < 1) :
    ∃ G : ℂ → F, HasCompactSupport G ∧ ContDiff ℝ 2 G ∧
      ContDiffOn ℝ ∞ G {z : ℂ | 0 < z.im} ∧
      (∀ s : ℝ, G (s : ℂ) = 0 ∧ fderiv ℝ G (s : ℂ) = 0 ∧
        Laplacian.laplacian G (s : ℂ) = b s) ∧
      ∃ C : ℝ≥0, HolderWith C α (iteratedFDeriv ℝ 2 G) := by
  obtain ⟨L, hLc, hL2, hLi, hjet, B, hB⟩ :=
    exists_holderOnWith_laplacianWithin_lifting (hH.continuous hα) hc hH hα1.le
  have hN := fun s => (hjet s).2.1
  obtain ⟨C, hG2, hGC, heq⟩ := neumann_from_boundary_lifting hLc hL2 hN hB hα hα1
  refine ⟨evenReflection L, hasCompactSupport_evenReflection hLc, hG2,
    hLi.congr (fun z hz => heq (show 0 ≤ z.im from hz.le)), ?_, C, hGC⟩
  intro s
  have hs : (s : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
  refine ⟨(heq hs).trans (hjet s).1, ?_, ?_⟩
  · rw [← fderivWithin_eq_fderiv (upper_unique_diff _ hs)
      (hG2.differentiable (by norm_num) (s : ℂ)),
      fderivWithin_congr' heq hs, (hN s).fderivWithin (upper_unique_diff _ hs)]
  · have he : evenReflection L =ᶠ[𝓝[{z : ℂ | 0 ≤ z.im}] (s : ℂ)] L :=
      heq.eventuallyEq_of_mem self_mem_nhdsWithin
    rw [← laplacianWithin_eq_at_of_contDiffAt hs hG2.contDiffAt,
      (laplacianWithin_congr_nhdsWithin he upper_unique_diff).eq_of_nhdsWithin hs,
      (hjet s).2.2]

private theorem exists_lipschitzOnWith_of_contDiffOn_compactSupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsClosed s) (hconv : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {f : E → F} (hf : ContDiffOn ℝ 1 f s) (hc : HasCompactSupport f) :
    ∃ L : ℝ≥0, LipschitzOnWith L f s := by
  have hd := hf.continuousOn_fderivWithin hu (by norm_num)
  have hk := (hc.inter_right hs).image_of_continuousOn (hd.mono inter_subset_right)
  obtain ⟨R, hR, hbound⟩ := hk.isBounded.exists_pos_norm_le
  refine ⟨⟨R, hR.le⟩, hconv.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun z hz => (hf.differentiableOn (by norm_num) z hz).hasFDerivWithinAt) ?_⟩
  intro z hz
  apply NNReal.coe_le_coe.mp
  change ‖fderivWithin ℝ f s z‖ ≤ R
  by_cases hzs : z ∈ tsupport f
  · exact hbound _ ⟨z, ⟨hzs, hz⟩, rfl⟩
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hzs).fderivWithin_eq_of_nhds
      (𝕜 := ℝ) (s := s)
    rw [he]
    simpa using hR.le

theorem exists_holder_iteratedFDeriv_two_oddReflection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : ℂ → F} (hc : HasCompactSupport f)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | 0 ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im})
    (hzero : ∀ s : ℝ, f (s : ℂ) = 0)
    (hfg : ∀ z : ℂ, 0 < z.im → Laplacian.laplacian f z = g z)
    {K α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hg : HolderOnWith K α g {z : ℂ | 0 ≤ z.im})
    (hgzero : ∀ s : ℝ, g (s : ℂ) = 0) :
    ∃ C : ℝ≥0, ContDiff ℝ 2 (oddReflection f) ∧
      HolderWith C α (iteratedFDeriv ℝ 2 (oddReflection f)) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffOn_compactSupport
    (isClosed_le continuous_const Complex.continuous_im) (convex_halfSpace_im_ge 0)
    upper_unique_diff hf hc
  have hgrowth (z : ℂ) (hz : 0 < z.im) : ‖f z‖ ≤ L * z.im := by
    have hh := hL.norm_sub_le hz.le (show (z.re : ℂ) ∈ {w : ℂ | 0 ≤ w.im} from by simp)
    rw [hzero z.re, sub_zero] at hh
    have he : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simpa only [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hz] using hh
  have hg0 (z : ℂ) (hz : z.im = 0) : g z = 0 := by
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz]
    rw [← he, hgzero]
  have hGH := holderWith_oddReflection hg hg0
  have hcΔ : HasCompactSupport (Laplacian.laplacian f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset f)
  have hcg : HasCompactSupport (oddReflection g) := by
    rw [← oddReflection_congr hfg]
    exact hasCompactSupport_oddReflection hcΔ
  obtain ⟨B, hB⟩ := hcg.exists_bound_of_continuous (hGH.continuous hα)
  have hDelta (z : ℂ) (hz : 0 < z.im) : ‖Laplacian.laplacian f z‖ ≤ B := by
    rw [hfg z hz, ← oddReflection_of_im_pos g hz]
    exact hB z
  have hfc : ContinuousOn f {z : ℂ | 0 < z.im} := hf2.continuousOn
  apply exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian
    (continuous_oddReflection_of_norm_le_mul_im hfc hgrowth)
    (hasCompactSupport_oddReflection hc) hB ?_ hα hα1 hGH
  intro φ hφ hcφ
  rw [integral_laplacian_smul_oddReflection hφ hcφ
    (fun z hz => (hf2 z hz).contDiffAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)) hgrowth hDelta,
    oddReflection_congr hfg]

private theorem holderWith_laplacian_of_iteratedFDeriv_two
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {K α : ℝ≥0} (hf : HolderWith K α (iteratedFDeriv ℝ 2 f)) :
    HolderWith (2 * K) α (Laplacian.laplacian f) := by
  have heval (v : Fin 2 → ℂ) (hv : ‖v‖ ≤ 1) :
      HolderWith K α (fun z => iteratedFDeriv ℝ 2 f z v) := by
    have hl : LipschitzWith 1
        (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) F => A v) := by
      apply LipschitzWith.mk_one
      intro A B
      rw [dist_eq_norm, dist_eq_norm]
      exact (A - B).unit_le_opNorm hv
    simpa only [Function.comp_def, one_mul, mul_one, NNReal.coe_one, NNReal.rpow_one] using hl.holderWith.comp hf
  have h1 : ‖(![1, 1] : Fin 2 → ℂ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    fin_cases i <;> norm_num
  have hI : ‖(![Complex.I, Complex.I] : Fin 2 → ℂ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    fin_cases i <;> norm_num
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  intro x y
  simpa only [two_mul, Pi.add_apply] using
    ((heval ![1, 1] h1).add (heval ![Complex.I, Complex.I] hI)) x y

theorem exists_contDiff_two_extension_of_holder_laplacian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : ℂ → F} (hc : HasCompactSupport f)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | 0 ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im})
    (hzero : ∀ s : ℝ, f (s : ℂ) = 0)
    (hfg : ∀ z : ℂ, 0 < z.im → Laplacian.laplacian f z = g z)
    {K α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hg : HolderOnWith K α g {z : ℂ | 0 ≤ z.im}) :
    ∃ u : ℂ → F, HasCompactSupport u ∧ ContDiff ℝ 2 u ∧
      (∃ C : ℝ≥0, HolderWith C α (iteratedFDeriv ℝ 2 u)) ∧
      EqOn u f {z : ℂ | 0 ≤ z.im} := by
  let b : ℝ → F := fun x => g (x : ℂ)
  have hbH : HolderWith K α b := by
    intro x y
    simpa only [b, Complex.isometry_ofReal.edist_eq] using
      hg (x : ℂ) (by simp) (y : ℂ) (by simp)
  have hcg := hasCompactSupport_evenReflection_of_laplacian_eq hc (hg.continuousOn hα) hfg
  have hbc : HasCompactSupport b := by
    have he : b = evenReflection g ∘ ((↑) : ℝ → ℂ) := by
      funext x
      exact (evenReflection_of_im_nonneg g (by simp : (0 : ℝ) ≤ (x : ℂ).im)).symm
    rw [he]
    exact hcg.comp_isClosedEmbedding Complex.isometry_ofReal.isClosedEmbedding
  obtain ⟨G, hcG, hG2, _, hGjet, C, hGH⟩ :=
    exists_holder_iteratedFDeriv_two_laplacian_trace_lifting hbc hbH hα hα1
  let w : ℂ → F := fun z => f z - G z
  let q : ℂ → F := fun z => g z - Laplacian.laplacian G z
  have hwc : HasCompactSupport w := hc.sub hcG
  have hw1 : ContDiffOn ℝ 1 w {z : ℂ | 0 ≤ z.im} :=
    hf.sub ((hG2.of_le (by norm_num)).contDiffOn)
  have hw2 : ContDiffOn ℝ 2 w {z : ℂ | 0 < z.im} := hf2.sub hG2.contDiffOn
  have hw0 (s : ℝ) : w (s : ℂ) = 0 := by
    simp only [w, hzero s, (hGjet s).1, sub_self]
  have hwq (z : ℂ) (hz : 0 < z.im) : Laplacian.laplacian w z = q z := by
    change Laplacian.laplacian (f - G) z = _
    rw [((hf2 z hz).contDiffAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).laplacian_sub hG2.contDiffAt]
    rw [hfg z hz]
  have hqH : HolderOnWith (K + 2 * C) α q {z : ℂ | 0 ≤ z.im} :=
    HolderWith.restrict_iff.mp (Schauder.holderWith_sub hg.holderWith
      ((holderWith_laplacian_of_iteratedFDeriv_two hGH).holderOnWith _).holderWith)
  have hq0 (s : ℝ) : q (s : ℂ) = 0 := by
    change g (s : ℂ) - Laplacian.laplacian G (s : ℂ) = 0
    rw [(hGjet s).2.2]
    exact sub_self _
  obtain ⟨A, hU2, hUH⟩ := exists_holder_iteratedFDeriv_two_oddReflection
    hwc hw1 hw2 hw0 hwq hα hα1 hqH hq0
  refine ⟨fun z => oddReflection w z + G z,
    (hasCompactSupport_oddReflection hwc).add hcG, hU2.add hG2, ?_, ?_⟩
  · refine ⟨A + C, ?_⟩
    rw [fun_iteratedFDeriv_add hU2 hG2]
    exact hUH.add hGH
  · intro z hz
    have hwaxis (y : ℂ) (hy : y.im = 0) : w y = 0 := by
      have he : (y.re : ℂ) = y := by apply Complex.ext <;> simp [hy]
      rw [← he]
      exact hw0 y.re
    change oddReflection w z + G z = f z
    rw [oddReflection_eq_of_im_nonneg w hwaxis hz]
    exact sub_add_cancel _ _

private theorem norm_sq_le_basisEquiv_mul_hilbertSchmidt
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] F) :
    ‖A‖ ^ 2 ≤ ‖((stdOrthonormalBasis ℝ E).continuousLinearMapEquiv (V := F)).symm.toContinuousLinearMap‖ ^ 2 *
      A.hilbertSchmidtInner A := by
  let L := (stdOrthonormalBasis ℝ E).continuousLinearMapEquiv (V := F)
  have h := L.symm.toContinuousLinearMap.le_opNorm (L A)
  change ‖L.symm (L A)‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L A‖ at h
  rw [L.symm_apply_apply] at h
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  rw [mul_pow] at hs
  have he : ‖L A‖ ^ 2 = A.hilbertSchmidtInner A := by
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_inner (stdOrthonormalBasis ℝ E)]
    exact (real_inner_self_eq_norm_sq _).symm
  rw [he] at hs
  exact hs

private theorem exists_contDiff_one_extension_of_quadratic_growth_equiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] E)
    {f : ℂ → F} {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖Laplacian.laplacian f z‖ ≤
      β * ‖fderiv ℝ f z‖ ^ 2)
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → f z = 0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ρ > (0 : ℝ), ρ < R ∧ ∃ u : ℂ → F, ∃ C : ℝ≥0,
      ContDiff ℝ 1 u ∧ HolderWith C α (fderiv ℝ u) ∧
        EqOn u f {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
  let w := e ∘ f
  let L := (stdOrthonormalBasis ℝ ℂ).continuousLinearMapEquiv (V := E)
  let B : ℝ := ‖e.toContinuousLinearMap‖ * β * ‖e.symm.toContinuousLinearMap‖ ^ 2 *
    ‖L.symm.toContinuousLinearMap‖ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hwd (z : ℂ) (hz : ‖z‖ < R) (hi : 0 < z.im) : ContDiffAt ℝ 2 w z :=
    e.contDiff.contDiffAt.comp z (hd z hz hi)
  have hwΔ (z : ℂ) (hz : ‖z‖ < R) (hi : 0 < z.im) :
      ‖Laplacian.laplacian w z‖ ≤ B * (fderiv ℝ w z).hilbertSchmidtInner (fderiv ℝ w z) := by
    have hde : fderiv ℝ f z = e.symm.toContinuousLinearMap.comp (fderiv ℝ w z) := by
      have h := e.symm.hasFDerivAt.comp z ((hwd z hz hi).differentiableAt (by norm_num)).hasFDerivAt
      have he : e.symm ∘ w = f := by funext x; exact e.symm_apply_apply (f x)
      rw [he] at h
      exact h.fderiv
    have hn : ‖fderiv ℝ f z‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖fderiv ℝ w z‖ := by
      rw [hde]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have hns := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
    rw [mul_pow] at hns
    have hhs := norm_sq_le_basisEquiv_mul_hilbertSchmidt (fderiv ℝ w z)
    have hla : Laplacian.laplacian w z = e (Laplacian.laplacian f z) := by
      exact (hd z hz hi).laplacian_CLM_comp_left (l := e.toContinuousLinearMap)
    rw [hla]
    calc
      ‖e (Laplacian.laplacian f z)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖Laplacian.laplacian f z‖ :=
        e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * (β * ‖fderiv ℝ f z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hΔ z hz hi) (norm_nonneg _)
      _ ≤ ‖e.toContinuousLinearMap‖ * (β * (‖e.symm.toContinuousLinearMap‖ ^ 2 *
          (‖L.symm.toContinuousLinearMap‖ ^ 2 *
            (fderiv ℝ w z).hilbertSchmidtInner (fderiv ℝ w z)))) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hβ
        exact hns.trans (mul_le_mul_of_nonneg_left hhs (sq_nonneg _))
      _ = B * (fderiv ℝ w z).hilbertSchmidtInner (fderiv ℝ w z) := by dsimp [B]; ring
  obtain ⟨ρ, hρ, hρR, u, C, hu, hDu, hue⟩ :=
    exists_contDiff_one_extension_of_norm_laplacian_le hR hB
      (e.continuous.comp_continuousOn hf) hwd hwΔ
      (fun z hz hi => by dsimp [w]; rw [hzero z hz hi, map_zero]) hα hα1
  let A := ContinuousLinearMap.compL ℝ ℂ E F e.symm.toContinuousLinearMap
  have he (z : ℂ) : fderiv ℝ (e.symm ∘ u) z = A (fderiv ℝ u z) :=
    (e.symm.hasFDerivAt.comp z (hu.differentiable (by norm_num) z).hasFDerivAt).fderiv
  refine ⟨ρ, hρ, hρR, e.symm ∘ u, ‖A‖₊ * C,
    e.symm.contDiff.comp hu, ?_, ?_⟩
  · have h := A.lipschitzWith.holderWith.comp hDu
    intro x y
    rw [he x, he y]
    simpa only [Function.comp_def, one_mul, NNReal.coe_one, NNReal.rpow_one] using! h x y
  · intro z hz
    change e.symm (u z) = f z
    rw [hue hz]
    exact e.symm_apply_apply (f z)

theorem exists_contDiff_one_extension_of_norm_laplacian_le_mul_norm_fderiv_sq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : ℂ → F} {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖Laplacian.laplacian f z‖ ≤
      β * ‖fderiv ℝ f z‖ ^ 2)
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → f z = 0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ρ > (0 : ℝ), ρ < R ∧ ∃ u : ℂ → F, ∃ C : ℝ≥0,
      ContDiff ℝ 1 u ∧ HolderWith C α (fderiv ℝ u) ∧
        EqOn u f {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let e : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  exact exists_contDiff_one_extension_of_quadratic_growth_equiv e hR hβ hf hd hΔ hzero hα hα1

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/BoundaryRegularity.lean ======
