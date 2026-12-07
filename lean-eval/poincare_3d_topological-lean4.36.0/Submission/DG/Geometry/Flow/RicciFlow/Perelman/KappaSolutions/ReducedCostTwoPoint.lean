-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Gaussian/DistanceCoercivity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PhysicalSpeed.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostDistanceBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostDistanceSlope.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostLocalRicci.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/EndpointRicci.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostTwoPoint.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Submission.DG.Analysis.Calculus.AbsolutelyContinuous
import Submission.DG.Analysis.Integration.Gaussian.VolumeTail
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSpeed
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Reparametrization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Integrability
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostDistanceGrowth
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientEndpoint
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Distance.MovingSlope
import Submission.DG.Analysis.Calculus.DiniComparison
import Submission.DG.Geometry.Curvature.DimensionOne.Flat
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientDistanceContinuity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCostContinuity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSqrtLipschitz
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientPrefix

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Gaussian/DistanceCoercivity.lean ======
section


noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem sq_div_le_of_upper_dini_sqrt_sum_bound
    {d : ℝ → ℝ} {L₁ L₂ tau a b : ℝ} (htau : 0 < tau)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hcont : ContinuousOn d (Icc 0 tau))
    (hac : ∀ c ∈ Ioc (0 : ℝ) tau, AbsolutelyContinuousOnInterval d c tau)
    (hzero : d 0 = 0) (hnonneg : 0 ≤ d tau)
    (hdini : ∀ t ∈ Ioo (0 : ℝ) tau, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      slope d t s ≤
        a * t ^ (-(1 / 2) : ℝ) +
          (b * (Real.sqrt L₁ + Real.sqrt L₂)) *
            tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) + ε) :
    (d tau) ^ 2 / tau ≤ 8 * a ^ 2 + 64 * b ^ 2 * (L₁ + L₂) := by
  have hhalf : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 tau :=
    intervalIntegrable_rpow' (by norm_num)
  have hquarter : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) volume 0 tau :=
    intervalIntegrable_rpow' (by norm_num)
  have hG := (hhalf.const_mul a).add
    (hquarter.const_mul ((b *
      (Real.sqrt L₁ + Real.sqrt L₂)) * tau ^ ((1 / 4) : ℝ)))
  have hint := hcont.sub_le_integral_of_dini_le htau.le hac hG hdini
  have hh : (∫ t in (0 : ℝ)..tau, t ^ (-(1 / 2) : ℝ)) = 2 * Real.sqrt tau := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
    norm_num
    rw [Real.sqrt_eq_rpow]
    ring
  have hq : (∫ t in (0 : ℝ)..tau, t ^ (-(3 / 4) : ℝ)) =
      4 * tau ^ ((1 / 4) : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
    norm_num
    ring
  rw [hzero, sub_zero, integral_add (hhalf.const_mul a)
      (hquarter.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hh, hq] at hint
  have hpow : tau ^ ((1 / 4) : ℝ) * tau ^ ((1 / 4) : ℝ) = Real.sqrt tau := by
    rw [← Real.rpow_add htau]
    norm_num
    exact (Real.sqrt_eq_rpow tau).symm
  have hprod : (b * (Real.sqrt L₁ + Real.sqrt L₂)) *
        tau ^ ((1 / 4) : ℝ) * (4 * tau ^ ((1 / 4) : ℝ)) =
      4 * (b * (Real.sqrt L₁ + Real.sqrt L₂)) *
        Real.sqrt tau := by
    rw [← hpow]
    ring
  rw [hprod] at hint
  have hbound : d tau / Real.sqrt tau ≤ 2 * a + 4 * b * (Real.sqrt L₁ + Real.sqrt L₂) := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr htau)).mpr
    nlinarith only [hint]
  have hsq₁ := Real.sq_sqrt hL₁
  have hsq₂ := Real.sq_sqrt hL₂
  have hsum : (Real.sqrt L₁ + Real.sqrt L₂) ^ 2 ≤ 2 * (L₁ + L₂) := by
    nlinarith only [hsq₁, hsq₂, sq_nonneg (Real.sqrt L₁ - Real.sqrt L₂)]
  have hupper := pow_le_pow_left₀
    (div_nonneg hnonneg (Real.sqrt_nonneg tau)) hbound 2
  rw [div_pow, Real.sq_sqrt htau.le] at hupper
  have hscaled := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (sq_nonneg b))
  nlinarith only [hupper, hscaled,
    sq_nonneg (2 * a - 4 * b * (Real.sqrt L₁ + Real.sqrt L₂))]

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private theorem square_le_sum_of_sqrt_bound {d L₁ L₂ : ℝ}
    (hd : 0 ≤ d) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (h : d ≤ 4 + 12 * (Real.sqrt L₁ + Real.sqrt L₂)) :
    (1 / 576 : ℝ) * d ^ 2 - 1 ≤ L₁ + L₂ := by
  have hsq₁ := Real.sq_sqrt hL₁
  have hsq₂ := Real.sq_sqrt hL₂
  have hsum : (Real.sqrt L₁ + Real.sqrt L₂) ^ 2 ≤ 2 * (L₁ + L₂) := by
    nlinarith only [hsq₁, hsq₂, sq_nonneg (Real.sqrt L₁ - Real.sqrt L₂)]
  have hupper : d ^ 2 ≤ (4 + 12 * (Real.sqrt L₁ + Real.sqrt L₂)) ^ 2 :=
    pow_le_pow_left₀ hd h 2
  nlinarith only [hupper, hsum, sq_nonneg (6 * (Real.sqrt L₁ + Real.sqrt L₂) - 4)]

theorem two_point_coercivity_of_upper_dini_sum_bound_interval_scaled
    {d : ℝ → ℝ} {L₁ L₂ tau a : ℝ} (ha : Real.sqrt 3 ≤ a) (htau : 0 < tau)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hcont : ContinuousOn d (Icc 0 tau))
    (hac : ∀ c ∈ Ioc (0 : ℝ) tau, AbsolutelyContinuousOnInterval d c tau)
    (hzero : d 0 = 0) (hnonneg : 0 ≤ d tau)
    (hdini : ∀ t ∈ Ioo (0 : ℝ) tau, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      slope d t s ≤
        2 * a * t ^ (-(1 / 2) : ℝ) +
          ((2 * a + Real.sqrt 3) * (Real.sqrt L₁ + Real.sqrt L₂)) *
            tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) + ε) :
    (1 / (576 * a ^ 2)) * (d tau) ^ 2 / tau - 1 ≤ L₁ + L₂ := by
  have ha0 : 0 < a := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).trans_le ha
  have hhalf : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 tau :=
    intervalIntegrable_rpow' (by norm_num)
  have hquarter : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) volume 0 tau :=
    intervalIntegrable_rpow' (by norm_num)
  have hG := (hhalf.const_mul (2 * a)).add
    (hquarter.const_mul (((2 * a + Real.sqrt 3) *
      (Real.sqrt L₁ + Real.sqrt L₂)) * tau ^ ((1 / 4) : ℝ)))
  have hint := hcont.sub_le_integral_of_dini_le htau.le hac hG hdini
  have hh : (∫ t in (0 : ℝ)..tau, t ^ (-(1 / 2) : ℝ)) = 2 * Real.sqrt tau := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
    norm_num
    rw [Real.sqrt_eq_rpow]
    ring
  have hq : (∫ t in (0 : ℝ)..tau, t ^ (-(3 / 4) : ℝ)) =
      4 * tau ^ ((1 / 4) : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
    norm_num
    ring
  rw [hzero, sub_zero, integral_add (hhalf.const_mul (2 * a))
      (hquarter.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hh, hq] at hint
  have hpow : tau ^ ((1 / 4) : ℝ) * tau ^ ((1 / 4) : ℝ) = Real.sqrt tau := by
    rw [← Real.rpow_add htau]
    norm_num
    exact (Real.sqrt_eq_rpow tau).symm
  have hprod : ((2 * a + Real.sqrt 3) * (Real.sqrt L₁ + Real.sqrt L₂)) *
        tau ^ ((1 / 4) : ℝ) * (4 * tau ^ ((1 / 4) : ℝ)) =
      4 * ((2 * a + Real.sqrt 3) * (Real.sqrt L₁ + Real.sqrt L₂)) *
        Real.sqrt tau := by
    rw [← hpow]
    ring
  rw [hprod] at hint
  have hcoeff := mul_le_mul_of_nonneg_right ha
    (add_nonneg (Real.sqrt_nonneg L₁) (Real.sqrt_nonneg L₂))
  have hbound : d tau / Real.sqrt tau / a ≤ 4 + 12 * (Real.sqrt L₁ + Real.sqrt L₂) := by
    apply (div_le_iff₀ ha0).mpr
    apply (div_le_iff₀ (Real.sqrt_pos.mpr htau)).mpr
    have hc : 4 * ((2 * a + Real.sqrt 3) * (Real.sqrt L₁ + Real.sqrt L₂)) ≤
        12 * a * (Real.sqrt L₁ + Real.sqrt L₂) := by
      nlinarith only [hcoeff]
    have hc' := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg tau)
    nlinarith only [hint, hc']
  have hout := square_le_sum_of_sqrt_bound
    (div_nonneg (div_nonneg hnonneg (Real.sqrt_nonneg tau)) ha0.le) hL₁ hL₂ hbound
  have heq : (1 / 576 : ℝ) * (d tau / Real.sqrt tau / a) ^ 2 =
      (1 / (576 * a ^ 2)) * (d tau) ^ 2 / tau := by
    rw [div_pow, div_pow, Real.sq_sqrt htau.le]
    ring
  rwa [heq] at hout

theorem two_point_coercivity_of_upper_dini_sum_bound_interval
    {d : ℝ → ℝ} {L₁ L₂ tau : ℝ} (htau : 0 < tau)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hcont : ContinuousOn d (Icc 0 tau))
    (hac : ∀ c ∈ Ioc (0 : ℝ) tau, AbsolutelyContinuousOnInterval d c tau)
    (hzero : d 0 = 0) (hnonneg : 0 ≤ d tau)
    (hdini : ∀ t ∈ Ioo (0 : ℝ) tau, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      slope d t s ≤
        8 * t ^ (-(1 / 2) : ℝ) +
          ((8 + Real.sqrt 3) * (Real.sqrt L₁ + Real.sqrt L₂)) *
            tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) + ε) :
    collapsedVolumeChi * (d tau) ^ 2 / tau - 1 ≤ L₁ + L₂ := by
  simpa only [collapsedVolumeChi, show (3 + 1 : ℝ) = 4 by norm_num] using
    two_point_coercivity_of_upper_dini_sum_bound_interval_scaled
      (a := 4) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      htau hL₁ hL₂ hcont hac hzero hnonneg
      (by simpa only [show (2 * 4 : ℝ) = 8 by norm_num] using hdini)

theorem two_point_coercivity_of_upper_dini_bound_interval
    {d : ℝ → ℝ} {L₁ L₂ tau : ℝ} (htau : 0 < tau)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hcont : ContinuousOn d (Icc 0 tau))
    (hac : ∀ c ∈ Ioc (0 : ℝ) tau, AbsolutelyContinuousOnInterval d c tau)
    (hzero : d 0 = 0) (hnonneg : 0 ≤ d tau)
    (hdini : ∀ t ∈ Ioo (0 : ℝ) tau, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      slope d t s ≤
        8 * t ^ (-(1 / 2) : ℝ) +
          (8 * Real.sqrt L₂ + Real.sqrt 3 * (Real.sqrt L₁ + Real.sqrt L₂)) *
            tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) + ε) :
    collapsedVolumeChi * (d tau) ^ 2 / tau - 1 ≤ L₁ + L₂ := by
  apply two_point_coercivity_of_upper_dini_sum_bound_interval
    htau hL₁ hL₂ hcont hac hzero hnonneg
  intro t ht ε hε
  filter_upwards [hdini t ht ε hε] with s hs
  apply hs.trans
  have hc : 8 * Real.sqrt L₂ + Real.sqrt 3 * (Real.sqrt L₁ + Real.sqrt L₂) ≤
      (8 + Real.sqrt 3) * (Real.sqrt L₁ + Real.sqrt L₂) := by
    nlinarith only [Real.sqrt_nonneg L₁]
  have hc' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg htau.le ((1 / 4) : ℝ)))
    (Real.rpow_nonneg ht.1.le (-(3 / 4) : ℝ))
  linarith only [hc']

theorem two_point_coercivity_of_upper_dini_bound
    {d : ℝ → ℝ} {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hcont : ContinuousOn d (Icc 0 1))
    (hac : ∀ c ∈ Ioc (0 : ℝ) 1, AbsolutelyContinuousOnInterval d c 1)
    (hzero : d 0 = 0) (hnonneg : 0 ≤ d 1)
    (hdini : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      slope d t s ≤
        8 * t ^ (-(1 / 2) : ℝ) +
          (8 * Real.sqrt L₂ + Real.sqrt 3 * (Real.sqrt L₁ + Real.sqrt L₂)) *
            t ^ (-(3 / 4) : ℝ) + ε) :
    collapsedVolumeChi * (d 1) ^ 2 - 1 ≤ L₁ + L₂ := by
  simpa only [div_one] using two_point_coercivity_of_upper_dini_bound_interval
    (by norm_num : (0 : ℝ) < 1) hL₁ hL₂ hcont hac hzero hnonneg
    (by simpa only [Real.one_rpow, mul_one] using hdini)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Gaussian/DistanceCoercivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PhysicalSpeed.lean ======
section


noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood Set MeasureTheory
open Bundle Filter Function DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
local instance physicalSpeedTopology : TopologicalSpace F.M := F.topology
local instance physicalSpeedCharted : ChartedSpace H F.M := F.charted
local instance physicalSpeedSmooth : IsManifold I ∞ F.M := F.smooth
local instance physicalSpeedT2 : T2Space F.M := F.t2
local instance physicalSpeedSigma : SigmaCompactSpace F.M := F.sigmaCompact

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lSpeedSq_squareRootReparametrization_le_of_ancient_action_eq_lCost
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (x y : F.M) {s tau : ℝ} (hs : 0 < s) (hst : s ≤ tau)
    (hstart : alpha 0 = x) (hend : alpha (Real.sqrt tau) = y)
    (hgeo : IsLRegularizedGeodesicOn F.S 0 alpha (Ioo 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 (alpha 0) (alpha (Real.sqrt tau)) tau) :
    (F.S.base.metric (-s)).inner (squareRootReparametrization alpha s)
      (lVelocity (I := I) (squareRootReparametrization alpha) s)
      (lVelocity (I := I) (squareRootReparametrization alpha) s) ≤
      3 * Real.sqrt tau * redLength F.S 0 x y tau / (s ^ (3 / 2 : ℝ)) := by
  rw [hstart] at hcost
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have htauSqrt : 0 < Real.sqrt tau := Real.sqrt_pos.mpr (hs.trans_le hst)
  have hsqrtLe : Real.sqrt s ≤ Real.sqrt tau := Real.sqrt_le_sqrt hst
  have hLag := lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha
  have hcont : ContinuousOn (lRegularizedLagrangian F.S 0 alpha) (Icc 0 (Real.sqrt tau)) := by
    apply hLag.comp (continuous_const.prodMk continuous_id).continuousOn
    intro r hr
    change (0 : ℝ) - r ^ 2 ∈ ancientTimeInterval.carrier
    simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr (sq_nonneg r)
  have hInt : IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume 0 (Real.sqrt tau) :=
    (by rw [← uIcc_of_le htauSqrt.le] at hcont; exact hcont.intervalIntegrable)
  have hIntHead : IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume 0 (Real.sqrt s) :=
    hInt.mono_set (by rw [uIcc_of_le hsqrt.le, uIcc_of_le htauSqrt.le]; exact Icc_subset_Icc le_rfl hsqrtLe)
  have hIntTail : IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume (Real.sqrt s) (Real.sqrt tau) :=
    hInt.mono_set (by rw [uIcc_of_le hsqrtLe, uIcc_of_le htauSqrt.le]; exact Icc_subset_Icc hsqrt.le le_rfl)
  have hscalar : ∀ r ∈ Icc 0 tau, ∀ z : F.M, 0 ≤ F.S.scalar (0-r) z := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro r hr z
    exact (hC (0-r) (by simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr hr.1) z).1
  have htail : 0 ≤ lRegularizedAction F.S 0 alpha (Real.sqrt s) (Real.sqrt tau) := by
    apply intervalIntegral.integral_nonneg hsqrtLe
    intro r hr
    have hr2 : r ^ 2 ≤ tau := (pow_le_pow_left₀ (hsqrt.le.trans hr.1) hr.2 2).trans_eq (Real.sq_sqrt (hs.trans_le hst).le)
    dsimp only [lRegularizedLagrangian]
    exact add_nonneg (mul_nonneg (by norm_num) (lRegularizedSpeedSq_nonneg F.S 0 alpha r))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (hscalar (r^2) ⟨sq_nonneg r, hr2⟩ (alpha r)))
  have hadd := lRegularizedAction_add F.S 0 alpha 0 (Real.sqrt s) (Real.sqrt tau) hIntHead hIntTail
  have hact : lRegularizedAction F.S 0 alpha 0 (Real.sqrt s) ≤ lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) := by linarith
  have hspeed := lRegularizedSpeedSq_le_six_action_div_of_ancient F hF alpha halpha hsqrt (fun r hr => hgeo r ⟨hr.1, hr.2.trans_le hsqrtLe⟩)
  have hsAct : lRegularizedAction F.S 0 alpha 0 (Real.sqrt s) ≤
      2 * Real.sqrt tau * redLength F.S 0 x y tau := by
    calc
      _ ≤ lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) := hact
      _ = lCost F.S 0 x (alpha (Real.sqrt tau)) tau := hcost
      _ = 2 * Real.sqrt tau * redLength F.S 0 x y tau := by rw [hend]; unfold redLength; field_simp [htauSqrt.ne']
  have hspeed2 : lRegularizedSpeedSq F.S 0 alpha (Real.sqrt s) ≤
      6 * (2 * Real.sqrt tau * redLength F.S 0 x y tau) / Real.sqrt s :=
    hspeed.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsAct (by norm_num)) hsqrt.le)
  have hvel := lVelocity_squareRootReparametrization_of_pos (I := I) alpha hs
  have hmetric := metric_smul2 (I := I) (F.S.base.metric (-s)) (2 * Real.sqrt s)
      (lVelocity (I := I) (squareRootReparametrization alpha) s)
  have hsq : (Real.sqrt s)^2 = s := Real.sq_sqrt hs.le
  dsimp only [lRegularizedSpeedSq] at hspeed2
  rw [Real.sq_sqrt hs.le, zero_sub] at hspeed2
  change (F.S.base.metric (-s)).inner (alpha (Real.sqrt s))
      (lVelocity (I := I) alpha (Real.sqrt s)) (lVelocity (I := I) alpha (Real.sqrt s)) ≤ _ at hspeed2
  rw [hvel] at hspeed2
  have hspeed3 := hmetric.symm.trans_le hspeed2
  dsimp only [squareRootReparametrization] at hspeed3 ⊢
  have hpower : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpower]
  apply (le_div_iff₀ (mul_pos hs hsqrt)).mpr
  have hfactor : 2 * Real.sqrt s * (2 * Real.sqrt s) = 4 * s := by nlinarith [hsq]
  rw [hfactor] at hspeed3
  have hc := (le_div_iff₀ hsqrt).mp hspeed3
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PhysicalSpeed.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostDistanceBound.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set MeasureTheory intervalIntegral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

section Numeric

private theorem integral_rpow_neg_three_quarters :
    (∫ s in (0 : ℝ)..1, s ^ (-(3 / 4) : ℝ)) = 4 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
  norm_num

private theorem integral_rpow_neg_one_quarter :
    (∫ s in (0 : ℝ)..1, s ^ (-(1 / 4) : ℝ)) = 4 / 3 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4)))]
  norm_num

private theorem integral_rpow_one_quarter :
    (∫ s in (0 : ℝ)..1, s ^ ((1 / 4) : ℝ)) = 4 / 5 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 / 4)))]
  norm_num

private def growthMajor : ℝ := (8 + Real.sqrt 3) * 4 + 4 * Real.sqrt 3 * (4 / 3) + 3 * (4 / 5)

private def growthMinor : ℝ := Real.sqrt 3 * 4

private theorem intervalIntegrable_growthSum :
    IntervalIntegrable
      (fun s : ℝ => (8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
        4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) volume 0 1 :=
  (((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul _).add
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 4))).const_mul _)).add
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (1 / 4))).const_mul _)

private theorem integral_growthSum :
    (∫ s in (0 : ℝ)..1, (8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
        4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) =
      (8 + Real.sqrt 3) * 4 + 4 * Real.sqrt 3 * (4 / 3) + 3 * (4 / 5) := by
  have h1 : IntervalIntegrable (fun s : ℝ => (8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ))
      volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul _
  have h2 : IntervalIntegrable (fun s : ℝ => 4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ))
      volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 4))).const_mul _
  have h3 : IntervalIntegrable (fun s : ℝ => 3 * s ^ ((1 / 4) : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (1 / 4))).const_mul _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow_neg_three_quarters,
    integral_rpow_neg_one_quarter, integral_rpow_one_quarter]

private theorem integral_growthTail {LM : ℝ} :
    (∫ s in (0 : ℝ)..1, Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) =
      Real.sqrt 3 * 4 * Real.sqrt (LM + 1) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_rpow_neg_three_quarters]

private theorem integral_growthIntegrand_dimThree {Lm LM : ℝ} :
    (∫ s in (0 : ℝ)..1,
        ((8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) + 4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) +
            3 * s ^ ((1 / 4) : ℝ)) * Real.sqrt (Lm + 1) +
          Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) =
      growthMajor * Real.sqrt (Lm + 1) + growthMinor * Real.sqrt (LM + 1) := by
  have htail : IntervalIntegrable
      (fun s : ℝ => Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul _).mul_const _
  rw [intervalIntegral.integral_add (intervalIntegrable_growthSum.mul_const _) htail,
    intervalIntegral.integral_mul_const, integral_growthTail, integral_growthSum]
  simp only [growthMajor, growthMinor]

private theorem growthMajor_sq_add_growthMinor_sq_le :
    growthMajor ^ 2 + growthMinor ^ 2 ≤ 4608 := by
  have h3lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h3nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hmajor_lt : growthMajor < 54 := by
    dsimp only [growthMajor]
    nlinarith [h3lt, h3nn]
  have hmajor_nn : 0 ≤ growthMajor := by
    dsimp only [growthMajor]
    nlinarith [h3nn]
  have hminor_lt : growthMinor < 7 := by
    dsimp only [growthMinor]
    have h : Real.sqrt 3 < 7 / 4 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 4)]
      norm_num
    nlinarith [h, h3nn]
  have hminor_nn : 0 ≤ growthMinor := by
    dsimp only [growthMinor]
    nlinarith [h3nn]
  nlinarith [hmajor_lt, hmajor_nn, hminor_lt, hminor_nn]

private theorem sq_le_of_growthBound {D Lm LM : ℝ} (hD : 0 ≤ D) (hLm : 0 ≤ Lm)
    (hLM : 0 ≤ LM)
    (h : D ≤ growthMajor * Real.sqrt (Lm + 1) + growthMinor * Real.sqrt (LM + 1)) :
    D ^ 2 ≤ 9216 * (LM + 1 + Lm) := by
  have hmajor : 0 ≤ growthMajor := by
    dsimp only [growthMajor]
    nlinarith [Real.sqrt_nonneg 3]
  have hminor : 0 ≤ growthMinor := by
    dsimp only [growthMinor]
    nlinarith [Real.sqrt_nonneg 3]
  have hnonneg : 0 ≤ growthMajor * Real.sqrt (Lm + 1) + growthMinor * Real.sqrt (LM + 1) :=
    add_nonneg (mul_nonneg hmajor (Real.sqrt_nonneg _))
      (mul_nonneg hminor (Real.sqrt_nonneg _))
  have hsqLm : (Real.sqrt (Lm + 1)) ^ 2 = Lm + 1 := Real.sq_sqrt (by linarith)
  have hsqLM : (Real.sqrt (LM + 1)) ^ 2 = LM + 1 := Real.sq_sqrt (by linarith)
  have hcs : (growthMajor * Real.sqrt (Lm + 1) + growthMinor * Real.sqrt (LM + 1)) ^ 2 ≤
      (growthMajor ^ 2 + growthMinor ^ 2) * (LM + Lm + 2) := by
    nlinarith [sq_nonneg (growthMajor * Real.sqrt (LM + 1) -
      growthMinor * Real.sqrt (Lm + 1)), hsqLm, hsqLM]
  have hsq : D ^ 2 ≤
      (growthMajor * Real.sqrt (Lm + 1) + growthMinor * Real.sqrt (LM + 1)) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hnonneg, abs_of_nonneg hD]
    exact h
  have ht : 0 ≤ LM + Lm := by linarith
  have hlast : (growthMajor ^ 2 + growthMinor ^ 2) * (LM + Lm + 2) ≤
      9216 * (LM + 1 + Lm) := by
    have h1 : (growthMajor ^ 2 + growthMinor ^ 2) * (LM + Lm) ≤
        4608 * (LM + Lm) :=
      mul_le_mul_of_nonneg_right growthMajor_sq_add_growthMinor_sq_le ht
    have h2 : (4608 : ℝ) * (LM + Lm) ≤ 9216 * (LM + Lm) := by nlinarith [ht]
    have h3 : (growthMajor ^ 2 + growthMinor ^ 2) * 2 ≤ 9216 := by
      nlinarith [growthMajor_sq_add_growthMinor_sq_le]
    nlinarith [h1, h2, h3]
  exact hsq.trans (hcs.trans hlast)

theorem right_pos_of_far_of_sq_le {D Lm LM : ℝ}
    (hfar : 1 + Lm < collapsedVolumeChi * D ^ 2)
    (hbound : D ^ 2 ≤ 9216 * (LM + 1 + Lm)) : 0 < LM := by
  have hchi : 0 < collapsedVolumeChi := collapsedVolumeChi_pos
  have hchiSq : collapsedVolumeChi * (9216 : ℝ) = 1 := by norm_num [collapsedVolumeChi]
  have h1 : collapsedVolumeChi * D ^ 2 ≤ collapsedVolumeChi * (9216 * (LM + 1 + Lm)) :=
    mul_le_mul_of_nonneg_left hbound hchi.le
  rw [← mul_assoc, hchiSq, one_mul] at h1
  linarith

theorem exists_far_sq_le_data :
    ∃ D Lm LM : ℝ, 0 ≤ D ∧ 0 ≤ Lm ∧ 0 ≤ LM ∧
      1 + Lm < collapsedVolumeChi * D ^ 2 ∧ D ^ 2 ≤ 9216 * (LM + 1 + Lm) ∧ 0 < LM := by
  refine ⟨100, 0, 399, by norm_num, le_rfl, by norm_num, ?_, by norm_num, by norm_num⟩
  norm_num [collapsedVolumeChi]

theorem eikonal_bound_at_far_data :
    100 ≤ ((8 + Real.sqrt 3) * 4 + 4 * Real.sqrt 3 * (4 / 3) + 3 * (4 / 5)) * Real.sqrt (0 + 1) +
      (Real.sqrt 3 * 4) * Real.sqrt (399 + 1) := by
  have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h400 : Real.sqrt (399 + 1) = 20 := by
    rw [show (399 : ℝ) + 1 = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h400]
  nlinarith [h3]

theorem exists_far_not_sq_le :
    ∃ D Lm LM : ℝ, 0 ≤ D ∧ 0 ≤ Lm ∧ 0 ≤ LM ∧
      1 + Lm < collapsedVolumeChi * D ^ 2 ∧ ¬ D ^ 2 ≤ 9216 * (LM + 1 + Lm) := by
  refine ⟨1000, 0, 0, by norm_num, le_rfl, le_rfl, ?_, ?_⟩
  · norm_num [collapsedVolumeChi]
  · norm_num

end Numeric

section DistanceGrowth

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance boundTopology : TopologicalSpace F.M := F.topology
local instance boundCharted : ChartedSpace H F.M := F.charted
local instance boundSmooth : IsManifold I ∞ F.M := F.smooth
local instance boundT2 : T2Space F.M := F.t2
local instance boundSigma : SigmaCompactSpace F.M := F.sigmaCompact

def ReducedCostDistanceEikonal
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) : Prop :=
  ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F → ∀ (hdim : Module.finrank ℝ E = 3),
    let _ := hdim
    ∀ (x a b : F.M) {tau : ℝ}, 0 < tau →
      redLength F.S 0 x b tau ≤ redLength F.S 0 x a tau →
      1 + redLength F.S 0 x b tau <
          collapsedVolumeChi *
            ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 / tau →
        (Real.sqrt tau)⁻¹ *
            (riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal ≤
          ∫ s in (0 : ℝ)..1,
            ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) *
                s ^ (-(3 / 4) : ℝ) + 4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) +
              3 * s ^ ((1 / 4) : ℝ)) *
              Real.sqrt (redLength F.S 0 x b tau + 1) +
            Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) *
              Real.sqrt (redLength F.S 0 x a tau + 1)

def ReducedCostDistanceBound
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) : Prop :=
  ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F → ∀ (hdim : Module.finrank ℝ E = 3),
    let _ := hdim
    ∀ (x a b : F.M) {tau : ℝ}, 0 < tau →
      redLength F.S 0 x b tau ≤ redLength F.S 0 x a tau →
      1 + redLength F.S 0 x b tau <
          collapsedVolumeChi *
            ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 / tau →
        ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 ≤
          9216 * tau * (redLength F.S 0 x a tau + 1 + redLength F.S 0 x b tau)

def ReducedCostAdditiveBound
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) : Prop :=
  ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F → ∀ (hdim : Module.finrank ℝ E = 3),
    let _ := hdim
    ∀ (x a b : F.M) {tau : ℝ}, 0 < tau →
      collapsedVolumeChi *
          ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 / tau - 1 ≤
        lCost F.S 0 x a tau / (2 * Real.sqrt tau) +
          lCost F.S 0 x b tau / (2 * Real.sqrt tau)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_growthIntegrand {Lm LM : ℝ} :
    IntervalIntegrable (fun s : ℝ =>
      ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
        4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) *
        Real.sqrt (Lm + 1) +
      Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) volume 0 1 := by
  have h1 : IntervalIntegrable
      (fun s : ℝ => s ^ (-(3 / 4) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))
  have h2 : IntervalIntegrable
      (fun s : ℝ => s ^ (-(1 / 4) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 4))
  have h3 : IntervalIntegrable
      (fun s : ℝ => s ^ ((1 / 4) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < (1 / 4))
  have hsum : IntervalIntegrable (fun s : ℝ =>
      (4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
        4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) volume 0 1 :=
    ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
  exact (hsum.mul_const _).add ((h1.const_mul (Real.sqrt 3)).mul_const _)

theorem reducedCostDistanceEikonal_of_distanceGrowth
    (h : ReducedCostDistanceGrowth (I := I) F) :
    ReducedCostDistanceEikonal (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x a b tau htau hle hfar
  obtain ⟨gamma₁, gamma₂, speed, h0₁, h0₂, h1₁, h1₂, hcont, hderiv, hint, hbound⟩ :=
    h hF hdim x a b htau hle hfar
  let U : ℝ → ℝ := fun s => (Real.sqrt tau)⁻¹ *
    (riemannianEDistOf (F.S.base.metric (-(tau * s))) (gamma₁ s) (gamma₂ s)).toReal
  have hftc : (∫ s in (0 : ℝ)..1, speed s) = U 1 - U 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint
  have hU0 : U 0 = 0 := by
    dsimp only [U]
    rw [mul_zero, neg_zero, h0₁, h0₂, riemannianEDistOf_self, ENNReal.toReal_zero, mul_zero]
  have hU1 : U 1 = (Real.sqrt tau)⁻¹ *
      (riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal := by
    dsimp only [U]
    rw [mul_one, h1₁, h1₂]
  have hnormsq : U 1 ≤ ∫ s in (0 : ℝ)..1, |speed s| := by
    have hval : U 1 = ∫ s in (0 : ℝ)..1, speed s := by rw [hftc, hU0, sub_zero]
    rw [hval]
    calc (∫ s in (0 : ℝ)..1, speed s) ≤ |∫ s in (0 : ℝ)..1, speed s| := le_abs_self _
      _ ≤ ∫ s in (0 : ℝ)..1, |speed s| :=
          intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := speed) (a := 0) (b := 1) (by norm_num : (0 : ℝ) ≤ 1)
  have hmono : (∫ s in (0 : ℝ)..1, |speed s|) ≤
      ∫ s in (0 : ℝ)..1,
        ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
          4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) *
          Real.sqrt (redLength F.S 0 x b tau + 1) +
        Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) *
          Real.sqrt (redLength F.S 0 x a tau + 1) :=
    intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := 0) (b := 1)
      (by norm_num) hint.abs intervalIntegrable_growthIntegrand
      (fun s hs => hbound s ⟨hs.1, hs.2.le⟩)
  simpa only [hU1] using hnormsq.trans hmono

private theorem scalar_nonneg_of_ancient {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} :
    ∀ s ∈ Icc 0 tau, ∀ y : F.M, 0 ≤ F.S.scalar (0 - s) y := by
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  intro s hs y
  have hmem : -s ∈ ancientTimeInterval.carrier := by
    rw [ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr (by linarith [hs.1])
  simpa only [zero_sub] using (hC (-s) hmem y).1

private theorem redLength_nonneg_of_ancient {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    0 ≤ redLength F.S 0 x y tau := by
  rw [redLength]
  exact div_nonneg
    (lCost_nonneg_of_scalar_nonneg F.S 0 htau.le (scalar_nonneg_of_ancient (I := I) F hF) x y)
    (by positivity)

private theorem self_le_of_near_regime {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) {c : ℝ}
    (hnear : c * ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau ≤
      1 + lCost F.S 0 p p tau / (2 * Real.sqrt tau)) :
    c * ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
        lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
      lCost F.S 0 p q tau / (2 * Real.sqrt tau) := by
  have hother : 0 ≤ lCost F.S 0 p q tau / (2 * Real.sqrt tau) :=
    div_nonneg
      (lCost_nonneg_of_scalar_nonneg F.S 0 htau.le
        (scalar_nonneg_of_ancient (I := I) F hF) p q)
      (by positivity)
  linarith

theorem reducedCostDistanceBound_of_eikonal
    (h : ReducedCostDistanceEikonal (I := I) F) : ReducedCostDistanceBound (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x a b tau htau hle hfar
  have hD := h hF hdim x a b htau hle hfar
  have hcoef : (4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) =
      8 + Real.sqrt 3 := by
    simp only [hdim]
    norm_num
  have hEq : (∫ s in (0 : ℝ)..1,
        ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
          4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) *
          Real.sqrt (redLength F.S 0 x b tau + 1) +
        Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) *
          Real.sqrt (redLength F.S 0 x a tau + 1)) =
      growthMajor * Real.sqrt (redLength F.S 0 x b tau + 1) +
        growthMinor * Real.sqrt (redLength F.S 0 x a tau + 1) := by
    rw [show (∫ s in (0 : ℝ)..1,
          ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
            4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) *
            Real.sqrt (redLength F.S 0 x b tau + 1) +
          Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) *
            Real.sqrt (redLength F.S 0 x a tau + 1)) =
        (∫ s in (0 : ℝ)..1,
          ((8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) + 4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) +
              3 * s ^ ((1 / 4) : ℝ)) * Real.sqrt (redLength F.S 0 x b tau + 1) +
            Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) *
              Real.sqrt (redLength F.S 0 x a tau + 1)) from
      intervalIntegral.integral_congr (fun s _ => by rw [hcoef])]
    exact integral_growthIntegrand_dimThree
  have hbound : (Real.sqrt tau)⁻¹ *
      (riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal ≤
      growthMajor * Real.sqrt (redLength F.S 0 x b tau + 1) +
        growthMinor * Real.sqrt (redLength F.S 0 x a tau + 1) := hD.trans_eq hEq
  have hDnn : 0 ≤ (Real.sqrt tau)⁻¹ *
      (riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal :=
    mul_nonneg (by positivity) (by positivity)
  have hsq := sq_le_of_growthBound hDnn
    (redLength_nonneg_of_ancient (I := I) F hF x b htau)
    (redLength_nonneg_of_ancient (I := I) F hF x a htau) hbound
  have hscale : tau * ((Real.sqrt tau)⁻¹ *
      (riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 =
      ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt htau.le]
    field_simp
  calc
    ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 =
        tau * ((Real.sqrt tau)⁻¹ *
          (riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 := hscale.symm
    _ ≤ tau * (9216 * (redLength F.S 0 x a tau + 1 + redLength F.S 0 x b tau)) :=
        mul_le_mul_of_nonneg_left hsq htau.le
    _ = 9216 * tau * (redLength F.S 0 x a tau + 1 + redLength F.S 0 x b tau) := by ring

theorem reducedCostDistanceBound_of_additive
    (h : ReducedCostAdditiveBound (I := I) F) : ReducedCostDistanceBound (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x a b tau htau hle hfar
  have hkey := h hF hdim x a b htau
  have hchiSq : collapsedVolumeChi * (9216 : ℝ) = 1 := by norm_num [collapsedVolumeChi]
  change ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 ≤
    9216 * tau * (lCost F.S 0 x a tau / (2 * Real.sqrt tau) + 1 +
      lCost F.S 0 x b tau / (2 * Real.sqrt tau))
  have hkey' : collapsedVolumeChi *
      ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 ≤
      (lCost F.S 0 x a tau / (2 * Real.sqrt tau) + 1 +
        lCost F.S 0 x b tau / (2 * Real.sqrt tau)) * tau := by
    have h0 : collapsedVolumeChi *
        ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 / tau ≤
        lCost F.S 0 x a tau / (2 * Real.sqrt tau) + 1 +
          lCost F.S 0 x b tau / (2 * Real.sqrt tau) := by linarith
    rwa [div_le_iff₀ htau] at h0
  have hX : ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 =
      collapsedVolumeChi * ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 *
        9216 := by
    rw [mul_assoc, mul_comm (((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2)
      (9216 : ℝ), ← mul_assoc, hchiSq, one_mul]
  calc
    ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 =
        collapsedVolumeChi * ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 *
          9216 := hX
    _ ≤ ((lCost F.S 0 x a tau / (2 * Real.sqrt tau) + 1 +
          lCost F.S 0 x b tau / (2 * Real.sqrt tau)) * tau) * 9216 :=
        mul_le_mul_of_nonneg_right hkey' (by norm_num)
    _ = 9216 * tau * (lCost F.S 0 x a tau / (2 * Real.sqrt tau) + 1 +
          lCost F.S 0 x b tau / (2 * Real.sqrt tau)) := by ring

theorem ancientKappaThree_reducedCost_two_point_of_additive
    (hbound : ReducedCostAdditiveBound (I := I) F)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) := by
  have hkey := hbound hF hdim p p q htau
  linarith

theorem ancientKappaThree_reducedCost_two_point_of_distanceBound
    (hbound : ReducedCostDistanceBound (I := I) F)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) := by
  have hdist : (riemannianEDistOf (F.S.base.metric (-tau)) q p).toReal =
      (riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal := by
    rw [riemannianEDistOf_comm]
  have hchi : collapsedVolumeChi = (9216 : ℝ)⁻¹ := by norm_num [collapsedVolumeChi]
  rcases le_total (redLength F.S 0 p q tau) (redLength F.S 0 p p tau) with hle | hle
  · by_cases hfar : 1 + redLength F.S 0 p p tau < collapsedVolumeChi *
        ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau
    · have hfar' : 1 + redLength F.S 0 p q tau < collapsedVolumeChi *
          ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau := by linarith
      have hdata := hbound hF hdim p p q htau hle hfar'
      have hkey : collapsedVolumeChi *
          ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau ≤
          redLength F.S 0 p p tau + 1 + redLength F.S 0 p q tau := by
        rw [hchi, div_le_iff₀ htau]
        calc
          (9216 : ℝ)⁻¹ * ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 ≤
              (9216 : ℝ)⁻¹ * (9216 * tau *
                (redLength F.S 0 p p tau + 1 + redLength F.S 0 p q tau)) :=
            mul_le_mul_of_nonneg_left hdata (by norm_num)
          _ = (redLength F.S 0 p p tau + 1 + redLength F.S 0 p q tau) * tau := by
            field_simp
      have hmain : collapsedVolumeChi *
          ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
          redLength F.S 0 p p tau ≤ redLength F.S 0 p q tau := by linarith [hkey]
      simpa only [redLength] using hmain
    · exact self_le_of_near_regime (I := I) F hF p q htau (le_of_not_gt hfar)
  · by_cases hfar : 1 + redLength F.S 0 p p tau < collapsedVolumeChi *
        ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau
    · have hfar' : 1 + redLength F.S 0 p p tau < collapsedVolumeChi *
          ((riemannianEDistOf (F.S.base.metric (-tau)) q p).toReal) ^ 2 / tau := by
        rw [hdist]
        exact hfar
      have hdata := hbound hF hdim p q p htau hle hfar'
      rw [hdist] at hdata
      have hkey : collapsedVolumeChi *
          ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau ≤
          redLength F.S 0 p p tau + 1 + redLength F.S 0 p q tau := by
        rw [hchi, div_le_iff₀ htau]
        calc
          (9216 : ℝ)⁻¹ * ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 ≤
              (9216 : ℝ)⁻¹ * (9216 * tau *
                (redLength F.S 0 p q tau + 1 + redLength F.S 0 p p tau)) :=
            mul_le_mul_of_nonneg_left hdata (by norm_num)
          _ = (redLength F.S 0 p p tau + 1 + redLength F.S 0 p q tau) * tau := by
            ring
      have hmain : collapsedVolumeChi *
          ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
          redLength F.S 0 p p tau ≤ redLength F.S 0 p q tau := by linarith [hkey]
      simpa only [redLength] using hmain
    · exact self_le_of_near_regime (I := I) F hF p q htau (le_of_not_gt hfar)

end DistanceGrowth

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostDistanceBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostDistanceSlope.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set MeasureTheory intervalIntegral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance distanceSlopeTopology : TopologicalSpace F.M := F.topology
local instance distanceSlopeCharted : ChartedSpace H F.M := F.charted
local instance distanceSlopeSmooth : IsManifold I ∞ F.M := F.smooth
local instance distanceSlopeT2 : T2Space F.M := F.t2
local instance distanceSlopeSigma : SigmaCompactSpace F.M := F.sigmaCompact

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_reducedCostSlopeIntegrand {Lm LM : ℝ} :
    IntervalIntegrable (fun s : ℝ =>
      ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
        4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) *
        Real.sqrt (Lm + 1) +
      Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) volume 0 1 := by
  have h1 : IntervalIntegrable
      (fun s : ℝ => s ^ (-(3 / 4) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))
  have h2 : IntervalIntegrable
      (fun s : ℝ => s ^ (-(1 / 4) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 4))
  have h3 : IntervalIntegrable
      (fun s : ℝ => s ^ ((1 / 4) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < (1 / 4))
  have hsum : IntervalIntegrable (fun s : ℝ =>
      (4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
        4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) volume 0 1 :=
    ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
  exact (hsum.mul_const _).add ((h1.const_mul (Real.sqrt 3)).mul_const _)

private theorem redLength_nonneg_of_ancient_data {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    0 ≤ redLength F.S 0 x y tau := by
  rw [redLength]
  refine div_nonneg (lCost_nonneg_of_scalar_nonneg F.S 0 htau.le ?_ x y) (by positivity)
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  intro s hs y'
  have hmem : -s ∈ ancientTimeInterval.carrier := by
    rw [ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr (by linarith [hs.1])
  simpa only [zero_sub] using (hC (-s) hmem y').1

def ReducedCostDistanceSlope
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) : Prop :=
  ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F → ∀ (hdim : Module.finrank ℝ E = 3),
    let _ := hdim
    ∀ (x a b : F.M) {tau : ℝ}, 0 < tau →
      redLength F.S 0 x b tau ≤ redLength F.S 0 x a tau →
      1 + redLength F.S 0 x b tau <
          collapsedVolumeChi *
            ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 / tau →
        ∃ (gamma₁ gamma₂ : ℝ → F.M),
          gamma₁ 0 = x ∧ gamma₂ 0 = x ∧ gamma₁ 1 = a ∧ gamma₂ 1 = b ∧
          ContinuousOn (fun s : ℝ => (Real.sqrt tau)⁻¹ *
            (riemannianEDistOf (F.S.base.metric (-(tau * s))) (gamma₁ s) (gamma₂ s)).toReal)
            (Icc 0 1) ∧
          (∀ c ∈ Ioc (0 : ℝ) 1, AbsolutelyContinuousOnInterval
            (fun s : ℝ => (Real.sqrt tau)⁻¹ *
              (riemannianEDistOf (F.S.base.metric (-(tau * s)))
                (gamma₁ s) (gamma₂ s)).toReal) c 1) ∧
          ∀ t ∈ Ioo (0 : ℝ) 1, ∀ eps : ℝ, 0 < eps →
            ∀ᶠ s in 𝓝[>] t,
              slope (fun r : ℝ => (Real.sqrt tau)⁻¹ *
                (riemannianEDistOf (F.S.base.metric (-(tau * r)))
                  (gamma₁ r) (gamma₂ r)).toReal) t s ≤
                ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) *
                    t ^ (-(3 / 4) : ℝ) +
                  4 * Real.sqrt 3 * t ^ (-(1 / 4) : ℝ) + 3 * t ^ ((1 / 4) : ℝ)) *
                  Real.sqrt (redLength F.S 0 x b tau + 1) +
                Real.sqrt 3 * t ^ (-(3 / 4) : ℝ) *
                  Real.sqrt (redLength F.S 0 x a tau + 1) + eps

theorem reducedCostDistanceEikonal_of_slope
    (h : ReducedCostDistanceSlope (I := I) F) : ReducedCostDistanceEikonal (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x a b tau htau hle hfar
  obtain ⟨gamma₁, gamma₂, h0₁, h0₂, h1₁, h1₂, hcont, hac, hdini⟩ :=
    h hF hdim x a b htau hle hfar
  let U : ℝ → ℝ := fun s => (Real.sqrt tau)⁻¹ *
    (riemannianEDistOf (F.S.base.metric (-(tau * s))) (gamma₁ s) (gamma₂ s)).toReal
  let G : ℝ → ℝ := fun t =>
    ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * t ^ (-(3 / 4) : ℝ) +
      4 * Real.sqrt 3 * t ^ (-(1 / 4) : ℝ) + 3 * t ^ ((1 / 4) : ℝ)) *
      Real.sqrt (redLength F.S 0 x b tau + 1) +
    Real.sqrt 3 * t ^ (-(3 / 4) : ℝ) * Real.sqrt (redLength F.S 0 x a tau + 1)
  have hGint : IntervalIntegrable G volume 0 1 :=
    intervalIntegrable_reducedCostSlopeIntegrand (E := E)
      (Lm := redLength F.S 0 x b tau) (LM := redLength F.S 0 x a tau)
  have hcontU : ContinuousOn U (Icc 0 1) := hcont
  have hacU : ∀ c ∈ Ioc (0 : ℝ) 1, AbsolutelyContinuousOnInterval U c 1 := hac
  have hdiniU : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ eps : ℝ, 0 < eps →
      ∀ᶠ s in 𝓝[>] t, slope U t s ≤ G t + eps := hdini
  have hstep := ContinuousOn.sub_le_integral_of_dini_le (f := U) (g := G) (a := 0) (b := 1)
    (by norm_num) hcontU hacU hGint hdiniU
  have hU0 : U 0 = 0 := by
    dsimp only [U]
    rw [mul_zero, neg_zero, h0₁, h0₂, riemannianEDistOf_self, ENNReal.toReal_zero, mul_zero]
  have hU1 : U 1 = (Real.sqrt tau)⁻¹ *
      (riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal := by
    dsimp only [U]
    rw [mul_one, h1₁, h1₂]
  have hmain : (Real.sqrt tau)⁻¹ *
      (riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal ≤ ∫ s in (0 : ℝ)..1, G s := by
    have h' : U 1 - U 0 ≤ ∫ s in (0 : ℝ)..1, G s := hstep
    rwa [hU1, hU0, sub_zero] at h'
  simpa only [G] using hmain

theorem reducedCostDistanceBound_of_slope
    (h : ReducedCostDistanceSlope (I := I) F) : ReducedCostDistanceBound (I := I) F :=
  reducedCostDistanceBound_of_eikonal (I := I) F (reducedCostDistanceEikonal_of_slope (I := I) F h)

theorem ancientKappaThree_reducedCost_two_point_of_slope
    (h : ReducedCostDistanceSlope (I := I) F)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) :=
  ancientKappaThree_reducedCost_two_point_of_distanceBound (I := I) F
    (reducedCostDistanceBound_of_slope (I := I) F h) hF hdim p q htau

theorem reducedCostDistanceSlope_of_growth
    (h : ReducedCostDistanceGrowth (I := I) F) : ReducedCostDistanceSlope (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x a b tau htau hle hfar
  obtain ⟨gamma₁, gamma₂, speed, h0₁, h0₂, h1₁, h1₂, hcont, hderiv, hint, hbound⟩ :=
    h hF hdim x a b htau hle hfar
  let U : ℝ → ℝ := fun s => (Real.sqrt tau)⁻¹ *
    (riemannianEDistOf (F.S.base.metric (-(tau * s))) (gamma₁ s) (gamma₂ s)).toReal
  let G : ℝ → ℝ := fun t =>
    ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * t ^ (-(3 / 4) : ℝ) +
      4 * Real.sqrt 3 * t ^ (-(1 / 4) : ℝ) + 3 * t ^ ((1 / 4) : ℝ)) *
      Real.sqrt (redLength F.S 0 x b tau + 1) +
    Real.sqrt 3 * t ^ (-(3 / 4) : ℝ) * Real.sqrt (redLength F.S 0 x a tau + 1)
  have hderivU : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt U (speed t) t := hderiv
  have hboundU : ∀ t ∈ Ioc (0 : ℝ) 1, |speed t| ≤ G t := hbound
  have hcontU : ContinuousOn U (Icc 0 1) := hcont
  have hIntU : ∀ c ∈ Ioc (0 : ℝ) 1, IntervalIntegrable speed volume c 1 := by
    intro c hc
    refine hint.mono_set (fun y hy => ?_)
    rw [uIcc_of_le hc.2] at hy
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ⟨hc.1.le.trans hy.1, hy.2⟩
  have hftcU : ∀ c ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc c 1,
      (∫ r in c..y, speed r) = U y - U c := by
    intro c hc y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 ?_ ?_ ?_
    · exact hcontU.mono (Icc_subset_Icc hc.1.le hy.2)
    · intro r hr
      exact hderivU r ⟨hc.1.trans hr.1, hr.2.trans_le hy.2⟩
    · refine hint.mono_set ?_
      intro r hr
      rw [uIcc_of_le hy.1] at hr
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ⟨hc.1.le.trans hr.1, le_trans hr.2 hy.2⟩
  refine ⟨gamma₁, gamma₂, h0₁, h0₂, h1₁, h1₂, hcontU, ?_, ?_⟩
  · intro c hc
    have hAcInt : AbsolutelyContinuousOnInterval (fun y => ∫ r in c..y, speed r) c 1 :=
      (hIntU c hc).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hAcConst : AbsolutelyContinuousOnInterval (fun _ : ℝ => U c) c 1 :=
      (LipschitzWith.const (U c)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hAcConst.add hAcInt).congr ?_
    intro y hy
    rw [uIcc_of_le hc.2] at hy
    simp only [Pi.add_apply]
    linarith [hftcU c hc y hy]
  · intro t ht eps heps
    have hspeed : speed t ≤ G t := (abs_le.mp (hboundU t ⟨ht.1, ht.2.le⟩)).2
    filter_upwards [((hderivU t ht).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually_lt_const
      (by linarith : speed t < G t + eps)] with s hs
    exact le_of_lt hs

theorem reducedCostAdditiveBound_of_distanceBound
    (h : ReducedCostDistanceBound (I := I) F) : ReducedCostAdditiveBound (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x a b tau htau
  have hchi : collapsedVolumeChi = (9216 : ℝ)⁻¹ := by norm_num [collapsedVolumeChi]
  have hsym : (riemannianEDistOf (F.S.base.metric (-tau)) b a).toReal =
      (riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal := by
    rw [riemannianEDistOf_comm]
  have hnonneg_b := redLength_nonneg_of_ancient_data F hF x b htau
  have hkey : collapsedVolumeChi *
      ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 / tau ≤
      redLength F.S 0 x a tau + 1 + redLength F.S 0 x b tau := by
    rcases le_total (redLength F.S 0 x b tau) (redLength F.S 0 x a tau) with hle | hle
    · by_cases hfar : 1 + redLength F.S 0 x b tau < collapsedVolumeChi *
          ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 / tau
      · have hdata := h hF hdim x a b htau hle hfar
        rw [hchi, div_le_iff₀ htau]
        calc (9216 : ℝ)⁻¹ *
              ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 ≤
              (9216 : ℝ)⁻¹ * (9216 * tau *
                (redLength F.S 0 x a tau + 1 + redLength F.S 0 x b tau)) :=
              mul_le_mul_of_nonneg_left hdata (by norm_num)
          _ = (redLength F.S 0 x a tau + 1 + redLength F.S 0 x b tau) * tau := by
              field_simp
      · linarith [le_of_not_gt hfar]
    · by_cases hfar : 1 + redLength F.S 0 x a tau < collapsedVolumeChi *
          ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 / tau
      · have hfar' : 1 + redLength F.S 0 x a tau < collapsedVolumeChi *
            ((riemannianEDistOf (F.S.base.metric (-tau)) b a).toReal) ^ 2 / tau := by
          rw [hsym]
          exact hfar
        have hdata := h hF hdim x b a htau hle hfar'
        rw [hsym] at hdata
        rw [hchi, div_le_iff₀ htau]
        calc (9216 : ℝ)⁻¹ *
              ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 ≤
              (9216 : ℝ)⁻¹ * (9216 * tau *
                (redLength F.S 0 x b tau + 1 + redLength F.S 0 x a tau)) :=
              mul_le_mul_of_nonneg_left hdata (by norm_num)
          _ = (redLength F.S 0 x a tau + 1 + redLength F.S 0 x b tau) * tau := by
              field_simp
              ring
      · linarith [le_of_not_gt hfar, hnonneg_b]
  calc collapsedVolumeChi *
        ((riemannianEDistOf (F.S.base.metric (-tau)) a b).toReal) ^ 2 / tau - 1 ≤
        redLength F.S 0 x a tau + redLength F.S 0 x b tau := by linarith [hkey]
    _ = lCost F.S 0 x a tau / (2 * Real.sqrt tau) +
        lCost F.S 0 x b tau / (2 * Real.sqrt tau) := by
        rw [redLength, redLength]

theorem reducedCostDistanceBound_iff_reducedCostAdditiveBound :
    ReducedCostDistanceBound (I := I) F ↔ ReducedCostAdditiveBound (I := I) F :=
  ⟨reducedCostAdditiveBound_of_distanceBound (I := I) F,
    reducedCostDistanceBound_of_additive (I := I) F⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostDistanceSlope.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostLocalRicci.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance localRicciTopology : TopologicalSpace F.M := F.topology
local instance localRicciCharted : ChartedSpace H F.M := F.charted
local instance localRicciSmooth : IsManifold I ∞ F.M := F.smooth
local instance localRicciC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance localRicciT2 : T2Space F.M := F.t2
local instance localRicciSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem ricciTensor_le_of_sqrt_redLength_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p z : F.M) {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (hscalar : F.S.scalar (-s) z ≤ 3 * redLength F.S 0 p z s / s)
    (hell : Real.sqrt (redLength F.S 0 p z s) ≤ B)
    (v : TangentSpace I z) :
    ricciTensor (F.S.base.metric (-s)) z v v ≤
      3 * B ^ 2 / s * (F.S.base.metric (-s)).inner z v v := by
  have htime : -s ∈ ancientTimeInterval.carrier := by
    rw [ancientTimeInterval_carrier]
    exact neg_nonpos.mpr hs.le
  have hop : metricAlgebraicCurvatureTensorAt (I := I) (F.S.base.metric (-s)) z ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c u w
    have h := hF.nonnegativeCurvatureOperator (-s) htime z n c u w
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, SolutionFamily.rm04, metricRm04_apply] using h
  have hnonneg : 0 ≤ redLength F.S 0 p z s := by
    unfold redLength
    refine div_nonneg (lCost_nonneg_of_scalar_nonneg F.S 0 hs.le ?_ p z) (by positivity)
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro t ht y
    exact (hC (0-t) (by simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr ht.1) y).1
  have hellsq : redLength F.S 0 p z s ≤ B ^ 2 := by
    nlinarith [Real.sq_sqrt hnonneg, Real.sqrt_nonneg (redLength F.S 0 p z s)]
  have hR : metricScalarAt (I := I) (F.S.base.metric (-s)) z ≤ 3 * B ^ 2 / s :=
    hscalar.trans ((div_le_div_iff_of_pos_right hs).mpr (by linarith))
  have hRhalf : metricScalarAt (I := I) (F.S.base.metric (-s)) z / 2 ≤ 3 * B ^ 2 / s := by
    have hnonnegBound : 0 ≤ 3 * B ^ 2 / s := by positivity
    linarith
  have hric := metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative
    (F.S.base.metric (-s)) z hop v
  rw [metricRicciAt_apply_eq_ricciTensor] at hric
  exact hric.trans (mul_le_mul_of_nonneg_right hRhalf (metric_inner_self_nonneg _ _ _))

omit [I.Boundaryless] in
theorem sqrt_redLength_le_on_ball_of_lipschitz
    (p x z : F.M) {s A : ℝ} (hs : 0 < s) (hA : 0 ≤ A)
    (hcenter : Real.sqrt (redLength F.S 0 p x s) ≤ A)
    (hlip : Real.sqrt (redLength F.S 0 p z s) ≤ Real.sqrt (redLength F.S 0 p x s) +
      Real.sqrt 3 / (2 * Real.sqrt s) * (riemannianEDistOf (F.S.base.metric (-s)) x z).toReal)
    (hball : riemannianEDistOf (F.S.base.metric (-s)) x z <
      ENNReal.ofReal (Real.sqrt s / (1 + A))) :
    Real.sqrt (redLength F.S 0 p z s) ≤ 1 + A := by
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hB : 0 < 1 + A := by linarith
  have hdist := ENNReal.toReal_lt_of_lt_ofReal hball
  have hs3 : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hcoef : 0 ≤ Real.sqrt 3 / (2 * Real.sqrt s) := by positivity
  have hstep := mul_le_mul_of_nonneg_left hdist.le hcoef
  have heq : Real.sqrt 3 / (2 * Real.sqrt s) * (Real.sqrt s / (1 + A)) =
      Real.sqrt 3 / (2 * (1 + A)) := by field_simp [hsqrt.ne', hB.ne']
  rw [heq] at hstep
  have hsmall : Real.sqrt 3 / (2 * (1 + A)) ≤ 1 := by
    apply (div_le_one (mul_pos (by norm_num) hB)).mpr
    linarith
  linarith

omit [I.Boundaryless] in
theorem sqrt_redLength_le_of_prefix_bound
    (p x y : F.M) {s tau : ℝ} (hs : 0 < s) (htau : 0 < tau)
    (hprefix : redLength F.S 0 p x s ≤
      (Real.sqrt tau / Real.sqrt s) * redLength F.S 0 p y tau) :
    Real.sqrt (redLength F.S 0 p x s) ≤
      tau ^ ((1 / 4) : ℝ) * s ^ (-(1 / 4) : ℝ) *
        Real.sqrt (redLength F.S 0 p y tau) := by
  have h := Real.sqrt_le_sqrt hprefix
  rw [Real.sqrt_mul (div_nonneg (Real.sqrt_nonneg tau) (Real.sqrt_nonneg s)),
    Real.sqrt_div (Real.sqrt_nonneg tau)] at h
  have hquarter (t : ℝ) (ht : 0 ≤ t) : Real.sqrt (Real.sqrt t) = t ^ ((1 / 4) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
    norm_num
  rw [hquarter tau htau.le, hquarter s hs.le] at h
  have hinv : (s ^ ((1 / 4) : ℝ))⁻¹ = s ^ (-(1 / 4) : ℝ) := by
    rw [Real.rpow_neg hs.le]
  rw [div_eq_mul_inv, hinv] at h
  exact h

theorem ricciTensor_le_on_endpoint_balls_of_sqrt_redLength_lipschitz
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p x₁ x₂ q₁ q₂ : F.M) {s tau : ℝ} (hs : 0 < s) (htau : 0 < tau)
    (hprefix₁ : redLength F.S 0 p x₁ s ≤
      (Real.sqrt tau / Real.sqrt s) * redLength F.S 0 p q₁ tau)
    (hprefix₂ : redLength F.S 0 p x₂ s ≤
      (Real.sqrt tau / Real.sqrt s) * redLength F.S 0 p q₂ tau)
    (hscalar : ∀ z, F.S.scalar (-s) z ≤ 3 * redLength F.S 0 p z s / s)
    (hlip : ∀ x y, Real.sqrt (redLength F.S 0 p y s) ≤ Real.sqrt (redLength F.S 0 p x s) +
      Real.sqrt 3 / (2 * Real.sqrt s) * (riemannianEDistOf (F.S.base.metric (-s)) x y).toReal) :
    let B := 1 + tau ^ ((1 / 4) : ℝ) * s ^ (-(1 / 4) : ℝ) *
      (Real.sqrt (redLength F.S 0 p q₁ tau) + Real.sqrt (redLength F.S 0 p q₂ tau))
    ∀ z : F.M, ∀ v : TangentSpace I z,
      (riemannianEDistOf (F.S.base.metric (-s)) x₁ z < ENNReal.ofReal (Real.sqrt s / B) ∨
        riemannianEDistOf (F.S.base.metric (-s)) x₂ z < ENNReal.ofReal (Real.sqrt s / B)) →
      ricciTensor (F.S.base.metric (-s)) z v v ≤
        3 * B ^ 2 / s * (F.S.base.metric (-s)).inner z v v := by
  let c := tau ^ ((1 / 4) : ℝ) * s ^ (-(1 / 4) : ℝ)
  let A := c * (Real.sqrt (redLength F.S 0 p q₁ tau) + Real.sqrt (redLength F.S 0 p q₂ tau))
  have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg htau.le _) (Real.rpow_nonneg hs.le _)
  have hA : 0 ≤ A := mul_nonneg hc (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcenter₁ : Real.sqrt (redLength F.S 0 p x₁ s) ≤ A := by
    have h := sqrt_redLength_le_of_prefix_bound F p x₁ q₁ hs htau hprefix₁
    have hother := mul_nonneg hc (Real.sqrt_nonneg (redLength F.S 0 p q₂ tau))
    change _ ≤ c * Real.sqrt (redLength F.S 0 p q₁ tau) at h
    dsimp only [A]
    nlinarith
  have hcenter₂ : Real.sqrt (redLength F.S 0 p x₂ s) ≤ A := by
    have h := sqrt_redLength_le_of_prefix_bound F p x₂ q₂ hs htau hprefix₂
    have hother := mul_nonneg hc (Real.sqrt_nonneg (redLength F.S 0 p q₁ tau))
    change _ ≤ c * Real.sqrt (redLength F.S 0 p q₂ tau) at h
    dsimp only [A]
    nlinarith
  change ∀ z : F.M, ∀ v : TangentSpace I z,
    (riemannianEDistOf (F.S.base.metric (-s)) x₁ z < ENNReal.ofReal (Real.sqrt s / (1+A)) ∨
      riemannianEDistOf (F.S.base.metric (-s)) x₂ z < ENNReal.ofReal (Real.sqrt s / (1+A))) →
    ricciTensor (F.S.base.metric (-s)) z v v ≤ 3 * (1+A)^2 / s * (F.S.base.metric (-s)).inner z v v
  intro z v hz
  apply ricciTensor_le_of_sqrt_redLength_le F hF p z hs (by linarith) (hscalar z) _ v
  rcases hz with hz | hz
  · exact sqrt_redLength_le_on_ball_of_lipschitz F p x₁ z hs hA hcenter₁ (hlip x₁ z) hz
  · exact sqrt_redLength_le_on_ball_of_lipschitz F p x₂ z hs hA hcenter₂ (hlip x₂ z) hz

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostLocalRicci.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/EndpointRicci.lean ======
section


noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open scoped ENNReal Manifold ContDiff Topology Bundle

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]
  {D : RealTimeInterval}

theorem upperRightDiniLE_moving_distance_of_endpoint_ricci_bounds_of_two_le_finrank
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : 2 ≤ Module.finrank ℝ E) {T t B vx vy : ℝ}
    (ht : 0 < t) (hB : 0 < B) (hreg : T - t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric (T - t)))
    (x y : ℝ → M) (hx : ContMDiffAt 𝓘(ℝ, ℝ) I 1 x t)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ) I 1 y t)
    (hspeedx : Real.sqrt ((S.base.metric (T - t)).inner (x t)
      (mfderiv 𝓘(ℝ, ℝ) I x t 1) (mfderiv 𝓘(ℝ, ℝ) I x t 1)) ≤ vx)
    (hspeedy : Real.sqrt ((S.base.metric (T - t)).inner (y t)
      (mfderiv 𝓘(ℝ, ℝ) I y t 1) (mfderiv 𝓘(ℝ, ℝ) I y t 1)) ≤ vy)
    (hRic : ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf (S.base.metric (T - t)) (x t) z <
          ENNReal.ofReal (Real.sqrt t / B) ∨
        riemannianEDistOf (S.base.metric (T - t)) (y t) z <
          ENNReal.ofReal (Real.sqrt t / B)) →
      ricciTensor (S.base.metric (T - t)) z w w ≤
        3 * B ^ 2 / t * (S.base.metric (T - t)).inner z w w) :
    UpperRightDiniLE
      (fun s => (riemannianEDistOf (S.base.metric (T - s)) (x s) (y s)).toReal)
      t (2 * ((Module.finrank ℝ E : ℝ) + 1) * B / Real.sqrt t + vx + vy) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let K := 3 * B ^ 2 / (((Module.finrank ℝ E : ℝ) - 1) * t)
  let r := Real.sqrt t / B
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr ht) hB
  have hdim' : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hn : 0 < (Module.finrank ℝ E : ℝ) - 1 := by linarith
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hRic' : ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf (S.base.metric (T - t)) (x t) z < ENNReal.ofReal r ∨
        riemannianEDistOf (S.base.metric (T - t)) (y t) z < ENNReal.ofReal r) →
      ricciTensor (S.base.metric (T - t)) z w w ≤
        ((Module.finrank ℝ E : ℝ) - 1) * K * (S.base.metric (T - t)).inner z w w := by
    intro z w hw
    have hh := hRic z w hw
    convert hh using 1
    dsimp only [K]
    field_simp [hn.ne', ht.ne']
  have hroot : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hrootne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hKmul : ((Module.finrank ℝ E : ℝ) - 1) * K * r =
      3 * B / Real.sqrt t := by
    dsimp only [K, r]
    field_simp [hn.ne', ht.ne', hB.ne', hrootne]
    exact hroot
  have hinvr : 1 / r = B / Real.sqrt t := by
    dsimp only [r]
    field_simp
  have hlongcoef : 2 * ((Module.finrank ℝ E : ℝ) - 1) *
      ((2 / 3 : ℝ) * K * r + 1 / r) =
        2 * ((Module.finrank ℝ E : ℝ) + 1) * B / Real.sqrt t := by
    calc
      _ = (4 / 3 : ℝ) * (((Module.finrank ℝ E : ℝ) - 1) * K * r) +
          2 * ((Module.finrank ℝ E : ℝ) - 1) * (1 / r) := by ring
      _ = _ := by rw [hKmul, hinvr]; ring
  have hshortcoef : 2 * ((Module.finrank ℝ E : ℝ) - 1) * K * r ≤
      2 * ((Module.finrank ℝ E : ℝ) + 1) * B / Real.sqrt t := by
    calc
      _ = 6 * B / Real.sqrt t := by rw [mul_assoc 2, mul_assoc 2, hKmul]; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg t)
        nlinarith only [hdim', hB]
  intro ε hε
  by_cases hshort : (riemannianEDistOf (S.base.metric (T - t)) (x t) (y t)).toReal < 2 * r
  · filter_upwards [eventually_slope_riemannianEDistOf_lt_of_lt_two_mul S hS hreg
      hcomplete hK hr x y hx hy hshort hRic' ε hε] with s hs
    exact hs.le.trans (add_le_add (add_le_add (add_le_add hshortcoef hspeedx) hspeedy) le_rfl)
  · filter_upwards [eventually_slope_riemannianEDistOf_lt_of_two_mul_le S hS hreg
      hcomplete hr x y hx hy (le_of_not_gt hshort) hRic' ε hε] with s hs
    rw [hlongcoef] at hs
    exact hs.le.trans (add_le_add (add_le_add (add_le_add le_rfl hspeedx) hspeedy) le_rfl)

theorem upperRightDiniLE_moving_distance_of_endpoint_ricci_bounds
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {T t B vx vy : ℝ}
    (ht : 0 < t) (hB : 0 < B) (hreg : T - t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric (T - t)))
    (x y : ℝ → M) (hx : ContMDiffAt 𝓘(ℝ, ℝ) I 1 x t)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ) I 1 y t)
    (hspeedx : Real.sqrt ((S.base.metric (T - t)).inner (x t)
      (mfderiv 𝓘(ℝ, ℝ) I x t 1) (mfderiv 𝓘(ℝ, ℝ) I x t 1)) ≤ vx)
    (hspeedy : Real.sqrt ((S.base.metric (T - t)).inner (y t)
      (mfderiv 𝓘(ℝ, ℝ) I y t 1) (mfderiv 𝓘(ℝ, ℝ) I y t 1)) ≤ vy)
    (hRic : ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf (S.base.metric (T - t)) (x t) z <
          ENNReal.ofReal (Real.sqrt t / B) ∨
        riemannianEDistOf (S.base.metric (T - t)) (y t) z <
          ENNReal.ofReal (Real.sqrt t / B)) →
      ricciTensor (S.base.metric (T - t)) z w w ≤
        3 * B ^ 2 / t * (S.base.metric (T - t)).inner z w w) :
    UpperRightDiniLE
      (fun s => (riemannianEDistOf (S.base.metric (T - s)) (x s) (y s)).toReal)
      t (8 * B / Real.sqrt t + vx + vy) := by
  have hdim' : 2 ≤ Module.finrank ℝ E := by omega
  simpa only [hdim, Nat.cast_ofNat, show (2 : ℝ) * (3 + 1) = 8 by norm_num] using
    upperRightDiniLE_moving_distance_of_endpoint_ricci_bounds_of_two_le_finrank
      S hS hdim' ht hB hreg hcomplete x y hx hy hspeedx hspeedy hRic

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/EndpointRicci.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostTwoPoint.lean ======
section


noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open scoped ENNReal Manifold ContDiff Topology Bundle

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) ancientTimeInterval)

local instance geometricDistanceTopology : TopologicalSpace F.M := F.topology
local instance geometricDistanceCharted : ChartedSpace H F.M := F.charted
local instance geometricDistanceSmooth : IsManifold I ∞ F.M := F.smooth
local instance geometricDistanceT2 : T2Space F.M := F.t2
local instance geometricDistanceSigma : SigmaCompactSpace F.M := F.sigmaCompact

omit [I.Boundaryless] in
private theorem ancient_reduced_length_nonneg
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) : 0 ≤ redLength F.S 0 p q tau := by
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  apply div_nonneg _ (by positivity)
  apply lCost_nonneg_of_scalar_nonneg F.S 0 htau.le
  intro s hs z
  simpa only [zero_sub] using (hC (-s) (by
    rw [ancientTimeInterval_carrier]
    exact neg_nonpos.mpr hs.1) z).1

private theorem physicalSpeed_of_ancient_minimizer
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (p q : F.M) {s tau : ℝ} (hs : 0 < s) (hst : s ≤ tau)
    (hstart : alpha 0 = p) (hend : alpha (Real.sqrt tau) = q)
    (hgeo : IsLRegularizedGeodesicOn F.S 0 alpha (Ioc 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau) :
    Real.sqrt ((F.S.base.metric (-s)).inner (squareRootReparametrization alpha s)
      (mfderiv 𝓘(ℝ, ℝ) I (squareRootReparametrization alpha) s 1)
      (mfderiv 𝓘(ℝ, ℝ) I (squareRootReparametrization alpha) s 1)) ≤
        Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ) *
          Real.sqrt (redLength F.S 0 p q tau) := by
  have hspeed := lSpeedSq_squareRootReparametrization_le_of_ancient_action_eq_lCost F hF
    alpha halpha p q hs hst hstart hend (fun r hr => hgeo r ⟨hr.1, hr.2.le⟩)
    (by simpa only [hstart] using hcost)
  have hL := ancient_reduced_length_nonneg F hF p q (hs.trans_le hst)
  have h := Real.sqrt_le_sqrt hspeed
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at h
  have hquarter : Real.sqrt (Real.sqrt tau) = tau ^ ((1 / 4) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (hs.trans_le hst).le]
    norm_num
  have hthreequarter : Real.sqrt (s ^ ((3 / 2) : ℝ)) = s ^ ((3 / 4) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    norm_num
  rw [hquarter, hthreequarter] at h
  change Real.sqrt _ ≤ _ at h
  calc
    _ ≤ (Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * Real.sqrt (redLength F.S 0 p q tau)) /
        s ^ ((3 / 4) : ℝ) := h
    _ = _ := by rw [div_eq_mul_inv, ← Real.rpow_neg hs.le]; ring

private theorem exists_reduced_minimizing_curves_with_endpoint_controls
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q₁ q₂ : F.M) {tau : ℝ} (htau : 0 < tau) :
    let L₁ := redLength F.S 0 p q₁ tau
    let L₂ := redLength F.S 0 p q₂ tau
    let B := fun s : ℝ => 1 + tau ^ ((1 / 4) : ℝ) * s ^ (-(1 / 4) : ℝ) *
      (Real.sqrt L₁ + Real.sqrt L₂)
    ∃ gamma₁ gamma₂ : ℝ → F.M,
      gamma₁ 0 = p ∧ gamma₂ 0 = p ∧ gamma₁ tau = q₁ ∧ gamma₂ tau = q₂ ∧
      ContinuousOn (fun s => (riemannianEDistOf (F.S.base.metric (-s))
        (gamma₁ s) (gamma₂ s)).toReal) (Icc 0 tau) ∧
      (∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 gamma₁ s ∧
        ContMDiffAt 𝓘(ℝ, ℝ) I 1 gamma₂ s) ∧
      (∀ s ∈ Ioc 0 tau,
        Real.sqrt ((F.S.base.metric (-s)).inner (gamma₁ s)
          (mfderiv 𝓘(ℝ, ℝ) I gamma₁ s 1) (mfderiv 𝓘(ℝ, ℝ) I gamma₁ s 1)) ≤
          Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ) * Real.sqrt L₁) ∧
      (∀ s ∈ Ioc 0 tau,
        Real.sqrt ((F.S.base.metric (-s)).inner (gamma₂ s)
          (mfderiv 𝓘(ℝ, ℝ) I gamma₂ s 1) (mfderiv 𝓘(ℝ, ℝ) I gamma₂ s 1)) ≤
          Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ) * Real.sqrt L₂) ∧
      (∀ s ∈ Ioc 0 tau, ∀ z : F.M, ∀ w : TangentSpace I z,
        (riemannianEDistOf (F.S.base.metric (-s)) (gamma₁ s) z <
            ENNReal.ofReal (Real.sqrt s / B s) ∨
          riemannianEDistOf (F.S.base.metric (-s)) (gamma₂ s) z <
            ENNReal.ofReal (Real.sqrt s / B s)) →
        ricciTensor (F.S.base.metric (-s)) z w w ≤
          3 * (B s) ^ 2 / s * (F.S.base.metric (-s)).inner z w w) := by
  obtain ⟨alpha₁, ha₁, h0₁, ht₁, hg₁, hc₁⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p q₁ htau
  obtain ⟨alpha₂, ha₂, h0₂, ht₂, hg₂, hc₂⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p q₂ htau
  let gamma₁ := squareRootReparametrization alpha₁
  let gamma₂ := squareRootReparametrization alpha₂
  have hsmooth₁ : ∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 gamma₁ s := by
    intro s hs
    exact ha₁.contMDiffAt.comp s (Real.contDiffAt_sqrt hs.1.ne').contMDiffAt
  have hsmooth₂ : ∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 gamma₂ s := by
    intro s hs
    exact ha₂.contMDiffAt.comp s (Real.contDiffAt_sqrt hs.1.ne').contMDiffAt
  have hgamma₁0 : gamma₁ 0 = p := by
    simp only [gamma₁, squareRootReparametrization, Real.sqrt_zero, h0₁]
  have hgamma₂0 : gamma₂ 0 = p := by
    simp only [gamma₂, squareRootReparametrization, Real.sqrt_zero, h0₂]
  refine ⟨gamma₁, gamma₂, hgamma₁0, hgamma₂0, ht₁, ht₂, ?_, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_moving_distance_from_common_initial_point F hF gamma₁ gamma₂
      (ha₁.continuous.comp Real.continuous_sqrt).continuousAt
      (ha₂.continuous.comp Real.continuous_sqrt).continuousAt
      (hgamma₁0.trans hgamma₂0.symm) hsmooth₁ hsmooth₂
  · exact fun s hs => ⟨hsmooth₁ s hs, hsmooth₂ s hs⟩
  · intro s hs
    exact physicalSpeed_of_ancient_minimizer F hF alpha₁ ha₁ p q₁ hs.1 hs.2 h0₁ ht₁ hg₁ hc₁
  · intro s hs
    exact physicalSpeed_of_ancient_minimizer F hF alpha₂ ha₂ p q₂ hs.1 hs.2 h0₂ ht₂ hg₂ hc₂
  · intro s hs
    apply ricciTensor_le_on_endpoint_balls_of_sqrt_redLength_lipschitz F hF p
      (gamma₁ s) (gamma₂ s) q₁ q₂ hs.1 htau
      (redLength_prefix_le_of_ancient_action_eq_lCost F hF alpha₁ ha₁ p q₁ hs.1 hs.2 h0₁ ht₁ hc₁)
      (redLength_prefix_le_of_ancient_action_eq_lCost F hF alpha₂ ha₂ p q₂ hs.1 hs.2 h0₂ ht₂ hc₂)
    · exact fun z => scalar_le_three_mul_redLength_div_of_ancient F hF p z hs.1
    · let _ : NeZero (Module.finrank ℝ E) := by
        obtain ⟨t, ht, z, hz⟩ := hF.notFlat
        exact ⟨Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
          (F.S.base.metric t) z (by norm_num : 0 < 4) _ hz⟩
      exact fun x y => sqrt_redLength_sub_le_distance_of_continuous_and_minimizers F hF p x y hs.1
        (continuous_redLength_of_ancient F hF p hs.1)
        (fun z => exists_lRegularized_minimizer_of_ancient F hF p z hs.1)


theorem ancientKappa_reducedCost_two_point_between
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q₁ q₂ : F.M) {tau : ℝ} (htau : 0 < tau) :
    (1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) *
        ((riemannianEDistOf (F.S.base.metric (-tau)) q₁ q₂).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p q₁ tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q₂ tau / (2 * Real.sqrt tau) := by
  have hdim : 2 ≤ Module.finrank ℝ E := by
    by_contra hdim
    have hsmall : Module.finrank ℝ E ≤ 1 := by omega
    obtain ⟨t, _, x, hx⟩ := hF.notFlat
    apply hx
    change Tensor0SBundle.normSq0S (F.S.base.metric t) x 4
      (metricRm04At (F.S.base.metric t) x) = 0
    rw [metricRm04At_eq_zero_of_finrank_le_one _ hsmall]
    exact ((Tensor0SBundle.tensor0SMetricData (F.S.base.metric t) x 4).inner_self_eq_zero_iff
      0).2 rfl
  let _ : ConnectedSpace F.M := hF.connected
  let L₁ := redLength F.S 0 p q₁ tau
  let L₂ := redLength F.S 0 p q₂ tau
  have hL₁ : 0 ≤ L₁ := ancient_reduced_length_nonneg F hF p q₁ htau
  have hL₂ : 0 ≤ L₂ := ancient_reduced_length_nonneg F hF p q₂ htau
  obtain ⟨gamma₁, gamma₂, h0₁, h0₂, ht₁, ht₂, hcont, hsmooth, hspeed₁, hspeed₂, hRic⟩ :=
    exists_reduced_minimizing_curves_with_endpoint_controls F hF p q₁ q₂ htau
  let d := fun s : ℝ => (riemannianEDistOf (F.S.base.metric (-s)) (gamma₁ s) (gamma₂ s)).toReal
  have hac : ∀ c ∈ Ioc (0 : ℝ) tau, AbsolutelyContinuousOnInterval d c tau := by
    intro c hc
    exact KappaSolutions.IsAncientKappaSolution.absolutelyContinuousOnInterval_moving_distance
      F hF hc.1 hc.2 gamma₁ gamma₂
      (fun s hs => (hsmooth s ⟨hc.1.trans_le hs.1, hs.2⟩).1.contMDiffWithinAt)
      (fun s hs => (hsmooth s ⟨hc.1.trans_le hs.1, hs.2⟩).2.contMDiffWithinAt)
  have hzero : d 0 = 0 := by simp [d, h0₁, h0₂, riemannianEDistOf_self]
  have hnonneg : 0 ≤ d tau := ENNReal.toReal_nonneg
  have hdini : ∀ t ∈ Ioo (0 : ℝ) tau, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      slope d t s ≤ (2 * ((Module.finrank ℝ E : ℝ) + 1)) * t ^ (-(1 / 2) : ℝ) +
        (2 * ((Module.finrank ℝ E : ℝ) + 1) + Real.sqrt 3) * (Real.sqrt L₁ + Real.sqrt L₂) *
          tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) + ε := by
    intro t ht
    let B := 1 + tau ^ ((1 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) *
      (Real.sqrt L₁ + Real.sqrt L₂)
    have hB : 0 < B := by
      dsimp only [B]
      have hp₁ := Real.rpow_nonneg htau.le ((1 / 4) : ℝ)
      have hp₂ := Real.rpow_nonneg ht.1.le (-(1 / 4) : ℝ)
      positivity
    have htreg : (0 : ℝ) - t ∈ ancientTimeInterval.regular := by
      simpa only [ancientTimeInterval_regular, mem_Iio, zero_sub] using neg_neg_of_pos ht.1
    have hcomplete : RiemannianMetricComplete (F.S.base.metric (0 - t)) :=
      ⟨hF.complete (0 - t) (ancientTimeInterval.regular_subset htreg)⟩
    have hh := upperRightDiniLE_moving_distance_of_endpoint_ricci_bounds_of_two_le_finrank
      F.S F.isSolution hdim
      ht.1 hB htreg hcomplete gamma₁ gamma₂ (hsmooth t ⟨ht.1, ht.2.le⟩).1
      (hsmooth t ⟨ht.1, ht.2.le⟩).2 (by simpa only [zero_sub] using hspeed₁ t ⟨ht.1, ht.2.le⟩)
      (by simpa only [zero_sub] using hspeed₂ t ⟨ht.1, ht.2.le⟩)
      (by simpa only [zero_sub, B, L₁, L₂] using hRic t ⟨ht.1, ht.2.le⟩)
    have hrpow : t ^ (-(1 / 4) : ℝ) / Real.sqrt t = t ^ (-(3 / 4) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ht.1]
      norm_num
    have hinv : 1 / Real.sqrt t = t ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg ht.1.le]
    have hcoef : 2 * ((Module.finrank ℝ E : ℝ) + 1) * B / Real.sqrt t +
        Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * Real.sqrt L₁ +
        Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * Real.sqrt L₂ =
        (2 * ((Module.finrank ℝ E : ℝ) + 1)) * t ^ (-(1 / 2) : ℝ) +
          (2 * ((Module.finrank ℝ E : ℝ) + 1) + Real.sqrt 3) *
          (Real.sqrt L₁ + Real.sqrt L₂) * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) := by
      dsimp only [B]
      calc
        _ = 2 * ((Module.finrank ℝ E : ℝ) + 1) * (1 / Real.sqrt t) +
            2 * ((Module.finrank ℝ E : ℝ) + 1) * tau ^ ((1 / 4) : ℝ) *
            (Real.sqrt L₁ + Real.sqrt L₂) * (t ^ (-(1 / 4) : ℝ) / Real.sqrt t) +
            Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * Real.sqrt L₁ +
            Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * Real.sqrt L₂ := by ring
        _ = _ := by rw [hrpow, hinv]; ring
    simpa only [UpperRightDiniLE, zero_sub, hcoef, L₁, L₂, d] using hh
  have ha : Real.sqrt 3 ≤ (Module.finrank ℝ E : ℝ) + 1 := by
    have hn : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hh := two_point_coercivity_of_upper_dini_sum_bound_interval_scaled ha htau hL₁ hL₂
    hcont hac hzero hnonneg hdini
  dsimp only [d, L₁, L₂, redLength] at hh
  rw [ht₁, ht₂] at hh
  linarith

theorem ancientKappa_reducedCost_two_point
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    (1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) *
        ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) := by
  exact ancientKappa_reducedCost_two_point_between F hF p p q htau

theorem ancientKappaThree_reducedCost_two_point_between
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q₁ q₂ : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.base.metric (-tau)) q₁ q₂).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p q₁ tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q₂ tau / (2 * Real.sqrt tau) := by
  simpa only [hdim, Nat.cast_ofNat, collapsedVolumeChi] using
    ancientKappa_reducedCost_two_point_between F hF p q₁ q₂ htau

theorem ancientKappaThree_reducedCost_two_point
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.base.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) := by
  exact ancientKappaThree_reducedCost_two_point_between F hF hdim p p q htau

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

alias ancient_reducedCost_two_point_between := ancientKappa_reducedCost_two_point_between
alias ancient_reducedCost_two_point := ancientKappa_reducedCost_two_point

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedCostTwoPoint.lean ======
