-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/SqrtIntegrability.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/TimeIntegrability.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Regularity.Norm
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/SqrtIntegrability.lean ======
section


noncomputable section

open Set MeasureTheory Filter

namespace DifferentialGeometry.Analysis

private theorem sqrt_le_sqrt_mul_rpow {u t A : ℝ} (ht : 0 < t)
    (hbound : t * u ≤ A) :
    Real.sqrt u ≤ Real.sqrt A * t ^ (-(1 / 2 : ℝ)) := by
  calc
    Real.sqrt u ≤ Real.sqrt (A / t) :=
      Real.sqrt_le_sqrt ((le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hbound))
    _ = Real.sqrt A * t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div' A ht.le, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
        div_eq_mul_inv]

private theorem intervalIntegrable_sub_rpow (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t - a) ^ (-(1 / 2 : ℝ))) volume a b := by
  simpa only [zero_add, sub_add_cancel] using
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a)
      (by norm_num : -1 < -(1 / 2 : ℝ))).comp_sub_right a

theorem intervalIntegrable_sqrt_of_sub_mul_le {f : ℝ → ℝ} {a b A : ℝ}
    (hab : a ≤ b)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioc a b), (t - a) * f t ≤ A) :
    IntervalIntegrable (fun t => Real.sqrt (f t)) volume a b := by
  apply ((intervalIntegrable_sub_rpow a b).const_mul (Real.sqrt A)).mono_fun'
  · rw [uIoc_of_le hab]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hf
  · rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hbound] with t ht hb
    have hpos : 0 < t - a := sub_pos.mpr ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_le_sqrt_mul_rpow hpos hb

theorem integral_sqrt_le_of_sub_mul_le {f : ℝ → ℝ} {a b A : ℝ}
    (hab : a ≤ b)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioc a b), (t - a) * f t ≤ A) :
    (∫ t in a..b, Real.sqrt (f t)) ≤ 2 * Real.sqrt A * Real.sqrt (b - a) := by
  have hi := intervalIntegrable_sqrt_of_sub_mul_le hab hf hbound
  have hg := (intervalIntegrable_sub_rpow a b).const_mul (Real.sqrt A)
  have hle : (∫ t in a..b, Real.sqrt (f t)) ≤
      ∫ t in a..b, Real.sqrt A * (t - a) ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    apply integral_mono_ae hi.1 hg.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hbound] with t ht hb
    exact sqrt_le_sqrt_mul_rpow (sub_pos.mpr ht.1) hb
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (f := fun t : ℝ => t ^ (-(1 / 2 : ℝ))) a,
    sub_self, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))] at hle
  norm_num only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero] at hle
  rw [← Real.sqrt_eq_rpow] at hle
  exact hle.trans_eq (by ring)


end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/SqrtIntegrability.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/TimeIntegrability.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set MeasureTheory Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem continuousOn_nablaKRm04NormSqIntrinsic_regular
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {J : Set ℝ} (hregular : J ⊆ D.regular) (k : ℕ) (x : M) :
    ContinuousOn (fun t => nablaKRm04NormSqIntrinsic S k t x) J := by
  intro t ht
  obtain ⟨a, b, hab, hsub⟩ := D.exists_Icc_regular (hregular ht)
  let Dco := RealTimeInterval.closedOpen a b (hab.1.trans hab.2)
  let Sco : SolutionOn (I := I) (M := M) Dco := S.timeRestrict Dco
  have hSco : IsSolutionOn Sco := by
    apply isSolutionOn_timeRestrict hS
    · exact fun q hq => D.regular_subset (hsub ⟨hq.1, hq.2.le⟩)
    · exact fun q hq => hsub ⟨hq.1.le, hq.2.le⟩
  have hfun : (fun q : ℝ × M => nablaKRm04NormSqIntrinsic S k q.1 q.2) =
      (fun q : ℝ × M => nablaKRm04NormSqIntrinsic Sco k q.1 q.2) := by
    funext q
    unfold nablaKRm04NormSqIntrinsic
    rw [nablaKRm04Field_eq_of_metric_eq
      (S₁ := S) (S₂ := Sco) (t₁ := q.1) (t₂ := q.1) rfl k]
    rfl
  have hc : ContinuousAt (fun q : ℝ × M => nablaKRm04NormSqIntrinsic S k q.1 q.2)
      (t, x) := by
    rw [hfun]
    exact (towerNorm_joint hSco k).continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hab, mem_univ _⟩)
  have htx : ContinuousAt (fun s : ℝ => (s, x)) t :=
    continuousAt_id.prodMk continuousAt_const
  have htime : ContinuousAt (fun s : ℝ => nablaKRm04NormSqIntrinsic S k s x) t :=
    hc.comp (x := t) (f := fun s : ℝ => (s, x)) htx
  exact htime.continuousWithinAt

theorem intervalIntegrable_sqrt_nablaKRm04NormSqIntrinsic_of_sub_mul_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b A : ℝ} (hab : a ≤ b)
    (hregular : Ioc a b ⊆ D.regular) (k : ℕ) (x : M)
    (hbound : ∀ t ∈ Ioc a b, (t - a) * nablaKRm04NormSqIntrinsic S k t x ≤ A) :
    IntervalIntegrable (fun t => Real.sqrt (nablaKRm04NormSqIntrinsic S k t x))
      volume a b := by
  have hf := continuousOn_nablaKRm04NormSqIntrinsic_regular S hS hregular k x
  exact Analysis.intervalIntegrable_sqrt_of_sub_mul_le hab
    (hf.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc hbound)

theorem integral_sqrt_nablaKRm04NormSqIntrinsic_le_of_sub_mul_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b A : ℝ} (hab : a ≤ b)
    (hregular : Ioc a b ⊆ D.regular) (k : ℕ) (x : M)
    (hbound : ∀ t ∈ Ioc a b, (t - a) * nablaKRm04NormSqIntrinsic S k t x ≤ A) :
    (∫ t in a..b, Real.sqrt (nablaKRm04NormSqIntrinsic S k t x)) ≤
      2 * Real.sqrt A * Real.sqrt (b - a) := by
  have hf := continuousOn_nablaKRm04NormSqIntrinsic_regular S hS hregular k x
  exact Analysis.integral_sqrt_le_of_sub_mul_le hab
    (hf.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc hbound)

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/TimeIntegrability.lean ======
