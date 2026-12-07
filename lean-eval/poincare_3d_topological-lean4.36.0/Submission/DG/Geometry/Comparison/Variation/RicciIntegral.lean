-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Approximation/Tent.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Approximation/Trapezoid.lean, DifferentialGeometry/Geometry/Comparison/Variation/RicciIntegral.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Submission.DG.Geometry.Comparison.BonnetMyers.LengthBound
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.Basic
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.IndexForm
import Submission.DG.Geometry.Comparison.Variation.SecondVariation.Minimizer
import Submission.DG.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import Submission.DG.Geometry.Metric.Completeness
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Approximation.Density
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Regularity.C1Representative
import Submission.DG.Analysis.Parabolic.TimeSobolev.Quadratic.StrongConvergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Approximation/Tent.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace Real X]
  [CompleteSpace X]

private def tentSlope (T c : Real) (z : X) : Real → X :=
  Set.piecewise (Iic c) (fun _ ↦ c⁻¹ • z)
    (fun _ ↦ -(T - c)⁻¹ • z)

omit [CompleteSpace X] in
private theorem tentSlope_mem (T c : Real) (z : X) :
    MemLp (tentSlope T c z) 2 (timeMeasure T) := by
  exact MemLp.piecewise measurableSet_Iic.nullMeasurableSet (memLp_const _)
    (memLp_const _)

namespace timeH1

noncomputable def tent (T c : Real) (z : X) : timeH1 X T :=
  mk 0 ((tentSlope_mem T c z).toLp (tentSlope T c z))

omit [CompleteSpace X] in
theorem tent_deriv (T c : Real) (z : X) :
    (tent T c z).deriv =ᵐ[timeMeasure T] tentSlope T c z := by
  exact (tentSlope_mem T c z).coeFn_toLp

omit [CompleteSpace X] in
@[simp] theorem tent_initial (T c : Real) (z : X) :
    (tent T c z).initial = 0 := rfl

omit [CompleteSpace X] in
theorem tent_deriv_left {T c : Real} (z : X) (hcT : c < T) :
    (tent T c z).deriv =ᵐ[volume.restrict (Ioo (0 : Real) c)]
      fun _ ↦ c⁻¹ • z := by
  have hsub : Ioo (0 : Real) c ⊆ Icc (0 : Real) T := by
    intro t ht
    exact ⟨ht.1.le, ht.2.le.trans hcT.le⟩
  have hle : volume.restrict (Ioo (0 : Real) c) ≤ timeMeasure T := by
    unfold timeMeasure
    exact Measure.restrict_mono hsub le_rfl
  have h := (tent_deriv T c z).filter_mono (ae_mono hle)
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htc
  rw [ht]
  exact (Iic c).piecewise_eq_of_mem _ _
    (show t ∈ Iic c from htc.2.le)

omit [CompleteSpace X] in
theorem tent_deriv_right {T c : Real} (z : X) (hc : 0 < c) :
    (tent T c z).deriv =ᵐ[volume.restrict (Ioo c T)]
      fun _ ↦ -(T - c)⁻¹ • z := by
  have hsub : Ioo c T ⊆ Icc (0 : Real) T := by
    intro t ht
    exact ⟨hc.le.trans ht.1.le, ht.2.le⟩
  have hle : volume.restrict (Ioo c T) ≤ timeMeasure T := by
    unfold timeMeasure
    exact Measure.restrict_mono hsub le_rfl
  have h := (tent_deriv T c z).filter_mono (ae_mono hle)
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htc
  rw [ht]
  exact (Iic c).piecewise_eq_of_notMem _ _
    (show t ∉ Iic c from not_le.mpr htc.1)

theorem tent_toFun_left {T c t : Real} (z : X) (hcT : c < T)
    (ht : t ∈ Icc (0 : Real) c) :
    (tent T c z).toFun t = (t / c) • z := by
  have hsub : uIoc (0 : Real) t ⊆ Icc (0 : Real) T := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    exact ⟨hs.1.le, (hs.2.trans ht.2).trans hcT.le⟩
  have hle : volume.restrict (uIoc (0 : Real) t) ≤ timeMeasure T := by
    unfold timeMeasure
    exact Measure.restrict_mono hsub le_rfl
  have hder := (tent_deriv T c z).filter_mono (ae_mono hle)
  have hint : (∫ s in (0 : Real)..t, (tent T c z).deriv s) =
      ∫ _ in (0 : Real)..t, c⁻¹ • z := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hder, ae_restrict_mem measurableSet_uIoc] with s hs hst
    rw [hs]
    have hsc : s ≤ c := by
      rw [uIoc_of_le ht.1] at hst
      exact hst.2.trans ht.2
    exact (Iic c).piecewise_eq_of_mem _ _
      (show s ∈ Iic c from hsc)
  rw [toFun_apply, tent_initial, hint, intervalIntegral.integral_const,
    zero_add, sub_zero, smul_smul, div_eq_mul_inv]

theorem tent_node {T c : Real} (z : X) (hc : 0 < c) (hcT : c < T) :
    (tent T c z).toFun c = z := by
  rw [tent_toFun_left z hcT ⟨hc.le, le_rfl⟩, div_self hc.ne', one_smul]

theorem tent_toFun_right {T c t : Real} (z : X) (hc : 0 < c) (hcT : c < T)
    (ht : t ∈ Icc c T) :
    (tent T c z).toFun t = ((T - t) / (T - c)) • z := by
  have hc_mem : c ∈ Icc (0 : Real) T := ⟨hc.le, hcT.le⟩
  have ht_mem : t ∈ Icc (0 : Real) T := ⟨hc.le.trans ht.1, ht.2⟩
  have hsub : uIoc c t ⊆ Icc (0 : Real) T := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    exact ⟨hc.le.trans hs.1.le, hs.2.trans ht.2⟩
  have hle : volume.restrict (uIoc c t) ≤ timeMeasure T := by
    unfold timeMeasure
    exact Measure.restrict_mono hsub le_rfl
  have hder := (tent_deriv T c z).filter_mono (ae_mono hle)
  have hint : (∫ s in c..t, (tent T c z).deriv s) =
      ∫ _ in c..t, -(T - c)⁻¹ • z := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hder, ae_restrict_mem measurableSet_uIoc] with s hs hst
    rw [hs]
    have hcs : c < s := by
      rw [uIoc_of_le ht.1] at hst
      exact hst.1
    exact (Iic c).piecewise_eq_of_notMem _ _
      (show s ∉ Iic c from not_le.mpr hcs)
  have hdiff := (tent T c z).toFun_sub_toFun hc_mem ht_mem
  rw [tent_node z hc hcT, hint, intervalIntegral.integral_const] at hdiff
  have hut : (tent T c z).toFun t =
      z + (t - c) • (-(T - c)⁻¹ • z) :=
    sub_eq_iff_eq_add'.mp hdiff
  rw [hut, smul_smul]
  have hcoef : 1 + (t - c) * (-(T - c)⁻¹) =
      (T - t) / (T - c) := by
    have hTc : T - c ≠ 0 := sub_ne_zero.mpr hcT.ne'
    field_simp [hTc]
    ring
  calc
    z + ((t - c) * (-(T - c)⁻¹)) • z =
        (1 + (t - c) * (-(T - c)⁻¹)) • z := by
      rw [add_smul, one_smul]
    _ = ((T - t) / (T - c)) • z := by rw [hcoef]

theorem tent_end {T c : Real} (z : X) (hc : 0 < c) (hcT : c < T) :
    (tent T c z).toFun T = 0 := by
  rw [tent_toFun_right z hc hcT ⟨hcT.le, le_rfl⟩, sub_self, zero_div,
    zero_smul]

end timeH1

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Approximation/Tent.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Approximation/Trapezoid.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

noncomputable def trapezoid (L r : ℝ) : timeH1 ℝ L :=
  ((L - r) / L) • (tent L r (1 : ℝ) + tent L (L - r) (1 : ℝ))

theorem trapezoid_toFun_left {L r t : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L)
    (ht : t ∈ Icc (0 : ℝ) r) :
    (trapezoid L r).toFun t = t / r := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  have htL : t ∈ Icc (0 : ℝ) L := ⟨ht.1, ht.2.trans hrL.le⟩
  have htLr : t ∈ Icc (0 : ℝ) (L - r) := ⟨ht.1, ht.2.trans hrLr⟩
  rw [trapezoid, toFun_smul _ _ htL, toFun_add _ _ htL,
    tent_toFun_left (1 : ℝ) hrL ht,
    tent_toFun_left (1 : ℝ) hLrL htLr]
  simp only [smul_eq_mul, mul_one]
  field_simp [hLpos.ne', hr.ne', sub_ne_zero.mpr hrL.ne']
  ring

theorem trapezoid_toFun_mid {L r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Icc r (L - r)) :
    (trapezoid L r).toFun t = 1 := by
  have hL : 2 * r ≤ L := by linarith [ht.1, ht.2]
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hLrpos : 0 < L - r := sub_pos.mpr hrL
  have hLrL : L - r < L := by linarith
  have htL : t ∈ Icc (0 : ℝ) L :=
    ⟨hr.le.trans ht.1, ht.2.trans hLrL.le⟩
  have htrL : t ∈ Icc r L := ⟨ht.1, ht.2.trans hLrL.le⟩
  have htLr : t ∈ Icc (0 : ℝ) (L - r) := ⟨hr.le.trans ht.1, ht.2⟩
  rw [trapezoid, toFun_smul _ _ htL, toFun_add _ _ htL,
    tent_toFun_right (1 : ℝ) hr hrL htrL,
    tent_toFun_left (1 : ℝ) hLrL htLr]
  simp only [smul_eq_mul, mul_one]
  field_simp [hLpos.ne', hLrpos.ne']
  ring

theorem trapezoid_toFun_right {L r t : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L)
    (ht : t ∈ Icc (L - r) L) :
    (trapezoid L r).toFun t = (L - t) / r := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hLrpos : 0 < L - r := sub_pos.mpr hrL
  have hrLr : r ≤ L - r := by linarith
  have htL : t ∈ Icc (0 : ℝ) L :=
    ⟨hr.le.trans (hrLr.trans ht.1), ht.2⟩
  have htrL : t ∈ Icc r L := ⟨hrLr.trans ht.1, ht.2⟩
  rw [trapezoid, toFun_smul _ _ htL, toFun_add _ _ htL,
    tent_toFun_right (1 : ℝ) hr hrL htrL,
    tent_toFun_right (1 : ℝ) hLrpos (by linarith) ht]
  simp only [smul_eq_mul, mul_one]
  field_simp [hLpos.ne', hr.ne', hLrpos.ne']
  ring

private theorem trapezoid_deriv_left {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    (trapezoid L r).deriv =ᵐ[volume.restrict (Icc (0 : ℝ) r)]
      fun _ => 1 / r := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  have hle : volume.restrict (Icc (0 : ℝ) r) ≤ timeMeasure L := by
    unfold timeMeasure
    exact Measure.restrict_mono (Icc_subset_Icc le_rfl hrL.le) le_rfl
  have hleLr : volume.restrict (Icc (0 : ℝ) r) ≤
      volume.restrict (Icc (0 : ℝ) (L - r)) :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hrLr) le_rfl
  have h₁ := tent_deriv_left (T := L) (c := r) (1 : ℝ) hrL
  have h₂ := tent_deriv_left (T := L) (c := L - r) (1 : ℝ) hLrL
  rw [restrict_Ioo_eq_restrict_Icc] at h₁ h₂
  filter_upwards [
    (Lp.coeFn_smul ((L - r) / L)
      ((tent L r (1 : ℝ)).deriv +
        (tent L (L - r) (1 : ℝ)).deriv)).filter_mono
        (ae_mono hle),
    (Lp.coeFn_add (tent L r (1 : ℝ)).deriv
      (tent L (L - r) (1 : ℝ)).deriv).filter_mono (ae_mono hle),
    h₁, h₂.filter_mono (ae_mono hleLr)] with t hsmul hadd h₁t h₂t
  simp only [trapezoid, deriv_smul, deriv_add]
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, h₁t, h₂t]
  simp only [smul_eq_mul, mul_one]
  field_simp [hLpos.ne', hr.ne', sub_ne_zero.mpr hrL.ne']
  ring

private theorem trapezoid_deriv_mid {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    (trapezoid L r).deriv =ᵐ[volume.restrict (Icc r (L - r))]
      fun _ => 0 := by
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  have hle : volume.restrict (Icc r (L - r)) ≤ timeMeasure L := by
    unfold timeMeasure
    exact Measure.restrict_mono
      (Icc_subset_Icc (by linarith : 0 ≤ r) hLrL.le) le_rfl
  have hleRight : volume.restrict (Icc r (L - r)) ≤
      volume.restrict (Icc r L) :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hLrL.le) le_rfl
  have hleLeft : volume.restrict (Icc r (L - r)) ≤
      volume.restrict (Icc (0 : ℝ) (L - r)) :=
    Measure.restrict_mono (Icc_subset_Icc hr.le le_rfl) le_rfl
  have h₁ := tent_deriv_right (T := L) (c := r) (1 : ℝ) hr
  have h₂ := tent_deriv_left (T := L) (c := L - r) (1 : ℝ) hLrL
  rw [restrict_Ioo_eq_restrict_Icc] at h₁ h₂
  filter_upwards [
    (Lp.coeFn_smul ((L - r) / L)
      ((tent L r (1 : ℝ)).deriv +
        (tent L (L - r) (1 : ℝ)).deriv)).filter_mono
        (ae_mono hle),
    (Lp.coeFn_add (tent L r (1 : ℝ)).deriv
      (tent L (L - r) (1 : ℝ)).deriv).filter_mono (ae_mono hle),
    h₁.filter_mono (ae_mono hleRight), h₂.filter_mono (ae_mono hleLeft)]
      with t hsmul hadd h₁t h₂t
  simp only [trapezoid, deriv_smul, deriv_add]
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, h₁t, h₂t]
  simp only [smul_eq_mul, mul_one]
  ring

private theorem trapezoid_deriv_right {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    (trapezoid L r).deriv =ᵐ[volume.restrict (Icc (L - r) L)]
      fun _ => -(1 / r) := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hLrpos : 0 < L - r := sub_pos.mpr hrL
  have hrLr : r ≤ L - r := by linarith
  have hle : volume.restrict (Icc (L - r) L) ≤ timeMeasure L := by
    unfold timeMeasure
    exact Measure.restrict_mono
      (Icc_subset_Icc (sub_nonneg.mpr hrL.le) le_rfl) le_rfl
  have hleR : volume.restrict (Icc (L - r) L) ≤
      volume.restrict (Icc r L) :=
    Measure.restrict_mono (Icc_subset_Icc hrLr le_rfl) le_rfl
  have h₁ := tent_deriv_right (T := L) (c := r) (1 : ℝ) hr
  have h₂ := tent_deriv_right (T := L) (c := L - r) (1 : ℝ) hLrpos
  rw [restrict_Ioo_eq_restrict_Icc] at h₁ h₂
  filter_upwards [
    (Lp.coeFn_smul ((L - r) / L)
      ((tent L r (1 : ℝ)).deriv +
        (tent L (L - r) (1 : ℝ)).deriv)).filter_mono
        (ae_mono hle),
    (Lp.coeFn_add (tent L r (1 : ℝ)).deriv
      (tent L (L - r) (1 : ℝ)).deriv).filter_mono (ae_mono hle),
    h₁.filter_mono (ae_mono hleR), h₂] with t hsmul hadd h₁t h₂t
  simp only [trapezoid, deriv_smul, deriv_add]
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, h₁t, h₂t]
  simp only [smul_eq_mul, mul_one, sub_sub_cancel]
  field_simp [hLpos.ne', hr.ne', hLrpos.ne']
  ring

theorem norm_deriv_trapezoid_sq {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    ‖(trapezoid L r).deriv‖ ^ 2 = 2 / r := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  let F : ℝ → ℝ := fun t => ‖(trapezoid L r).deriv t‖ ^ 2
  have hfull : IntervalIntegrable F volume (0 : ℝ) L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLpos.le]
    exact (Lp.memLp (trapezoid L r).deriv).integrable_norm_pow (by norm_num)
  have hleftInt : IntervalIntegrable F volume (0 : ℝ) r :=
    hfull.mono_set (by
      rw [uIcc_of_le hr.le, uIcc_of_le hLpos.le]
      exact Icc_subset_Icc le_rfl hrL.le)
  have hmidInt : IntervalIntegrable F volume r (L - r) :=
    hfull.mono_set (by
      rw [uIcc_of_le hrLr, uIcc_of_le hLpos.le]
      exact Icc_subset_Icc hr.le hLrL.le)
  have hrightInt : IntervalIntegrable F volume (L - r) L :=
    hfull.mono_set (by
      rw [uIcc_of_le hLrL.le, uIcc_of_le hLpos.le]
      exact Icc_subset_Icc (sub_nonneg.mpr hrL.le) le_rfl)
  have hzeroMidInt : IntervalIntegrable F volume (0 : ℝ) (L - r) :=
    hfull.mono_set (by
      rw [uIcc_of_le (sub_nonneg.mpr hrL.le), uIcc_of_le hLpos.le]
      exact Icc_subset_Icc le_rfl hLrL.le)
  have hleft : (∫ t in (0 : ℝ)..r, F t) = 1 / r := by
    rw [show (∫ t in (0 : ℝ)..r, F t) = ∫ _t in (0 : ℝ)..r, (1 / r) ^ 2 by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hr.le, restrict_Ioc_eq_restrict_Icc]
      filter_upwards [trapezoid_deriv_left hr hL] with t ht
      dsimp only [F]
      rw [ht, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
    ]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hr.ne']
  have hmid : (∫ t in r..(L - r), F t) = 0 := by
    rw [show (∫ t in r..(L - r), F t) = ∫ _t in r..(L - r), (0 : ℝ) by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hrLr, restrict_Ioc_eq_restrict_Icc]
      filter_upwards [trapezoid_deriv_mid hr hL] with t ht
      dsimp only [F]
      rw [ht, norm_zero]
      norm_num]
    simp only [intervalIntegral.integral_const, smul_zero]
  have hright : (∫ t in (L - r)..L, F t) = 1 / r := by
    rw [show (∫ t in (L - r)..L, F t) =
        ∫ _t in (L - r)..L, (1 / r) ^ 2 by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hLrL.le, restrict_Ioc_eq_restrict_Icc]
      filter_upwards [trapezoid_deriv_right hr hL] with t ht
      dsimp only [F]
      rw [ht, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hr)]
    ]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hr.ne']
    ring
  rw [TimeSobolev.norm_sq_eq_integral, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hLpos.le]
  dsimp only [F] at hleftInt hmidInt hrightInt hzeroMidInt hleft hmid hright ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hzeroMidInt hrightInt,
    ← intervalIntegral.integral_add_adjacent_intervals hleftInt hmidInt,
    hleft, hmid, hright]
  ring

theorem integral_one_sub_trapezoid_sq {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    (∫ t in (0 : ℝ)..L, 1 - (trapezoid L r).toFun t ^ 2) = 4 * r / 3 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  let F : ℝ → ℝ := fun t => 1 - (trapezoid L r).toFun t ^ 2
  have hFcont : ContinuousOn F (Icc (0 : ℝ) L) :=
    continuousOn_const.sub ((trapezoid L r).continuousOn_toFun.pow 2)
  have hleftInt : IntervalIntegrable F volume (0 : ℝ) r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.le]
    exact hFcont.mono (Icc_subset_Icc le_rfl hrL.le)
  have hmidInt : IntervalIntegrable F volume r (L - r) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hrLr]
    exact hFcont.mono (Icc_subset_Icc hr.le hLrL.le)
  have hrightInt : IntervalIntegrable F volume (L - r) L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hLrL.le]
    exact hFcont.mono (Icc_subset_Icc (sub_nonneg.mpr hrL.le) le_rfl)
  have hzeroMidInt : IntervalIntegrable F volume (0 : ℝ) (L - r) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (sub_nonneg.mpr hrL.le)]
    exact hFcont.mono (Icc_subset_Icc le_rfl hLrL.le)
  have hbase : (∫ t in (0 : ℝ)..r, 1 - (t / r) ^ 2) = 2 * r / 3 := by
    have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 r :=
      continuous_const.intervalIntegrable 0 r
    have hsq : IntervalIntegrable (fun t : ℝ => r⁻¹ ^ 2 * t ^ 2) volume 0 r :=
      ((continuous_const.fun_pow 2).mul (continuous_id.fun_pow 2)).intervalIntegrable 0 r
    rw [show (fun t : ℝ => 1 - (t / r) ^ 2) =
        fun t => 1 - r⁻¹ ^ 2 * t ^ 2 by
      funext t
      simp only [div_eq_mul_inv]
      ring]
    rw [intervalIntegral.integral_sub hone hsq,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    norm_num
    field_simp [hr.ne']
    ring
  have hleft : (∫ t in (0 : ℝ)..r, F t) = 2 * r / 3 := by
    rw [show (∫ t in (0 : ℝ)..r, F t) =
        ∫ t in (0 : ℝ)..r, 1 - (t / r) ^ 2 by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun x : ℝ => 1 - x ^ 2)
        (trapezoid_toFun_left hr hL (by simpa only [uIcc_of_le hr.le] using ht))]
    exact hbase
  have hmid : (∫ t in r..(L - r), F t) = 0 := by
    rw [show (∫ t in r..(L - r), F t) = ∫ _t in r..(L - r), (0 : ℝ) by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only [F]
      rw [trapezoid_toFun_mid hr (by simpa only [uIcc_of_le hrLr] using ht)]
      norm_num]
    simp only [intervalIntegral.integral_const, smul_zero]
  have hright : (∫ t in (L - r)..L, F t) = 2 * r / 3 := by
    rw [show (∫ t in (L - r)..L, F t) =
        ∫ t in (L - r)..L, 1 - ((L - t) / r) ^ 2 by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun x : ℝ => 1 - x ^ 2)
        (trapezoid_toFun_right hr hL (by simpa only [uIcc_of_le hLrL.le] using ht))]
    have hreflect := intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ => 1 - (t / r) ^ 2)
      (a := L - r) (b := L) L
    simp only [sub_self, sub_sub_cancel] at hreflect
    exact hreflect.trans hbase
  dsimp only [F] at hleftInt hmidInt hrightInt hzeroMidInt ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hzeroMidInt hrightInt,
    ← intervalIntegral.integral_add_adjacent_intervals hleftInt hmidInt,
    hleft, hmid, hright]
  ring


end DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Approximation/Trapezoid.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/RicciIntegral.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set intervalIntegral
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem weight_integrable
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    {L : Real} (hL : 0 < L)
    (hgamma : ContMDiffOn 𝓘(Real, Real) I 1 gamma (Icc 0 L))
    (e : Fin (Module.finrank Real E - 1) → SectionAlongCurve I M gamma)
    (heDiff : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I) gamma (e i).toFun t) t)
    (hpar : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      covDerivAlong (I := I) g gamma (e i).toFun t = 0)
    (c : Real → Real) (hc : ContDiff Real ∞ c) :
    ∀ i, IntervalIntegrable
      (fun t ↦ indexFormIntegrand (I := I) g gamma
        (SectionAlongCurve.smulFun c (e i)).toFun
        (SectionAlongCurve.smulFun c (e i)).toFun t) volume 0 L := by
  intro i
  have hL0 : (0 : Real) ≤ L := hL.le
  have hc' : Continuous (deriv c) := hc.continuous_deriv (by simp)
  have heTotal : ContinuousOn
      (fun t : Real ↦
        (TotalSpace.mk' E (gamma t) ((e i).toFun t) : TangentBundle I M))
      (Icc 0 L) :=
    sectionAlongCurve_continuousOn_totalSpace_of_contMDiffOn
      (I := I) gamma (e i).toFun hgamma (fun t ht ↦ heDiff i t ht)
  have hA : ContinuousOn
      (fun t : Real ↦ g.inner (gamma t) ((e i).toFun t) ((e i).toFun t))
      (Icc 0 L) :=
    continuousOn_g_inner_along_curve (I := I) (M := M) g heTotal heTotal
  have hUnique : UniqueMDiffOn 𝓘(Real, Real) (Icc (0 : Real) L) := by
    intro t ht
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact (uniqueDiffOn_Icc hL) t ht
  have hTan := hgamma.continuousOn_tangentMapWithin (le_refl 1) hUnique
  have hLift : Continuous
      (fun t : Real ↦ (⟨t, (1 : Real)⟩ : TangentBundle 𝓘(Real, Real) Real)) := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(Real, Real)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hMaps : MapsTo
      (fun t : Real ↦ (⟨t, (1 : Real)⟩ : TangentBundle 𝓘(Real, Real) Real))
      (Icc (0 : Real) L) (TotalSpace.proj ⁻¹' Icc (0 : Real) L) := by
    intro t ht
    simpa using ht
  have hVel : ContinuousOn
      (fun t : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (gamma t)
          (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1) :
            TangentBundle I M)) (Icc (0 : Real) L) := by
    exact (hTan.comp hLift.continuousOn hMaps).congr (fun _ _ ↦ rfl)
  have hRiem : ContinuousOn
      (fun t : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (gamma t)
          (riemannOp (LeviCivita (I := I) g) (gamma t) ((e i).toFun t)
            (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1)
            (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1))))
      (Icc 0 L) :=
    riemannOp_along_curve_continuousOn (I := I) g hgamma.continuousOn
      heTotal hVel hVel
  have hB : ContinuousOn
      (fun t : Real ↦ g.inner (gamma t)
        (riemannOp (LeviCivita (I := I) g) (gamma t) ((e i).toFun t)
          (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1)
          (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1))
        ((e i).toFun t)) (Icc 0 L) :=
    continuousOn_g_inner_along_curve (I := I) (M := M) g hRiem heTotal
  have hInt : IntervalIntegrable
      (fun t : Real ↦
        (deriv c t * deriv c t) *
            g.inner (gamma t) ((e i).toFun t) ((e i).toFun t) -
          (c t * c t) * g.inner (gamma t)
            (riemannOp (LeviCivita (I := I) g) (gamma t) ((e i).toFun t)
              (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1)
              (mfderivWithin 𝓘(Real, Real) I gamma (Icc (0 : Real) L) t 1))
            ((e i).toFun t)) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL0]
    exact ((hc'.mul hc').continuousOn.mul hA).sub
      ((hc.continuous.mul hc.continuous).continuousOn.mul hB)
  refine hInt.congr_ae ?_
  have hmem : ∀ᵐ t ∂(volume.restrict (uIoc (0 : Real) L)), t ∈ Ioo (0 : Real) L := by
    rw [uIoc_of_le hL0, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem] with t ht
  have ht' : t ∈ Icc (0 : Real) L := ⟨ht.1.le, ht.2.le⟩
  have hnhds : Icc (0 : Real) L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  rw [mfderivWithin_of_mem_nhds hnhds]
  have hnabla : covDerivAlong (I := I) g gamma
      (SectionAlongCurve.smulFun c (e i)).toFun t =
      deriv c t • (e i).toFun t := by
    have hkey := covDerivAlong_smulFun (I := I) g gamma c (e i).toFun t
      (hc.differentiable (by simp) t) (heDiff i t ht')
    rwa [hpar i t ht', smul_zero, add_zero] at hkey
  unfold indexFormIntegrand
  simp only [SectionAlongCurve.smulFun_toFun]
  rw [hnabla]
  let B : E →L[Real] E →L[Real] Real := g.inner (gamma t)
  let R : E →L[Real] E →L[Real] E →L[Real] E := riemannOp (LeviCivita (I := I) g) (gamma t)
  let w : E := (e i).toFun t
  let v : E := mfderiv 𝓘(Real, Real) I gamma t 1
  change (deriv c t * deriv c t) * B w w - (c t * c t) * B (R w v v) w =
    B (deriv c t • w) (deriv c t • w) - B (R (c t • w) v v) (c t • w)
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem sum_index_weight
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    {L : Real} (uPrime : Real → E)
    (huPrime : ∀ t ∈ Icc (0 : Real) L,
      (mfderiv 𝓘(Real, Real) I gamma t 1 : E) = uPrime t)
    (hunit : ∀ t ∈ Icc (0 : Real) L,
      g.inner (gamma t) (uPrime t) (uPrime t) = 1)
    (e : Fin (Module.finrank Real E - 1) → SectionAlongCurve I M gamma)
    (heDiff : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I) gamma (e i).toFun t) t)
    (hpar : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      covDerivAlong (I := I) g gamma (e i).toFun t = 0)
    (hON : ∀ t ∈ Icc (0 : Real) L, ∀ i j,
      g.inner (gamma t) ((e i).toFun t) ((e j).toFun t) =
        if i = j then 1 else 0)
    (hperp : ∀ t ∈ Icc (0 : Real) L, ∀ i,
      g.inner (gamma t) ((e i).toFun t) (uPrime t) = 0)
    (c : Real → Real) (hc : ContDiff Real ∞ c) :
    ∀ t ∈ Icc (0 : Real) L,
      (∑ i : Fin (Module.finrank Real E - 1),
        indexFormIntegrand (I := I) g gamma
          (SectionAlongCurve.smulFun c (e i)).toFun
          (SectionAlongCurve.smulFun c (e i)).toFun t) =
      (Module.finrank Real E - 1 : Real) * deriv c t ^ 2 -
        c t ^ 2 * ricciTensor (I := I) g (gamma t) (uPrime t) (uPrime t) := by
  classical
  intro t ht
  let _ : NeZero (Module.finrank Real E) := ⟨by
    intro hdim
    let _ : Subsingleton E := (Module.finrank_zero_iff (R := Real)).mp hdim
    have hv : uPrime t = 0 := Subsingleton.elim _ _
    have hu := hunit t ht
    rw [hv] at hu
    have hz : g.inner (gamma t) (0 : TangentSpace I (gamma t)) 0 = 0 := by
      simp only [map_zero]
    exact zero_ne_one (hz.symm.trans hu)⟩
  have hnabla (i : Fin (Module.finrank Real E - 1)) :
      covDerivAlong (I := I) g gamma
          (SectionAlongCurve.smulFun c (e i)).toFun t =
        deriv c t • (e i).toFun t := by
    have hkey := covDerivAlong_smulFun (I := I) g gamma c (e i).toFun t
      (hc.differentiable (by simp) t) (heDiff i t ht)
    rwa [hpar i t ht, smul_zero, add_zero] at hkey
  have hone (i : Fin (Module.finrank Real E - 1)) :
      g.inner (gamma t) ((e i).toFun t) ((e i).toFun t) = 1 := by
    simpa using hON t ht i i
  have hi (i : Fin (Module.finrank Real E - 1)) :
      indexFormIntegrand (I := I) g gamma
          (SectionAlongCurve.smulFun c (e i)).toFun
          (SectionAlongCurve.smulFun c (e i)).toFun t =
        deriv c t ^ 2 - c t ^ 2 *
          g.inner (gamma t)
            (riemannOp (LeviCivita (I := I) g) (gamma t)
              ((e i).toFun t) (uPrime t) (uPrime t)) ((e i).toFun t) := by
    unfold indexFormIntegrand
    simp only [SectionAlongCurve.smulFun_toFun]
    have hvel : mfderiv 𝓘(Real, Real) I gamma t (1 : Real) = uPrime t :=
      huPrime t ht
    rw [hnabla i]
    rw [hvel]
    let B : E →L[Real] E →L[Real] Real := g.inner (gamma t)
    let R : E →L[Real] E →L[Real] E →L[Real] E := riemannOp (LeviCivita (I := I) g) (gamma t)
    let w : E := (e i).toFun t
    let v : E := uPrime t
    change B (deriv c t • w) (deriv c t • w) - B (R (c t • w) v v) (c t • w) =
      deriv c t ^ 2 - c t ^ 2 * B (R w v v) w
    have hw : B w w = 1 := hone i
    simp only [map_smul, smul_apply, smul_eq_mul, hw]
    ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hi i), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have htrace :
      (∑ i : Fin (Module.finrank Real E - 1),
        g.inner (gamma t)
          (riemannOp (LeviCivita (I := I) g) (gamma t)
            ((e i).toFun t) (uPrime t) (uPrime t)) ((e i).toFun t)) =
        ricciTensor (I := I) g (gamma t) (uPrime t) (uPrime t) :=
    ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame
      (I := I) g (gamma t) (uPrime t) (hunit t ht)
      (fun i ↦ (e i).toFun t) (hON t ht) (hperp t ht)
  rw [htrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : 1 ≤ Module.finrank Real E := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [Nat.cast_sub hn, Nat.cast_one]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smooth_index_nonneg
    (g : SmoothRiemannianMetric I M)
    (gamma : Real → M) {L : Real} (hL : 0 < L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Icc 0 L))
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      arcLength (I := I) g gamma 0 L ≤ arcLength (I := I) g eta 0 L)
    (hunit : ∀ t ∈ Icc (0 : Real) L,
      g.inner (gamma t) (mfderiv 𝓘(Real, Real) I gamma t 1)
        (mfderiv 𝓘(Real, Real) I gamma t 1) = 1)
    (e : Fin (Module.finrank Real E - 1) → SectionAlongCurve I M gamma)
    (heDiff : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I) gamma (e i).toFun t) t)
    (hpar : ∀ i, ∀ t ∈ Icc (0 : Real) L,
      covDerivAlong (I := I) g gamma (e i).toFun t = 0)
    (hON : ∀ t ∈ Icc (0 : Real) L, ∀ i j,
      g.inner (gamma t) ((e i).toFun t) ((e j).toFun t) =
        if i = j then 1 else 0)
    (hperp : ∀ t ∈ Icc (0 : Real) L, ∀ i,
      g.inner (gamma t) ((e i).toFun t)
        (mfderiv 𝓘(Real, Real) I gamma t 1) = 0)
    (heBundle : ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun t : Real ↦ TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (gamma t) ((e i).toFun t)))
    (c : Real → Real) (hc : ContDiff Real ∞ c)
    (hc0 : c 0 = 0) (hcL : c L = 0) :
    0 ≤ ∫ t in (0 : Real)..L,
      (Module.finrank Real E - 1 : Real) * deriv c t ^ 2 -
        c t ^ 2 * ricciTensor (I := I) g (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t 1)
          (mfderiv 𝓘(Real, Real) I gamma t 1) := by
  classical
  have hInt := weight_integrable (I := I) g gamma hL
    (hgamma.contMDiffOn.of_le (by simp))
    e heDiff hpar c hc
  have hEach : ∀ i : Fin (Module.finrank Real E - 1),
      0 ≤ indexForm (I := I) g gamma 0 L
        (SectionAlongCurve.smulFun c (e i)).toFun
        (SectionAlongCurve.smulFun c (e i)).toFun := by
    intro i
    have hcM : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real) ∞ c := by
      rwa [contMDiff_iff_contDiff]
    have hVBundle := contMDiff_smul_bundleField_perp (I := I)
      hgamma hcM (heBundle i)
    have hVperp : ∀ t ∈ Icc (0 : Real) L,
        g.inner (gamma t) ((SectionAlongCurve.smulFun c (e i)).toFun t)
          (mfderiv 𝓘(Real, Real) I gamma t 1) = 0 := by
      intro t ht
      rw [SectionAlongCurve.smulFun_toFun]
      have hleft :
          g.inner (gamma t) (c t • (e i).toFun t)
              (mfderiv 𝓘(Real, Real) I gamma t 1) =
            c t * g.inner (gamma t) ((e i).toFun t)
              (mfderiv 𝓘(Real, Real) I gamma t 1) := by
        calc
          g.inner (gamma t) (c t • (e i).toFun t)
              (mfderiv 𝓘(Real, Real) I gamma t 1) =
              (c t • g.inner (gamma t) ((e i).toFun t))
                (mfderiv 𝓘(Real, Real) I gamma t 1) := by
                  exact congrArg (fun L ↦ L (mfderiv 𝓘(Real, Real) I gamma t 1))
                    ((g.inner (gamma t)).map_smul (c t) ((e i).toFun t))
          _ = c t * g.inner (gamma t) ((e i).toFun t)
              (mfderiv 𝓘(Real, Real) I gamma t 1) := by
                rw [smul_apply, smul_eq_mul]
      rw [hleft, hperp t ht i, mul_zero]
    refine indexForm_nonneg_of_minimising_geodesic (I := I)
      g gamma L (SectionAlongCurve.smulFun c (e i)).toFun hL.le
      (hVBundle.of_le (WithTop.coe_le_coe.2 le_top)) hgeo hmin hunit hVperp ?_ ?_
    · simp only [SectionAlongCurve.smulFun_toFun, hc0, zero_smul]
    · simp only [SectionAlongCurve.smulFun_toFun, hcL, zero_smul]
  have hSum : 0 ≤ ∑ i : Fin (Module.finrank Real E - 1),
      indexForm (I := I) g gamma 0 L
        (SectionAlongCurve.smulFun c (e i)).toFun
        (SectionAlongCurve.smulFun c (e i)).toFun :=
    Finset.sum_nonneg (fun i _ ↦ hEach i)
  have hEq : (∑ i : Fin (Module.finrank Real E - 1),
      indexForm (I := I) g gamma 0 L
        (SectionAlongCurve.smulFun c (e i)).toFun
        (SectionAlongCurve.smulFun c (e i)).toFun) =
      ∫ t in (0 : Real)..L,
        (Module.finrank Real E - 1 : Real) * deriv c t ^ 2 -
          c t ^ 2 * ricciTensor (I := I) g (gamma t)
            (mfderiv 𝓘(Real, Real) I gamma t 1)
            (mfderiv 𝓘(Real, Real) I gamma t 1) := by
    rw [show (∑ i : Fin (Module.finrank Real E - 1),
        indexForm (I := I) g gamma 0 L
          (SectionAlongCurve.smulFun c (e i)).toFun
          (SectionAlongCurve.smulFun c (e i)).toFun) =
      ∑ i : Fin (Module.finrank Real E - 1), ∫ t in (0 : Real)..L,
        indexFormIntegrand (I := I) g gamma
          (SectionAlongCurve.smulFun c (e i)).toFun
          (SectionAlongCurve.smulFun c (e i)).toFun t from rfl]
    rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hInt i)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    exact sum_index_weight (I := I) g gamma
      (fun s ↦ (mfderiv 𝓘(Real, Real) I gamma s 1 : E))
      (fun _ _ ↦ rfl) hunit e heDiff hpar hON hperp c hc t ht
  rwa [hEq] at hSum

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem continuous_ricciTensor_mfderiv
    (g : SmoothRiemannianMetric I M) {gamma : Real → M}
    (hgamma : ContMDiff 𝓘(Real, Real) I 1 gamma) :
    Continuous (fun t => ricciTensor (I := I) g (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t 1)
      (mfderiv 𝓘(Real, Real) I gamma t 1)) := by
  have hLift : Continuous
      (fun t : Real => (⟨t, (1 : Real)⟩ : TangentBundle 𝓘(Real, Real) Real)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(Real, Real)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hVel : Continuous
      (fun t : Real => (TotalSpace.mk' E (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t 1) : TangentBundle I M)) :=
    (hgamma.continuous_tangentMap le_rfl).comp hLift
  have hRicSec : Continuous
      (fun t : Real => TotalSpace.mk' (E →L[Real] E →L[Real] Real)
        (E := fun x : M => TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
        (gamma t) (ricciTensor (I := I) g (gamma t))) :=
    (ricciTensor_contMDiff (I := I) g).continuous.comp hgamma.continuous
  have hScalar : Continuous
      (fun t : Real => TotalSpace.mk' Real (E := fun _ : M => Real) (gamma t)
        (ricciTensor (I := I) g (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t 1)
          (mfderiv 𝓘(Real, Real) I gamma t 1))) :=
    Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := Real)
      (b := gamma) hRicSec hVel hVel
  exact (continuous_snd.comp (Trivial.homeomorphProd M Real).continuous).comp hScalar

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem integral_sq_mul_ricciTensor_le
    (g : SmoothRiemannianMetric I M)
    (gamma : Real → M) {L : Real} (hL : 0 ≤ L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Icc 0 L))
    (hunit : ∀ t ∈ Icc (0 : Real) L,
      g.inner (gamma t) (mfderiv 𝓘(Real, Real) I gamma t 1)
        (mfderiv 𝓘(Real, Real) I gamma t 1) = 1)
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      arcLength (I := I) g gamma 0 L ≤ arcLength (I := I) g eta 0 L)
    (q : timeH1 Real L) (hq0 : q.toFun 0 = 0) (hqL : q.toFun L = 0) :
    (∫ t in (0 : Real)..L, q.toFun t ^ 2 * ricciTensor (I := I) g (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t 1)
      (mfderiv 𝓘(Real, Real) I gamma t 1)) ≤
      (Module.finrank Real E - 1 : Real) * ‖q.deriv‖ ^ 2 := by
  classical
  by_cases hLzero : L = 0
  · subst L
    have hqnorm : ‖q.deriv‖ ^ 2 = 0 := by
      rw [norm_sq_eq_integral]
      simp
    simp only [intervalIntegral.integral_same, hqnorm, mul_zero, le_refl]
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hLzero)
  have hL0 : (0 : Real) ≤ L := hLpos.le
  let velocity : Real → E :=
    fun t ↦ (mfderiv 𝓘(Real, Real) I gamma t 1 : E)
  let R : Real → Real := fun t ↦
    ricciTensor (I := I) g (gamma t) (velocity t) (velocity t)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨e, heDiff, hpar, hON, hperp, heBundle⟩ :=
    exists_parallel_perp_frame (I := I) g gamma hgamma hLpos hgeo
      (hunit 0 ⟨le_rfl, hL0⟩)
  obtain ⟨w, f, hf, hwf, hf0, hfL, _hfNear0, _hfNearL, hw, hwD⟩ :=
    exists_smooth_approximation_const_nhds_endpoints hLpos q
  have hSmoothNonneg : ∀ n,
      0 ≤ ∫ t in (0 : Real)..L,
        (Module.finrank Real E - 1 : Real) * deriv (f n) t ^ 2 -
          f n t ^ 2 * R t := by
    intro n
    simpa only [R, velocity] using
      smooth_index_nonneg (I := I) g gamma hLpos hgamma hgeo hmin
        hunit e heDiff hpar hON hperp heBundle (f n) (hf n)
        ((hf0 n).trans hq0) ((hfL n).trans hqL)
  have hR : Continuous R :=
    continuous_ricciTensor_mfderiv g (hgamma.of_le (by simp))
  have hRInt : IntervalIntegrable R volume 0 L := hR.intervalIntegrable 0 L
  let Op : Real → Real →L[Real] Real :=
    fun t ↦ R t • ContinuousLinearMap.id Real Real
  have hOpMeas : AEStronglyMeasurable Op (timeMeasure L) := by
    unfold timeMeasure
    exact (hR.smul continuous_const).aestronglyMeasurable
  obtain ⟨C0, hC0⟩ := isCompact_Icc.bddAbove_image hR.norm.continuousOn
  let C : NNReal := ⟨max C0 0, le_max_right _ _⟩
  have hOpBound : ∀ᵐ t ∂(timeMeasure L), ‖Op t‖ ≤ (C : Real) := by
    have hmem : ∀ᵐ t ∂(timeMeasure L), t ∈ Icc (0 : Real) L :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem] with t ht
    have hle : ‖R t‖ ≤ C0 := hC0 ⟨t, ht, rfl⟩
    dsimp only [Op, C]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact hle.trans (le_max_left _ _)
  have hOpConv : ∀ delta : Real, 0 < delta → ∀ᶠ n : Nat in atTop,
      ∀ᵐ t ∂(timeMeasure L), ‖Op t - Op t‖ ≤ delta := by
    intro delta hdelta
    filter_upwards [] with n
    filter_upwards [] with t
    simp only [sub_self, norm_zero, hdelta.le]
  have hwL2 : Tendsto (fun n ↦ timeH1.toTimeL2 Real L (w n)) atTop
      (𝓝 (timeH1.toTimeL2 Real L q)) :=
    (timeH1.toTimeL2 Real L).continuous.continuousAt.tendsto.comp hw
  have hQuad := timeQuad_strong (fun _ ↦ Op) Op (fun _ ↦ hOpMeas)
    hOpMeas (fun _ ↦ C) C (fun _ ↦ hOpBound) hOpBound hOpConv
    (fun n ↦ timeH1.toTimeL2 Real L (w n))
    (timeH1.toTimeL2 Real L q) hwL2
  have hQuadRep (n : Nat) :
      timeQuad Op hOpMeas C hOpBound (timeH1.toTimeL2 Real L (w n)) =
        ∫ t in (0 : Real)..L, f n t ^ 2 * R t := by
    rw [timeQuad_eq_integral Op hOpMeas C hOpBound hL0]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hL0, restrict_Ioc_eq_restrict_Icc]
    have hcoe : ∀ᵐ t ∂(volume.restrict (Icc (0 : Real) L)),
        timeH1.toTimeL2 Real L (w n) t = (w n).toFun t := by
      simpa only [timeH1.toTimeL2_apply, timeH1.toFunL2, timeMeasure,
        Filter.EventuallyEq] using
        coeFn_ofContinuousOn (w n).continuousOn_toFun
    have hmem : ∀ᵐ t ∂(volume.restrict (Icc (0 : Real) L)),
        t ∈ Icc (0 : Real) L :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hcoe, hmem] with t hwt ht
    rw [hwt, hwf n ht]
    dsimp only [Op]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hQuadLim :
      timeQuad Op hOpMeas C hOpBound (timeH1.toTimeL2 Real L q) =
        ∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t := by
    rw [timeQuad_eq_integral Op hOpMeas C hOpBound hL0]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hL0, restrict_Ioc_eq_restrict_Icc]
    have hcoe : ∀ᵐ t ∂(volume.restrict (Icc (0 : Real) L)),
        timeH1.toTimeL2 Real L q t = q.toFun t := by
      simpa only [timeH1.toTimeL2_apply, timeH1.toFunL2, timeMeasure,
        Filter.EventuallyEq] using
        coeFn_ofContinuousOn q.continuousOn_toFun
    filter_upwards [hcoe] with t hqt
    rw [hqt]
    dsimp only [Op]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hCurvLim : Tendsto
      (fun n ↦ ∫ t in (0 : Real)..L, f n t ^ 2 * R t) atTop
      (𝓝 (∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t)) := by
    simpa only [hQuadRep, hQuadLim] using hQuad
  have hDerivRep (n : Nat) :
      (∫ t in (0 : Real)..L, deriv (f n) t ^ 2) = ‖(w n).deriv‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hL0]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hL0, restrict_Ioc_eq_restrict_Icc]
    have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : Real) L)),
        (w n).deriv t = deriv (f n) t := by
      simpa only [timeMeasure, Filter.EventuallyEq] using
        deriv_ae_of_eqOn hLpos (w n) (f n)
          ((hf n).of_le (by simp)) (hwf n)
    filter_upwards [hae] with t ht
    rw [ht, Real.norm_eq_abs, sq_abs]
  have hDerivLim : Tendsto
      (fun n ↦ ∫ t in (0 : Real)..L, deriv (f n) t ^ 2) atTop
      (𝓝 (‖q.deriv‖ ^ 2)) := by
    have hnorm := hwD.norm.pow 2
    simpa only [hDerivRep] using hnorm
  have hLimitNonneg :
      0 ≤ (Module.finrank Real E - 1 : Real) * ‖q.deriv‖ ^ 2 -
        ∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t := by
    have hCombined :=
      (hDerivLim.const_mul (Module.finrank Real E - 1 : Real)).sub hCurvLim
    have hevent : ∀ᶠ n in atTop,
        0 ≤ (Module.finrank Real E - 1 : Real) *
          (∫ t in (0 : Real)..L, deriv (f n) t ^ 2) -
          ∫ t in (0 : Real)..L, f n t ^ 2 * R t := by
      filter_upwards [] with n
      have hDerivInt : IntervalIntegrable
          (fun t : Real ↦ deriv (f n) t ^ 2) volume 0 L := by
        exact (((hf n).continuous_deriv (by simp)).pow 2).intervalIntegrable
          (μ := volume) 0 L
      have hCurvInt : IntervalIntegrable
          (fun t : Real ↦ f n t ^ 2 * R t) volume 0 L := by
        simpa only [Pi.pow_apply, mul_comm] using
          hRInt.mul_continuousOn ((hf n).continuous.pow 2).continuousOn
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hDerivInt.const_mul _) hCurvInt]
      exact hSmoothNonneg n
    exact ge_of_tendsto hCombined hevent
  have hWeighted :
      (∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t) ≤
        (Module.finrank Real E - 1 : Real) * ‖q.deriv‖ ^ 2 := by
    linarith
  exact hWeighted

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem integral_ricciTensor_le_of_endpoint_bound
    (g : SmoothRiemannianMetric I M)
    (gamma : Real → M) {L r A : Real}
    (hr : 0 < r) (hL : 2 * r ≤ L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Icc 0 L))
    (hunit : ∀ t ∈ Icc (0 : Real) L,
      g.inner (gamma t) (mfderiv 𝓘(Real, Real) I gamma t 1)
        (mfderiv 𝓘(Real, Real) I gamma t 1) = 1)
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      arcLength (I := I) g gamma 0 L ≤ arcLength (I := I) g eta 0 L)
    (hRic : ∀ t ∈ Icc (0 : Real) L, t < r ∨ L - r < t →
      ricciTensor (I := I) g (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t 1)
        (mfderiv 𝓘(Real, Real) I gamma t 1) ≤ A) :
    (∫ t in (0 : Real)..L, ricciTensor (I := I) g (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t 1)
      (mfderiv 𝓘(Real, Real) I gamma t 1)) ≤
      (Module.finrank Real E - 1 : Real) * (2 / r) + A * (4 * r / 3) := by
  classical
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hL0 : (0 : Real) ≤ L := hLpos.le
  let velocity : Real → E :=
    fun t ↦ (mfderiv 𝓘(Real, Real) I gamma t 1 : E)
  let R : Real → Real := fun t ↦
    ricciTensor (I := I) g (gamma t) (velocity t) (velocity t)
  let q : timeH1 Real L := timeH1.trapezoid L r
  have hq0 : q.toFun 0 = 0 := by
    dsimp only [q]
    rw [timeH1.trapezoid_toFun_left hr hL ⟨le_rfl, hr.le⟩]
    simp only [zero_div]
  have hqL : q.toFun L = 0 := by
    dsimp only [q]
    rw [timeH1.trapezoid_toFun_right hr hL ⟨sub_le_self L hr.le, le_rfl⟩]
    simp only [sub_self, zero_div]
  have hR : Continuous R :=
    continuous_ricciTensor_mfderiv g (hgamma.of_le (by simp))
  have hRInt : IntervalIntegrable R volume 0 L := hR.intervalIntegrable 0 L
  have hWeighted :
      (∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t) ≤
        (Module.finrank Real E - 1 : Real) * (2 / r) := by
    have h := integral_sq_mul_ricciTensor_le g gamma hL0 hgamma hgeo hunit hmin q hq0 hqL
    have hqnorm : ‖q.deriv‖ ^ 2 = 2 / r := timeH1.norm_deriv_trapezoid_sq hr hL
    simpa only [R, velocity, hqnorm] using h
  let defect : Real → Real := fun t ↦ 1 - q.toFun t ^ 2
  have hDefectCont : ContinuousOn defect (Icc (0 : Real) L) :=
    continuousOn_const.sub (q.continuousOn_toFun.pow 2)
  have hDefectRInt : IntervalIntegrable (fun t ↦ defect t * R t) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL0]
    exact hDefectCont.mul hR.continuousOn
  have hDefectInt : IntervalIntegrable defect volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hL0]
  have hDefectBound :
      (∫ t in (0 : Real)..L, defect t * R t) ≤
        A * (4 * r / 3) := by
    have hpoint : ∀ᵐ t ∂(volume.restrict (uIoc (0 : Real) L)),
        defect t * R t ≤ A * defect t := by
      have hmem : ∀ᵐ t ∂(volume.restrict (uIoc (0 : Real) L)),
          t ∈ Ioo (0 : Real) L := by
        rw [uIoc_of_le hL0, ← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hmem] with t ht
      have htIcc : t ∈ Icc (0 : Real) L := ⟨ht.1.le, ht.2.le⟩
      by_cases hleft : t < r
      · have hRt : R t ≤ A := hRic t htIcc (Or.inl hleft)
        have hq : q.toFun t = t / r :=
          timeH1.trapezoid_toFun_left hr hL ⟨ht.1.le, hleft.le⟩
        have hd : 0 ≤ defect t := by
          dsimp only [defect]
          rw [hq]
          have hnonneg : 0 ≤ t / r := div_nonneg ht.1.le hr.le
          have hone : t / r ≤ 1 := (div_le_one hr).2 hleft.le
          nlinarith
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hRt hd
      · by_cases hright : L - r < t
        · have hRt : R t ≤ A := hRic t htIcc (Or.inr hright)
          have hq : q.toFun t = (L - t) / r :=
            timeH1.trapezoid_toFun_right hr hL ⟨hright.le, ht.2.le⟩
          have hd : 0 ≤ defect t := by
            dsimp only [defect]
            rw [hq]
            have hnonneg : 0 ≤ (L - t) / r := div_nonneg (sub_nonneg.mpr ht.2.le) hr.le
            have hone : (L - t) / r ≤ 1 := (div_le_one hr).2 (by linarith)
            nlinarith
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left hRt hd
        · have hq : q.toFun t = 1 :=
            timeH1.trapezoid_toFun_mid hr ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
          simp only [defect, hq, one_pow, sub_self, zero_mul, mul_zero]
          exact le_rfl
    calc
      (∫ t in (0 : Real)..L, defect t * R t) ≤
          ∫ t in (0 : Real)..L, A * defect t :=
        intervalIntegral.integral_mono_ae_restrict hL0 hDefectRInt
          (hDefectInt.const_mul A) (by
            simpa only [uIoc_of_le hL0, restrict_Ioc_eq_restrict_Icc,
              Filter.EventuallyLE] using hpoint)
      _ = A * (∫ t in (0 : Real)..L, defect t) := by
        rw [intervalIntegral.integral_const_mul]
      _ = A * (4 * r / 3) := by
        rw [show (∫ t in (0 : Real)..L, defect t) = 4 * r / 3 by
          exact timeH1.integral_one_sub_trapezoid_sq hr hL]
  have hSplit :
      (∫ t in (0 : Real)..L, R t) =
        (∫ t in (0 : Real)..L, q.toFun t ^ 2 * R t) +
          ∫ t in (0 : Real)..L, defect t * R t := by
    have hWeightedInt : IntervalIntegrable
        (fun t ↦ q.toFun t ^ 2 * R t) volume 0 L := by
      have hqCont : ContinuousOn (fun t ↦ q.toFun t ^ 2)
          (uIcc (0 : Real) L) := by
        rw [uIcc_of_le hL0]
        exact q.continuousOn_toFun.pow 2
      simpa only [mul_comm] using
        hRInt.mul_continuousOn hqCont
    rw [← intervalIntegral.integral_add hWeightedInt hDefectRInt]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [defect]
    ring
  change (∫ t in (0 : Real)..L, R t) ≤ _
  rw [hSplit]
  linarith


section ClassicalIndex

variable [NeZero (Module.finrank Real E)] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame
    (g : SmoothRiemannianMetric I M) (x : M) (X : TangentSpace I x)
    (hUnit : g.inner x X X = 1)
    (e : Fin (Module.finrank Real E - 1) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hPerp : ∀ i, g.inner x (e i) X = 0) :
    (∑ i : Fin (Module.finrank Real E - 1),
        g.inner x (riemannOp (LeviCivita (I := I) g) x (e i) X X) (e i)) =
      ricciTensor (I := I) g x X X := by
  classical
  have hn_pos : 0 < Module.finrank Real E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn_eq : Module.finrank Real E - 1 + 1 = Module.finrank Real E :=
    Nat.succ_pred_eq_of_pos hn_pos
  let B' : Fin (Module.finrank Real E - 1 + 1) → TangentSpace I x := Fin.cases X e
  let B : Fin (Module.finrank Real E) → TangentSpace I x :=
    fun i => B' (Fin.cast hn_eq.symm i)
  have hB_zero : B (⟨0, hn_pos⟩ : Fin (Module.finrank Real E)) = X := by
    change B' (Fin.cast hn_eq.symm ⟨0, hn_pos⟩) = X
    have hcast_eq : Fin.cast hn_eq.symm (⟨0, hn_pos⟩ : Fin (Module.finrank Real E)) =
        (0 : Fin (Module.finrank Real E - 1 + 1)) := by
      apply Fin.ext
      rfl
    rw [hcast_eq]
    rfl
  have hsigma_lt : ∀ i : Fin (Module.finrank Real E - 1),
      i.val + 1 < Module.finrank Real E := by
    intro i
    have hi : i.val < Module.finrank Real E - 1 := i.isLt
    omega
  let sigma : Fin (Module.finrank Real E - 1) → Fin (Module.finrank Real E) :=
    fun i => ⟨i.val + 1, hsigma_lt i⟩
  have hB_succ : ∀ i : Fin (Module.finrank Real E - 1), B (sigma i) = e i := by
    intro i
    change B' (Fin.cast hn_eq.symm (sigma i)) = e i
    have hsucc_eq : Fin.cast hn_eq.symm (sigma i) = Fin.succ i := by
      apply Fin.ext
      rfl
    rw [hsucc_eq]
    rfl
  have hB_orth : ∀ i j : Fin (Module.finrank Real E),
      g.inner x (B i) (B j) = if i = j then (1 : Real) else 0 := by
    intro i j
    by_cases hi : i.val = 0
    · have hi_eq : i = ⟨0, hn_pos⟩ := Fin.ext hi
      by_cases hj : j.val = 0
      · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj
        rw [hi_eq, hj_eq, hB_zero, hUnit]
        rw [ite_eq_left rfl]
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        let k : Fin (Module.finrank Real E - 1) :=
          ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj_eq : j = sigma k := by
          apply Fin.ext
          change j.val = (j.val - 1) + 1
          omega
        rw [hi_eq, hj_eq, hB_zero, hB_succ]
        have h_inner : g.inner x X (e k) = 0 := by
          rw [g.symm x X (e k)]
          exact hPerp k
        rw [h_inner]
        rw [ite_eq_right]
        intro h
        have hval := congrArg Fin.val h
        change 0 = k.val + 1 at hval
        omega
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
      let k : Fin (Module.finrank Real E - 1) :=
        ⟨i.val - 1, by have := i.isLt; omega⟩
      have hi_eq : i = sigma k := by
        apply Fin.ext
        change i.val = (i.val - 1) + 1
        omega
      by_cases hj : j.val = 0
      · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj
        rw [hi_eq, hj_eq, hB_succ, hB_zero]
        have h_inner : g.inner x (e k) X = 0 := hPerp k
        rw [h_inner]
        rw [ite_eq_right]
        intro h
        have hval := congrArg Fin.val h
        change k.val + 1 = 0 at hval
        omega
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        let l : Fin (Module.finrank Real E - 1) :=
          ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj_eq : j = sigma l := by
          apply Fin.ext
          change j.val = (j.val - 1) + 1
          omega
        rw [hi_eq, hj_eq, hB_succ, hB_succ]
        have h_inner : g.inner x (e k) (e l) = if k = l then (1 : Real) else 0 :=
          hON k l
        rw [h_inner]
        by_cases hkl : k = l
        · rw [hkl]
          simp
        · rw [ite_eq_right hkl, ite_eq_right]
          intro hsigma_eq
          apply hkl
          apply Fin.ext
          have hval := congrArg Fin.val hsigma_eq
          change k.val + 1 = l.val + 1 at hval
          omega
  rw [ricciTensor_eq_orthonormal_trace (I := I) g x X X B hB_orth]
  have hsum_split :
      ∑ i : Fin (Module.finrank Real E),
          g.inner x (riemannOp (LeviCivita (I := I) g) x (B i) X X) (B i) =
        g.inner x (riemannOp (LeviCivita (I := I) g) x X X X) X +
          ∑ i : Fin (Module.finrank Real E - 1),
            g.inner x (riemannOp (LeviCivita (I := I) g) x (e i) X X) (e i) := by
    have heq_sum :
        ∑ i : Fin (Module.finrank Real E),
          g.inner x (riemannOp (LeviCivita (I := I) g) x (B i) X X) (B i) =
        ∑ j : Fin (Module.finrank Real E - 1 + 1),
          g.inner x (riemannOp (LeviCivita (I := I) g) x (B (finCongr hn_eq j)) X X)
            (B (finCongr hn_eq j)) :=
      (Equiv.sum_comp (finCongr hn_eq)
        (fun i => g.inner x (riemannOp (LeviCivita (I := I) g) x (B i) X X) (B i))).symm
    rw [heq_sum]
    rw [Fin.sum_univ_succ]
    have h0 : (finCongr hn_eq (0 : Fin (Module.finrank Real E - 1 + 1)) :
              Fin (Module.finrank Real E)) = ⟨0, hn_pos⟩ := by
      apply Fin.ext
      rfl
    rw [h0, hB_zero]
    refine congrArg (fun s : Real =>
        g.inner x (riemannOp (LeviCivita (I := I) g) x X X X) X + s)
      (Finset.sum_congr rfl ?_)
    intro i _
    have heq : finCongr hn_eq i.succ = sigma i := by
      apply Fin.ext
      rfl
    rw [heq, hB_succ]
  rw [hsum_split]
  have hR_self : riemannOp (LeviCivita (I := I) g) x X X X = 0 := by
    have h := riemannOp_swap (LeviCivita (I := I) g) x X X X
    have hsum : riemannOp (LeviCivita (I := I) g) x X X X +
        riemannOp (LeviCivita (I := I) g) x X X X = 0 := by
      rw [eq_neg_iff_add_eq_zero] at h
      exact h
    have h_two : (2 : Real) • riemannOp (LeviCivita (I := I) g) x X X X = 0 := by
      rw [two_smul]
      exact hsum
    rcases smul_eq_zero.mp h_two with h2_zero | hv_zero
    · exact absurd h2_zero (by norm_num)
    · exact hv_zero
  rw [hR_self]
  rw [map_zero]
  change _ = 0 + _
  rw [zero_add]

omit [SigmaCompactSpace M] in
theorem sum_indexIntegrand_eq_weighted_ricci
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (F : Fin (Module.finrank Real E - 1) →
      ∀ t : Real, TangentSpace I (gamma t))
    (t w dw : Real)
    (hunit : g.inner (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
      (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 1)
    (hON : ∀ i j, g.inner (gamma t) (F i t) (F j t) =
      if i = j then 1 else 0)
    (hperp : ∀ i, g.inner (gamma t) (F i t)
      (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 0) :
    (∑ i : Fin (Module.finrank Real E - 1),
      DifferentialGeometry.Analysis.ODE.indexIntegrand
        (perpCurvOp (I := I) g gamma F)
        (fun _s => w • EuclideanSpace.single i (1 : Real))
        (fun _s => dw • EuclideanSpace.single i (1 : Real))
        (fun _s => w • EuclideanSpace.single i (1 : Real))
        (fun _s => dw • EuclideanSpace.single i (1 : Real)) t) =
      (Module.finrank Real E - 1 : Real) * dw ^ 2 -
        w ^ 2 * ricciTensor (I := I) g (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) := by
  classical
  have hcurv (i : Fin (Module.finrank Real E - 1)) :
      inner Real
        (perpCurvOp (I := I) g gamma F t
          (w • EuclideanSpace.single i (1 : Real)))
        (w • EuclideanSpace.single i (1 : Real)) =
      w ^ 2 * g.inner (gamma t)
        ((riemannOp (LeviCivita (I := I) g) (gamma t))
          (F i t)
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)))
        (F i t) := by
    rw [perpCurv_inner (I := I) g gamma F]
    simp
    ring
  have htrace :=
    ricci_eq_sum_sectional_curvature_of_orthonormal_perp_frame
      (I := I) g (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) hunit
      (fun i => F i t) hON hperp
  simp only [DifferentialGeometry.Analysis.ODE.indexIntegrand]
  rw [Finset.sum_sub_distrib]
  simp_rw [hcurv]
  rw [← Finset.mul_sum, htrace]
  have hkin (i : Fin (Module.finrank Real E - 1)) :
      inner Real (dw • EuclideanSpace.single i (1 : Real))
        (dw • EuclideanSpace.single i (1 : Real)) = dw ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    simp [norm_smul, sq_abs]
  simp_rw [hkin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne _)), Nat.cast_one]

omit [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem weighted_ricci_integral_le_with_frame
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (_hEnorm : IsMetricNorm (I := I) (M := M) g)
    (gamma : Real → M) {L : Real} (hL : 0 < L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Set.Icc 0 L))
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      arcLength (I := I) g gamma 0 L ≤ arcLength (I := I) g eta 0 L)
    (hunit : ∀ t ∈ Set.Icc (0 : Real) L,
      g.inner (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 1)
    (F : Fin (Module.finrank Real E - 1) →
      ∀ t : Real, TangentSpace I (gamma t))
    (hFdiff : ∀ i, ∀ t ∈ Set.Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I) gamma (F i) t) t)
    (hFpar : ∀ i, ∀ t ∈ Set.Icc (0 : Real) L,
      covDerivAlong (I := I) g gamma (F i) t = 0)
    (hFON : ∀ t ∈ Set.Icc (0 : Real) L, ∀ i j,
      g.inner (gamma t) (F i t) (F j t) = if i = j then 1 else 0)
    (hFperp : ∀ t ∈ Set.Icc (0 : Real) L, ∀ i,
      g.inner (gamma t) (F i t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 0)
    (hFsmooth : ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun t => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (gamma t) (F i t)))
    (phi : Real → Real) (hphi : ContDiff Real ∞ phi)
    (hphi0 : phi 0 = 0) (hphiL : phi L = 0) :
    (∫ t in (0 : Real)..L, phi t ^ 2 *
      ricciTensor (I := I) g (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))) ≤
      (Module.finrank Real E - 1 : Real) *
        ∫ t in (0 : Real)..L, deriv phi t ^ 2 := by
  classical
  let basis : Fin (Module.finrank Real E - 1) →
      EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    fun i => EuclideanSpace.single i 1
  let y : Fin (Module.finrank Real E - 1) →
      Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    fun i t => phi t • basis i
  let dy : Fin (Module.finrank Real E - 1) →
      Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    fun i t => deriv phi t • basis i
  let V : Fin (Module.finrank Real E - 1) → Real → E :=
    fun i t => perpFrameLift (I := I) F (y i) t
  have hy_smooth (i : Fin (Module.finrank Real E - 1)) :
      ContDiff Real ∞ (y i) :=
    hphi.smul_const (basis i)
  have hdy_smooth (i : Fin (Module.finrank Real E - 1)) :
      ContDiff Real ∞ (dy i) :=
    (contDiff_infty_iff_deriv.mp hphi).2.smul_const (basis i)
  have hy_deriv (i : Fin (Module.finrank Real E - 1)) :
      deriv (y i) = dy i := by
    funext t
    exact ((((contDiff_infty_iff_deriv.mp hphi).1 t).hasDerivAt.smul_const
      (basis i)).deriv)
  have hV_smooth (i : Fin (Module.finrank Real E - 1)) :
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun t => TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _)) (gamma t) (V i t)) :=
    perpLift_smooth (I := I) hgamma F (y i) (hy_smooth i) hFsmooth
  have hform_nonneg (i : Fin (Module.finrank Real E - 1)) :
      0 ≤ DifferentialGeometry.Analysis.ODE.indexForm
        (perpCurvOp (I := I) g gamma F) 0 L
        (y i) (dy i) (y i) (dy i) := by
    have hVperp : ∀ t ∈ Set.Icc (0 : Real) L,
        g.inner (gamma t) (V i t)
          (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 0 := by
      intro t ht
      exact perpLift_perp (I := I) g F (y i) t _ (hFperp t ht)
    have hV0 : V i 0 = 0 := by
      apply perpLift_zero
      simp only [y, hphi0, zero_smul]
    have hVL : V i L = 0 := by
      apply perpLift_zero
      simp only [y, hphiL, zero_smul]
    have hnonneg : 0 ≤ indexForm (I := I) g gamma 0 L (V i) (V i) :=
      indexForm_nonneg_of_minimising_geodesic
        (I := I) g gamma L (V i) hL.le
          ((hV_smooth i).of_le
            (show (8 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.LEInfty.out))
          hgeo hmin hunit hVperp hV0 hVL
    have heq := perpLift_indexForm (I := I) g gamma F (y i) (y i) 0 L
      (fun t _ => ((hy_smooth i).differentiable (by simp)) t)
      (fun t _ => ((hy_smooth i).differentiable (by simp)) t)
      (fun j t ht => hFdiff j t (by simpa [Set.uIcc_of_le hL.le] using ht))
      (fun j t ht => hFpar j t (by simpa [Set.uIcc_of_le hL.le] using ht))
      (fun t ht => hFON t (by simpa [Set.uIcc_of_le hL.le] using ht))
    change indexForm (I := I) g gamma 0 L (V i) (V i) = _ at heq
    rw [hy_deriv i] at heq
    rw [← heq]
    exact hnonneg
  have hsum_nonneg : 0 ≤
      ∑ i : Fin (Module.finrank Real E - 1),
        DifferentialGeometry.Analysis.ODE.indexForm
          (perpCurvOp (I := I) g gamma F) 0 L
          (y i) (dy i) (y i) (dy i) :=
    Finset.sum_nonneg fun i _ => hform_nonneg i
  have hR_smooth : ContDiff Real ∞ (perpCurvOp (I := I) g gamma F) :=
    perpCurv_smooth (I := I) g gamma hgamma F hFsmooth
  have hint (i : Fin (Module.finrank Real E - 1)) :
      IntervalIntegrable
        (DifferentialGeometry.Analysis.ODE.indexIntegrand
          (perpCurvOp (I := I) g gamma F)
          (y i) (dy i) (y i) (dy i)) volume 0 L :=
    DifferentialGeometry.Analysis.ODE.intInt_indexIntegrand
      hR_smooth.continuous.continuousOn
      (hy_smooth i).continuous.continuousOn
      (hdy_smooth i).continuous.continuousOn
      (hy_smooth i).continuous.continuousOn
      (hdy_smooth i).continuous.continuousOn
  have hsum_eq :
      (∑ i : Fin (Module.finrank Real E - 1),
        DifferentialGeometry.Analysis.ODE.indexForm
          (perpCurvOp (I := I) g gamma F) 0 L
          (y i) (dy i) (y i) (dy i)) =
      ∫ t in (0 : Real)..L,
        ((Module.finrank Real E - 1 : Real) * deriv phi t ^ 2 -
          phi t ^ 2 * ricciTensor (I := I) g (gamma t)
            (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
            (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))) := by
    calc
      (∑ i : Fin (Module.finrank Real E - 1),
          DifferentialGeometry.Analysis.ODE.indexForm
            (perpCurvOp (I := I) g gamma F) 0 L
            (y i) (dy i) (y i) (dy i)) =
          ∑ i : Fin (Module.finrank Real E - 1),
            ∫ t in (0 : Real)..L,
              DifferentialGeometry.Analysis.ODE.indexIntegrand
                (perpCurvOp (I := I) g gamma F)
                (y i) (dy i) (y i) (dy i) t := by rfl
      _ = ∫ t in (0 : Real)..L,
          ∑ i : Fin (Module.finrank Real E - 1),
            DifferentialGeometry.Analysis.ODE.indexIntegrand
              (perpCurvOp (I := I) g gamma F)
              (y i) (dy i) (y i) (dy i) t :=
        (intervalIntegral.integral_finsetSum (fun i _ => hint i)).symm
      _ = ∫ t in (0 : Real)..L,
          ((Module.finrank Real E - 1 : Real) * deriv phi t ^ 2 -
            phi t ^ 2 * ricciTensor (I := I) g (gamma t)
              (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
              (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htIcc : t ∈ Set.Icc (0 : Real) L := by
          simpa [Set.uIcc_of_le hL.le] using ht
        simpa only [y, dy, basis,
          DifferentialGeometry.Analysis.ODE.indexIntegrand] using
            sum_indexIntegrand_eq_weighted_ricci (I := I) g gamma F t
              (phi t) (deriv phi t)
              (hunit t htIcc) (hFON t htIcc) (hFperp t htIcc)
  have henergy_int : IntervalIntegrable
      (fun t : Real => (Module.finrank Real E - 1 : Real) * deriv phi t ^ 2)
      volume 0 L :=
    ((contDiff_infty_iff_deriv.mp hphi).2.continuous.pow 2).intervalIntegrable 0 L
      |>.const_mul _
  have hsum_int : IntervalIntegrable
      (fun t : Real =>
        ∑ i : Fin (Module.finrank Real E - 1),
          DifferentialGeometry.Analysis.ODE.indexIntegrand
            (perpCurvOp (I := I) g gamma F)
            (y i) (dy i) (y i) (dy i) t) volume 0 L := by
    have hs := IntervalIntegrable.sum Finset.univ fun i _ => hint i
    refine hs.congr ?_
    intro t _
    simp
  have hric_int : IntervalIntegrable
      (fun t : Real => phi t ^ 2 * ricciTensor (I := I) g (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))) volume 0 L := by
    refine (henergy_int.sub hsum_int).congr ?_
    intro t ht
    have ht' : t ∈ Set.uIcc (0 : Real) L := Set.uIoc_subset_uIcc ht
    have htIcc : t ∈ Set.Icc (0 : Real) L := by
      simpa [Set.uIcc_of_le hL.le] using ht'
    have hp := sum_indexIntegrand_eq_weighted_ricci (I := I) g gamma F t
      (phi t) (deriv phi t)
      (hunit t htIcc) (hFON t htIcc) (hFperp t htIcc)
    have hp' :
        (∑ i : Fin (Module.finrank Real E - 1),
          DifferentialGeometry.Analysis.ODE.indexIntegrand
            (perpCurvOp (I := I) g gamma F)
            (y i) (dy i) (y i) (dy i) t) =
          (Module.finrank Real E - 1 : Real) * deriv phi t ^ 2 -
            phi t ^ 2 * ricciTensor (I := I) g (gamma t)
              (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
              (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) := by
      simpa only [y, dy, basis,
        DifferentialGeometry.Analysis.ODE.indexIntegrand] using hp
    linarith
  rw [hsum_eq, intervalIntegral.integral_sub henergy_int hric_int,
    intervalIntegral.integral_const_mul] at hsum_nonneg
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [SigmaCompactSpace M] in
private theorem weighted_ricci_integral_le_aux
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (gamma : Real → M) {L : Real} (hL : 0 < L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Set.Icc 0 L))
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      arcLength (I := I) g gamma 0 L ≤ arcLength (I := I) g eta 0 L)
    (hunit : ∀ t ∈ Set.Icc (0 : Real) L,
      g.inner (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 1)
    (phi : Real → Real) (hphi : ContDiff Real ∞ phi)
    (hphi0 : phi 0 = 0) (hphiL : phi L = 0) :
    (∫ t in (0 : Real)..L, phi t ^ 2 *
      ricciTensor (I := I) g (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))) ≤
      (Module.finrank Real E - 1 : Real) *
        ∫ t in (0 : Real)..L, deriv phi t ^ 2 := by
  obtain ⟨F, hFdiff, hFpar, hFON, hFperp, hFsmooth⟩ :=
    exists_parallel_perp_frame (I := I) g gamma hgamma hL hgeo
      (hunit 0 ⟨le_rfl, hL.le⟩)
  exact weighted_ricci_integral_le_with_frame
    (I := I) g hEnorm gamma hL hgamma hgeo hmin hunit
      (fun i => (F i).toFun) hFdiff hFpar hFON hFperp hFsmooth
        phi hphi hphi0 hphiL

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem weighted_ricci_integral_le_of_minimising_geodesic
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (gamma : Real → M) {L : Real} (hL : 0 < L)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hgeo : IsGeodesicOn (I := I) g gamma (Set.Icc 0 L))
    (hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 L) →
      eta 0 = gamma 0 → eta L = gamma L →
      arcLength (I := I) g gamma 0 L ≤ arcLength (I := I) g eta 0 L)
    (hunit : ∀ t ∈ Set.Icc (0 : Real) L,
      g.inner (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real)) = 1)
    (phi : Real → Real) (hphi : ContDiff Real ∞ phi)
    (hphi0 : phi 0 = 0) (hphiL : phi L = 0) :
    (∫ t in (0 : Real)..L, phi t ^ 2 *
      ricciTensor (I := I) g (gamma t)
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))
        (mfderiv 𝓘(Real, Real) I gamma t (1 : Real))) ≤
      (Module.finrank Real E - 1 : Real) *
        ∫ t in (0 : Real)..L, deriv phi t ^ 2 := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := inferInstance
  let : CompleteSpace M := hcomplete.complete
  let hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact weighted_ricci_integral_le_aux
    (I := I) g hEnorm gamma hL hgamma hgeo hmin hunit
      phi hphi hphi0 hphiL


end ClassicalIndex
end DifferentialGeometry.Geometry.Riemannian.Variation

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/RicciIntegral.lean ======
