-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/Duhamel/LowerOrder.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Regularity.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Realization.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/Schauder/ThirdDerivative.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/Schauder/TimeDerivative.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Schauder.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/TimeRealization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.Euclidean.HeatKernel.Schauder.SecondDerivative
import Submission.DG.Analysis.Parabolic.Euclidean.HeatKernel.Approximation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Submission.DG.Analysis.Parabolic.Euclidean.HeatKernel.Derivatives.Cancellation
import Submission.DG.Analysis.Parabolic.Euclidean.HeatKernel.Derivatives.Higher
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Submission.DG.Analysis.Schauder.Holder.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/Duhamel/LowerOrder.lean ======
section


noncomputable section

open MeasureTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

section ValuePotential

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def d0DuhamelMajor (K : ℝ≥0) : ℝ := K

theorem d0DuhamelMajor_intble (t : ℝ) (K : ℝ≥0) :
    IntervalIntegrable (fun _ : ℝ => d0DuhamelMajor K) volume 0 t := by
  simpa only [d0DuhamelMajor] using
    (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => (K : ℝ)) volume 0 t)

theorem d0DuhamelMajor_int (t : ℝ) (K : ℝ≥0) :
    ∫ _ : ℝ in 0..t, d0DuhamelMajor K = t * (K : ℝ) := by
  simp only [d0DuhamelMajor, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]

def heatDuhamel (t : ℝ) (f : ℝ → BoundedContinuousFunction V F) (x : V) : F :=
  ∫ s : ℝ in 0..t, heatSup (t - s) (f s) x

omit [Nontrivial V] [CompleteSpace F] in
theorem heatDuhamel_const_eq_integral_heatSup
    (t : Real) (f : BoundedContinuousFunction V F) (x : V) :
    heatDuhamel t (fun _ ↦ f) x =
      ∫ s : Real in 0..t, heatSup s f x := by
  unfold heatDuhamel
  rw [intervalIntegral.integral_comp_sub_left
    (fun s : Real ↦ heatSup s f x) t]
  simp

omit [CompleteSpace F] in
theorem heatDuhamel_int {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (f : ℝ → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖f s‖ ≤ K) (x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : ℝ => heatSup (t - s) (f s) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t))) :
    IntervalIntegrable
      (fun s : ℝ => heatSup (t - s) (f s) x) volume 0 t := by
  apply (d0DuhamelMajor_intble t K).mono_fun' hmeas
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := Set.uIoc (0 : ℝ) t) hne] with s hs hst
  rw [Set.uIoc_of_le ht.le] at hs
  have hstlt : s < t := lt_of_le_of_ne hs.2 hst
  calc
    ‖heatSup (t - s) (f s) x‖ ≤ ‖f s‖ :=
      heatSup_contract (sub_pos.mpr hstlt) (f s) x
    _ ≤ K := hf s ⟨hs.1.le, hs.2⟩
    _ = d0DuhamelMajor K := by rfl

omit [CompleteSpace F] in
theorem heatDuhamel_norm {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (f : ℝ → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖f s‖ ≤ K) (x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : ℝ => heatSup (t - s) (f s) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t))) :
    ‖heatDuhamel t f x‖ ≤ t * (K : ℝ) := by
  have hint := heatDuhamel_int ht f hf x hmeas
  unfold heatDuhamel
  calc
    ‖∫ s : ℝ in 0..t, heatSup (t - s) (f s) x‖ ≤
        ∫ s : ℝ in 0..t, ‖heatSup (t - s) (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.le
    _ ≤ ∫ _ : ℝ in 0..t, d0DuhamelMajor K := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le hint.norm
        (d0DuhamelMajor_intble t K)
      intro s hs
      calc
        ‖heatSup (t - s) (f s) x‖ ≤ ‖f s‖ :=
          heatSup_contract (sub_pos.mpr hs.2) (f s) x
        _ ≤ K := hf s ⟨hs.1.le, hs.2.le⟩
        _ = d0DuhamelMajor K := by rfl
    _ = t * (K : ℝ) := d0DuhamelMajor_int t K

omit [CompleteSpace F] in
theorem heatDuhamel_sqrt {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {K : ℝ≥0}
    (f : ℝ → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖f s‖ ≤ K) (x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : ℝ => heatSup (t - s) (f s) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t))) :
    ‖heatDuhamel t f x‖ ≤ Real.sqrt t * (K : ℝ) := by
  have htsqrt : t ≤ Real.sqrt t := by
    have hsqrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
    nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
  exact (heatDuhamel_norm ht f hf x hmeas).trans
    (mul_le_mul_of_nonneg_right htsqrt (NNReal.coe_nonneg K))
end ValuePotential

section GradientPotential

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def d1DuhamelConst (v : V) (K : ℝ≥0) : ℝ :=
  ‖v‖ * (K : ℝ) * heatC1 V

def d1DuhamelMajor (v : V) (K : ℝ≥0) (t s : ℝ) : ℝ :=
  d1DuhamelConst v K * heatScale12 (t - s)

omit [Nontrivial V] in
theorem d1DuhamelMajor_intble {t : ℝ} (v : V) (K : ℝ≥0) :
    IntervalIntegrable (d1DuhamelMajor v K t) volume 0 t := by
  exact (scale12_intble).const_mul (d1DuhamelConst v K)

omit [Nontrivial V] in
theorem d1DuhamelMajor_int {t : ℝ} (v : V) (K : ℝ≥0) :
    ∫ s : ℝ in 0..t, d1DuhamelMajor v K t s =
      d1DuhamelConst v K * (2 * t ^ (1 / 2 : ℝ)) := by
  unfold d1DuhamelMajor
  rw [intervalIntegral.integral_const_mul, timeScale12_int]

def heatD1Duhamel (t : ℝ) (v : V)
    (f : ℝ → BoundedContinuousFunction V F) (x : V) : F :=
  ∫ s : ℝ in 0..t, heatD1Sup (t - s) v (f s) x

omit [CompleteSpace F] in
theorem heatD1Duhamel_int {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (f : ℝ → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖f s‖ ≤ K)
    (v x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : ℝ => heatD1Sup (t - s) v (f s) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t))) :
    IntervalIntegrable
      (fun s : ℝ => heatD1Sup (t - s) v (f s) x) volume 0 t := by
  apply (d1DuhamelMajor_intble v K).mono_fun' hmeas
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := Set.uIoc (0 : ℝ) t) hne] with s hs hst
  rw [Set.uIoc_of_le ht.le] at hs
  have hstlt : s < t := lt_of_le_of_ne hs.2 hst
  have hpos : 0 < t - s := sub_pos.mpr hstlt
  have hcoef : 0 ≤ ‖v‖ * (heatScale (t - s))⁻¹ * heatC1 V := by
    exact mul_nonneg
      (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (heatScale_pos hpos).le))
      (heatC1_nonneg (V := V))
  calc
    ‖heatD1Sup (t - s) v (f s) x‖ ≤
        (‖v‖ * (heatScale (t - s))⁻¹ * heatC1 V) * ‖f s‖ :=
      heatD1Sup_norm hpos v (f s) x
    _ ≤ (‖v‖ * (heatScale (t - s))⁻¹ * heatC1 V) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left (hf s ⟨hs.1.le, hs.2⟩) hcoef
    _ = d1DuhamelMajor v K t s := by
      rw [← heatScale12_eq hpos]
      unfold d1DuhamelMajor d1DuhamelConst
      ring

omit [CompleteSpace F] in
theorem heatD1Duhamel_norm {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (f : ℝ → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖f s‖ ≤ K)
    (v x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : ℝ => heatD1Sup (t - s) v (f s) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t))) :
    ‖heatD1Duhamel t v f x‖ ≤
      2 * d1DuhamelConst v K * Real.sqrt t := by
  have hint := heatD1Duhamel_int ht f hf v x hmeas
  unfold heatD1Duhamel
  calc
    ‖∫ s : ℝ in 0..t, heatD1Sup (t - s) v (f s) x‖ ≤
        ∫ s : ℝ in 0..t, ‖heatD1Sup (t - s) v (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.le
    _ ≤ ∫ s : ℝ in 0..t, d1DuhamelMajor v K t s := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le hint.norm
        (d1DuhamelMajor_intble v K)
      intro s hs
      have hpos : 0 < t - s := sub_pos.mpr hs.2
      have hcoef : 0 ≤ ‖v‖ * (heatScale (t - s))⁻¹ * heatC1 V := by
        exact mul_nonneg
          (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (heatScale_pos hpos).le))
          (heatC1_nonneg (V := V))
      calc
        ‖heatD1Sup (t - s) v (f s) x‖ ≤
            (‖v‖ * (heatScale (t - s))⁻¹ * heatC1 V) * ‖f s‖ :=
          heatD1Sup_norm hpos v (f s) x
        _ ≤ (‖v‖ * (heatScale (t - s))⁻¹ * heatC1 V) *
            (K : ℝ) :=
          mul_le_mul_of_nonneg_left (hf s ⟨hs.1.le, hs.2.le⟩) hcoef
        _ = d1DuhamelMajor v K t s := by
          rw [← heatScale12_eq hpos]
          unfold d1DuhamelMajor d1DuhamelConst
          ring
    _ = d1DuhamelConst v K * (2 * t ^ (1 / 2 : ℝ)) :=
      d1DuhamelMajor_int v K
    _ = 2 * d1DuhamelConst v K * Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]
      ring

end GradientPotential

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/Duhamel/LowerOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Regularity.lean ======
section



noncomputable section

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def heatD2SmulRightMap (t : Real) (x : V) (f : F) :
    V →L[Real] (V →L[Real] F) :=
  ((ContinuousLinearMap.smulRightL Real V F).flip f).comp
    (heatD2CurriedMap t x)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace F] in
@[simp] theorem heatD2SmulRightMap_apply (t : Real) (x w v : V) (f : F) :
    heatD2SmulRightMap t x f w v = heatD2 t v w x • f := by
  simp [heatD2SmulRightMap]

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace F] in
theorem heatD1SmulRight_hasFDerivAt (t : Real) (x : V) (f : F) :
    HasFDerivAt (fun y : V => (heatD1Map t y).smulRight f)
      (heatD2SmulRightMap t x f) x := by
  have h := ((ContinuousLinearMap.smulRightL Real V F).flip f).hasFDerivAt.comp
    x (heatD1Map_hasFDeriv t x)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace F] in
theorem heatD2SmulRightMap_norm_le {t : Real} (ht : 0 < t) (x : V) (f : F) :
    ‖heatD2SmulRightMap t x f‖ ≤ heatD2Maj t x * ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (heatD2SmulRightMap t x f)
    (mul_nonneg (heatD2Maj_nonneg ht x) (norm_nonneg f))
  intro w
  apply ContinuousLinearMap.opNorm_le_bound (heatD2SmulRightMap t x f w)
    (mul_nonneg
      (mul_nonneg (heatD2Maj_nonneg ht x) (norm_nonneg f))
      (norm_nonneg w))
  intro v
  rw [heatD2SmulRightMap_apply, norm_smul]
  calc
    ‖heatD2 t v w x‖ * ‖f‖ ≤
        (‖v‖ * ‖w‖ * heatD2Maj t x) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (heatD2_bound ht v w x) (norm_nonneg f)
    _ = heatD2Maj t x * ‖f‖ * ‖w‖ * ‖v‖ := by ring

private def heatD1LocalMajor (t : Real) (x y : V) : Real :=
  ((heatScale t) ^ Module.finrank Real V)⁻¹ * (heatScale t)⁻¹ *
    (baseHeatMass V)⁻¹ * Real.exp (1 / 4 : Real) *
      ((1 + ‖(heatScale t)⁻¹ • (x - y)‖) *
        Real.exp (-(1 / 8 : Real) * ‖(heatScale t)⁻¹ • (x - y)‖ ^ 2))

private theorem heatD1LocalMajor_int {t : Real} (ht : 0 < t) (x : V) :
    Integrable (heatD1LocalMajor (V := V) t x) := by
  let g : V → Real := fun z =>
    (1 + ‖z‖) * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2)
  have h0 := gaussMoment_int (V := V) 0
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have h1 := gaussMoment_int (V := V) 1
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have hg : Integrable g := by
    have heq : g = fun z : V =>
        ‖z‖ ^ 0 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2) +
          ‖z‖ ^ 1 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2) := by
      funext z
      simp only [g, pow_zero, one_mul, pow_one]
      ring
    rw [heq]
    exact h0.add h1
  have hs := (hg.comp_smul (inv_ne_zero (heatScale_pos ht).ne')).comp_sub_left x
  exact (hs.const_mul
    (((heatScale t) ^ Module.finrank Real V)⁻¹ * (heatScale t)⁻¹ *
      (baseHeatMass V)⁻¹ * Real.exp (1 / 4 : Real))).congr
        (Filter.Eventually.of_forall fun _ => rfl)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace F] in
omit [FiniteDimensional ℝ V] in
private theorem heatD1Maj_le_localMajor {t : Real} (ht : 0 < t)
    (x₀ y : V) {x : V} (hx : x ∈ Metric.ball x₀ (heatScale t)) :
    heatD1Maj t (x - y) ≤ heatD1LocalMajor (V := V) t x₀ y := by
  let r : Real := (heatScale t)⁻¹
  let a : V := r • (x₀ - y)
  let b : V := r • (x - x₀)
  let z : V := r • (x - y)
  have hr : 0 < r := inv_pos.mpr (heatScale_pos ht)
  have hz : z = a + b := by
    unfold z a b
    rw [← smul_add]
    congr 1
    abel
  have hb : ‖b‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    change (heatScale t)⁻¹ * ‖x - x₀‖ < 1
    rw [inv_mul_lt_one₀ (heatScale_pos ht)]
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
  have hz_le : ‖z‖ ≤ ‖a‖ + 1 := by
    rw [hz]
    calc
      ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ ‖a‖ + 1 := by gcongr
  have ha_le : ‖a‖ ≤ ‖z‖ + 1 := by
    have ha : a = z - b := by rw [hz]; abel
    rw [ha]
    calc
      ‖z - b‖ ≤ ‖z‖ + ‖b‖ := norm_sub_le z b
      _ ≤ ‖z‖ + 1 := by gcongr
  have ha_sq : ‖a‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by
    have hsq : ‖a‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 := by
      exact sq_le_sq₀ (norm_nonneg a) (by positivity) |>.2 ha_le
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have hexpArg : -(1 / 4 : Real) * ‖z‖ ^ 2 ≤
      1 / 4 - (1 / 8 : Real) * ‖a‖ ^ 2 := by
    nlinarith
  have hexp : Real.exp (-(1 / 4 : Real) * ‖z‖ ^ 2) ≤
      Real.exp (1 / 4 : Real) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
    calc
      Real.exp (-(1 / 4 : Real) * ‖z‖ ^ 2) ≤
          Real.exp (1 / 4 - (1 / 8 : Real) * ‖a‖ ^ 2) :=
        Real.exp_le_exp.mpr hexpArg
      _ = Real.exp (1 / 4 : Real) *
          Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hbase : baseD1Maj z ≤
      (baseHeatMass V)⁻¹ * Real.exp (1 / 4 : Real) *
        ((1 + ‖a‖) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
    have hmass : 0 ≤ (baseHeatMass V)⁻¹ :=
      inv_nonneg.mpr (baseHeatMass_pos (V := V)).le
    have hexpZ : 0 ≤ Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2) :=
      (Real.exp_pos _).le
    have hleft : 0 ≤ (2 : Real)⁻¹ * (‖a‖ + 1) :=
      mul_nonneg (by positivity) (add_nonneg (norm_nonneg a) zero_le_one)
    let Q : Real := (baseHeatMass V)⁻¹ * (‖a‖ + 1) *
      (Real.exp (1 / 4 : Real) *
        Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2))
    have hQ : 0 ≤ Q := by
      unfold Q
      positivity
    unfold baseD1Maj baseHeat
    calc
      (2 : Real)⁻¹ * ‖z‖ *
          ((baseHeatMass V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) ≤
        (2 : Real)⁻¹ * (‖a‖ + 1) *
          ((baseHeatMass V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz_le (by positivity))
          (mul_nonneg hmass hexpZ)
      _ ≤ (2 : Real)⁻¹ * (‖a‖ + 1) *
          ((baseHeatMass V)⁻¹ *
            (Real.exp (1 / 4 : Real) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2))) := by
        have hexp' : Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2) ≤
            Real.exp (1 / 4 : Real) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
          simpa only [one_div] using hexp
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp' hmass) hleft
      _ = (2 : Real)⁻¹ * Q := by unfold Q; ring
      _ ≤ 1 * Q := mul_le_mul_of_nonneg_right (by norm_num) hQ
      _ = (baseHeatMass V)⁻¹ * Real.exp (1 / 4 : Real) *
          ((1 + ‖a‖) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
        unfold Q
        ring
  have hfront : 0 ≤
      ((heatScale t) ^ Module.finrank Real V)⁻¹ * (heatScale t)⁻¹ :=
    mul_nonneg
      (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht).le _))
      (inv_nonneg.mpr (heatScale_pos ht).le)
  unfold heatD1Maj heatD1LocalMajor
  change _ * baseD1Maj z ≤ _
  change _ ≤ _ * ((1 + ‖a‖) * _)
  simpa only [a, mul_assoc] using mul_le_mul_of_nonneg_left hbase hfront

private def heatD2LocalMajor (t : Real) (x y : V) : Real :=
  ((heatScale t) ^ Module.finrank Real V)⁻¹ * (heatScale t)⁻¹ *
    (heatScale t)⁻¹ * (baseHeatMass V)⁻¹ * Real.exp (1 / 4 : Real) *
      ((1 + ‖(heatScale t)⁻¹ • (x - y)‖ ^ 2) *
        Real.exp (-(1 / 8 : Real) * ‖(heatScale t)⁻¹ • (x - y)‖ ^ 2))

private theorem heatD2LocalMajor_int {t : Real} (ht : 0 < t) (x : V) :
    Integrable (heatD2LocalMajor (V := V) t x) := by
  let g : V → Real := fun z =>
    (1 + ‖z‖ ^ 2) * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2)
  have h0 := gaussMoment_int (V := V) 0
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have h2 := gaussMoment_int (V := V) 2
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have hg : Integrable g := by
    have heq : g = fun z : V =>
        ‖z‖ ^ 0 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2) +
          ‖z‖ ^ 2 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2) := by
      funext z
      simp only [g, pow_zero, one_mul]
      ring
    rw [heq]
    exact h0.add h2
  have hs := (hg.comp_smul (inv_ne_zero (heatScale_pos ht).ne')).comp_sub_left x
  exact (hs.const_mul
    (((heatScale t) ^ Module.finrank Real V)⁻¹ * (heatScale t)⁻¹ *
      (heatScale t)⁻¹ * (baseHeatMass V)⁻¹ * Real.exp (1 / 4 : Real))).congr
        (Filter.Eventually.of_forall fun _ => rfl)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace F] in
omit [FiniteDimensional ℝ V] in
private theorem heatD2Maj_le_localMajor {t : Real} (ht : 0 < t)
    (x₀ y : V) {x : V} (hx : x ∈ Metric.ball x₀ (heatScale t)) :
    heatD2Maj t (x - y) ≤ heatD2LocalMajor (V := V) t x₀ y := by
  let r : Real := (heatScale t)⁻¹
  let a : V := r • (x₀ - y)
  let b : V := r • (x - x₀)
  let z : V := r • (x - y)
  have hr : 0 < r := inv_pos.mpr (heatScale_pos ht)
  have hz : z = a + b := by
    unfold z a b
    rw [← smul_add]
    congr 1
    abel
  have hb : ‖b‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    change (heatScale t)⁻¹ * ‖x - x₀‖ < 1
    rw [inv_mul_lt_one₀ (heatScale_pos ht)]
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
  have hz_le : ‖z‖ ≤ ‖a‖ + 1 := by
    rw [hz]
    calc
      ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ ‖a‖ + 1 := by gcongr
  have ha_le : ‖a‖ ≤ ‖z‖ + 1 := by
    have ha : a = z - b := by rw [hz]; abel
    rw [ha]
    calc
      ‖z - b‖ ≤ ‖z‖ + ‖b‖ := norm_sub_le z b
      _ ≤ ‖z‖ + 1 := by gcongr
  have hz_sq : ‖z‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 := by
    have hsq : ‖z‖ ^ 2 ≤ (‖a‖ + 1) ^ 2 :=
      sq_le_sq₀ (norm_nonneg z) (by positivity) |>.2 hz_le
    nlinarith [sq_nonneg (‖a‖ - 1)]
  have ha_sq : ‖a‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by
    have hsq : ‖a‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 :=
      sq_le_sq₀ (norm_nonneg a) (by positivity) |>.2 ha_le
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have hpoly : (1 / 4 : Real) * ‖z‖ ^ 2 + 1 / 2 ≤ 1 + ‖a‖ ^ 2 := by
    nlinarith
  have hexpArg : -(1 / 4 : Real) * ‖z‖ ^ 2 ≤
      1 / 4 - (1 / 8 : Real) * ‖a‖ ^ 2 := by
    nlinarith
  have hexp : Real.exp (-(1 / 4 : Real) * ‖z‖ ^ 2) ≤
      Real.exp (1 / 4 : Real) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
    calc
      Real.exp (-(1 / 4 : Real) * ‖z‖ ^ 2) ≤
          Real.exp (1 / 4 - (1 / 8 : Real) * ‖a‖ ^ 2) :=
        Real.exp_le_exp.mpr hexpArg
      _ = Real.exp (1 / 4 : Real) *
          Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hbase : baseD2Maj z ≤
      (baseHeatMass V)⁻¹ * Real.exp (1 / 4 : Real) *
        ((1 + ‖a‖ ^ 2) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
    have hmass : 0 ≤ (baseHeatMass V)⁻¹ :=
      inv_nonneg.mpr (baseHeatMass_pos (V := V)).le
    have hexpZ : 0 ≤ Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2) :=
      (Real.exp_pos _).le
    have hpolyNonneg : 0 ≤ 1 + ‖a‖ ^ 2 := by positivity
    unfold baseD2Maj baseHeat
    calc
      ((4 : Real)⁻¹ * ‖z‖ ^ 2 + (2 : Real)⁻¹) *
          ((baseHeatMass V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) ≤
        (1 + ‖a‖ ^ 2) *
          ((baseHeatMass V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_right
          (by simpa only [one_div] using hpoly)
          (mul_nonneg hmass hexpZ)
      _ ≤ (1 + ‖a‖ ^ 2) *
          ((baseHeatMass V)⁻¹ *
            (Real.exp (1 / 4 : Real) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2))) := by
        have hexp' : Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2) ≤
            Real.exp (1 / 4 : Real) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) := by
          simpa only [one_div] using hexp
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp' hmass) hpolyNonneg
      _ = (baseHeatMass V)⁻¹ * Real.exp (1 / 4 : Real) *
          ((1 + ‖a‖ ^ 2) * Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
        ring
  have hfront : 0 ≤
      ((heatScale t) ^ Module.finrank Real V)⁻¹ * (heatScale t)⁻¹ *
        (heatScale t)⁻¹ := by
    exact mul_nonneg
      (mul_nonneg
        (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht).le _))
        (inv_nonneg.mpr (heatScale_pos ht).le))
      (inv_nonneg.mpr (heatScale_pos ht).le)
  unfold heatD2Maj heatD2LocalMajor
  change _ * baseD2Maj z ≤ _
  change _ ≤ _ * ((1 + ‖a‖ ^ 2) * _)
  simpa only [a, mul_assoc] using mul_le_mul_of_nonneg_left hbase hfront

def heatSupGradient (t : Real) (u : BoundedContinuousFunction V F) (x : V) :
    V →L[Real] F :=
  ∫ y : V, (heatD1Map t (x - y)).smulRight (u y)

omit [CompleteSpace F] in
theorem heatSup_hasFDerivAt {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F) (x : V) :
    HasFDerivAt (fun z : V => heatSup t u z) (heatSupGradient t u x) x := by
  let G : V → V → F := fun z y => heatKernel t (z - y) • u y
  let DG : V → V → V →L[Real] F := fun z y =>
    (heatD1Map t (z - y)).smulRight (u y)
  let bound : V → Real := fun y => ‖u‖ * heatD1LocalMajor (V := V) t x y
  have hs : Metric.ball x (heatScale t) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (heatScale_pos ht)
  have hGmeas : ∀ᶠ z in 𝓝 x,
      AEStronglyMeasurable (G z) (volume : Measure V) := by
    apply Filter.Eventually.of_forall
    intro z
    apply Continuous.aestronglyMeasurable
    unfold G heatKernel baseHeat baseHeatMass heatScale
    fun_prop
  have hGint : Integrable (G x) := by
    refine (((heatKernel_int (V := V) ht).norm.comp_sub_left x).mul_const ‖u‖).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold G heatKernel baseHeat baseHeatMass heatScale
      fun_prop
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y)
      (norm_nonneg (heatKernel t (x - y)))
  have hDGmeas : AEStronglyMeasurable (DG x) (volume : Measure V) := by
    apply Continuous.aestronglyMeasurable
    unfold DG heatD1Map baseD1Map baseHeat baseHeatMass heatScale
    fun_prop
  have hbound : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (heatScale t),
      ‖DG z y‖ ≤ bound y := by
    apply Filter.Eventually.of_forall
    intro y z hz
    calc
      ‖DG z y‖ ≤ ‖heatD1Map t (z - y)‖ * ‖u y‖ := by
        unfold DG
        rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ heatD1Maj t (z - y) * ‖u‖ := by
        exact mul_le_mul (heatD1Map_norm_le ht (z - y))
          (u.norm_coe_le_norm y) (norm_nonneg _) (heatD1Maj_nonneg ht _)
      _ ≤ ‖u‖ * heatD1LocalMajor (V := V) t x y := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (heatD1Maj_le_localMajor ht x y hz) (norm_nonneg u)
      _ = bound y := rfl
  have hboundInt : Integrable bound :=
    (heatD1LocalMajor_int (V := V) ht x).const_mul ‖u‖
  have hdiff : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (heatScale t),
      HasFDerivAt (G · y) (DG z y) z := by
    apply Filter.Eventually.of_forall
    intro y z hz
    have hsub : HasFDerivAt (fun q : V => q - y)
        (ContinuousLinearMap.id Real V) z :=
      (hasFDerivAt_id z).sub_const y
    unfold G DG
    simpa using ((heatKernel_hasFDeriv (z - y)).comp z hsub).smul_const (u y)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound) hs hGmeas hGint hDGmeas
      hbound hboundInt hdiff
  have hfun : (fun z : V => ∫ y : V, G z y) = fun z : V => heatSup t u z := by
    funext z
    unfold G heatSup supKernel
    rw [← MeasureTheory.convolution_lsmul_swap]
    rfl
  rw [hfun] at h
  simpa only [DG, heatSupGradient] using h

def heatSupHessian (t : Real) (u : BoundedContinuousFunction V F) (x : V) :
    V →L[Real] (V →L[Real] F) :=
  ∫ y : V, heatD2SmulRightMap t (x - y) (u y)

omit [CompleteSpace F] in
theorem heatSupGradient_hasFDerivAt {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F) (x : V) :
    HasFDerivAt (heatSupGradient t u) (heatSupHessian t u x) x := by
  let G : V → V → V →L[Real] F := fun z y =>
    (heatD1Map t (z - y)).smulRight (u y)
  let DG : V → V → V →L[Real] (V →L[Real] F) := fun z y =>
    heatD2SmulRightMap t (z - y) (u y)
  let bound : V → Real := fun y => ‖u‖ * heatD2LocalMajor (V := V) t x y
  let : SecondCountableTopologyEither V (V →L[Real] (V →L[Real] F)) :=
    secondCountableTopologyEither_of_left V _
  have hs : Metric.ball x (heatScale t) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (heatScale_pos ht)
  have hGmeas : ∀ᶠ z in 𝓝 x,
      AEStronglyMeasurable (G z) (volume : Measure V) := by
    apply Filter.Eventually.of_forall
    intro z
    apply Continuous.aestronglyMeasurable
    unfold G heatD1Map baseD1Map baseHeat baseHeatMass heatScale
    fun_prop
  have hGint : Integrable (G x) := by
    refine (((heatD1Maj_int (V := V) ht).comp_sub_left x).const_mul ‖u‖).mono'
      ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold G heatD1Map baseD1Map baseHeat baseHeatMass heatScale
      fun_prop
    filter_upwards with y
    calc
      ‖G x y‖ = ‖heatD1Map t (x - y)‖ * ‖u y‖ := by
        unfold G
        rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ heatD1Maj t (x - y) * ‖u‖ :=
        mul_le_mul (heatD1Map_norm_le ht (x - y))
          (u.norm_coe_le_norm y) (norm_nonneg _) (heatD1Maj_nonneg ht _)
      _ = ‖u‖ * heatD1Maj t (x - y) := by ring
  have hDGmeas : AEStronglyMeasurable (DG x) (volume : Measure V) := by
    apply Continuous.aestronglyMeasurable
    unfold DG heatD2SmulRightMap heatD2CurriedMap baseD2CurriedMap
      baseHeat baseHeatMass heatScale
    fun_prop
  have hbound : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (heatScale t),
      ‖DG z y‖ ≤ bound y := by
    apply Filter.Eventually.of_forall
    intro y z hz
    calc
      ‖DG z y‖ ≤ heatD2Maj t (z - y) * ‖u y‖ := by
        unfold DG
        exact heatD2SmulRightMap_norm_le ht (z - y) (u y)
      _ ≤ heatD2Maj t (z - y) * ‖u‖ := by
        exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y)
          (heatD2Maj_nonneg ht _)
      _ ≤ ‖u‖ * heatD2LocalMajor (V := V) t x y := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (heatD2Maj_le_localMajor ht x y hz) (norm_nonneg u)
      _ = bound y := rfl
  have hboundInt : Integrable bound :=
    (heatD2LocalMajor_int (V := V) ht x).const_mul ‖u‖
  have hdiff : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (heatScale t),
      HasFDerivAt (G · y) (DG z y) z := by
    apply Filter.Eventually.of_forall
    intro y z hz
    have hsub : HasFDerivAt (fun q : V => q - y)
        (ContinuousLinearMap.id Real V) z :=
      (hasFDerivAt_id z).sub_const y
    change HasFDerivAt (fun q : V => (heatD1Map t (q - y)).smulRight (u y))
      (heatD2SmulRightMap t (z - y) (u y)) z
    have hcomp := (heatD1SmulRight_hasFDerivAt t (z - y) (u y)).comp z hsub
    exact (hcomp.congr_fderiv (by ext; simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound) hs hGmeas hGint hDGmeas
      hbound hboundInt hdiff
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

omit [CompleteSpace F] in
theorem heatSup_iteratedFDeriv_two_apply {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F) (x : V) (m : Fin 2 → V) :
    iteratedFDeriv Real 2 (fun z : V => heatSup t u z) x m =
      heatSupHessian t u x (m 0) (m 1) := by
  rw [iteratedFDeriv_two_apply]
  have hgrad : fderiv Real (fun z : V => heatSup t u z) = heatSupGradient t u := by
    funext z
    exact (heatSup_hasFDerivAt ht u z).fderiv
  rw [hgrad, (heatSupGradient_hasFDerivAt ht u x).fderiv]

omit [CompleteSpace F] in
theorem heatSupGradient_apply {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F) (x v : V) :
    heatSupGradient t u x v = heatD1Sup t v u x := by
  have hInt : Integrable
      (fun y : V => (heatD1Map t (x - y)).smulRight (u y)) := by
    refine (((heatD1Maj_int (V := V) ht).comp_sub_left x).const_mul ‖u‖).mono'
      ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold heatD1Map baseD1Map baseHeat baseHeatMass heatScale
      fun_prop
    filter_upwards with y
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc
      ‖heatD1Map t (x - y)‖ * ‖u y‖ ≤
          heatD1Maj t (x - y) * ‖u‖ :=
        mul_le_mul (heatD1Map_norm_le ht (x - y))
          (u.norm_coe_le_norm y) (norm_nonneg _) (heatD1Maj_nonneg ht _)
      _ = ‖u‖ * heatD1Maj t (x - y) := by ring
  unfold heatSupGradient heatD1Sup supKernel
  rw [ContinuousLinearMap.integral_apply hInt v]
  simp only [ContinuousLinearMap.smulRight_apply, heatD1Map_apply]
  change (∫ y : V, heatD1 t v (x - y) • u y) =
    ∫ y : V, heatD1 t v y • u (x - y)
  rw [← MeasureTheory.convolution_lsmul_swap]
  rfl

def heatD2ConvolutionMap (t : Real) (v : V)
    (u : BoundedContinuousFunction V F) (x : V) : V →L[Real] F :=
  ∫ y : V, (heatD2Map t v (x - y)).smulRight (u y)

omit [CompleteSpace F] in
@[simp] theorem heatD2ConvolutionMap_apply {t : Real} (ht : 0 < t) (v : V)
    (u : BoundedContinuousFunction V F) (x w : V) :
    heatD2ConvolutionMap t v u x w = heatD2Convolution t v w u x := by
  have hInt : Integrable
      (fun y : V => (heatD2Map t v (x - y)).smulRight (u y)) := by
    refine ((((heatD2Maj_int (V := V) ht).comp_sub_left x).const_mul ‖v‖).const_mul
      ‖u‖).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold heatD2Map baseD2Map baseHeat baseHeatMass heatScale
      fun_prop
    filter_upwards with y
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc
      ‖heatD2Map t v (x - y)‖ * ‖u y‖ ≤
          (‖v‖ * heatD2Maj t (x - y)) * ‖u‖ :=
        mul_le_mul (heatD2Map_norm_le ht v (x - y))
          (u.norm_coe_le_norm y) (norm_nonneg _)
          (mul_nonneg (norm_nonneg v) (heatD2Maj_nonneg ht _))
      _ = ‖u‖ * (‖v‖ * heatD2Maj t (x - y)) := by ring
  unfold heatD2ConvolutionMap heatD2Convolution
  rw [ContinuousLinearMap.integral_apply hInt w]
  simp only [ContinuousLinearMap.smulRight_apply, heatD2Map_apply]
  change (∫ y : V, heatD2 t v w (x - y) • u y) =
    ∫ y : V, heatD2 t v w y • u (x - y)
  rw [← MeasureTheory.convolution_lsmul_swap]
  rfl

omit [CompleteSpace F] in
theorem heatD1Sup_hasFDerivAt {t : Real} (ht : 0 < t) (v : V)
    (u : BoundedContinuousFunction V F) (x : V) :
    HasFDerivAt (heatD1Sup t v u) (heatD2ConvolutionMap t v u x) x := by
  let G : V → V → F := fun z y => heatD1 t v (z - y) • u y
  let DG : V → V → V →L[Real] F := fun z y =>
    (heatD2Map t v (z - y)).smulRight (u y)
  let bound : V → Real := fun y =>
    ‖v‖ * ‖u‖ * heatD2LocalMajor (V := V) t x y
  have hs : Metric.ball x (heatScale t) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (heatScale_pos ht)
  have hGmeas : ∀ᶠ z in 𝓝 x,
      AEStronglyMeasurable (G z) (volume : Measure V) := by
    apply Filter.Eventually.of_forall
    intro z
    apply Continuous.aestronglyMeasurable
    unfold G heatD1 baseD1 baseHeat baseHeatMass heatScale
    fun_prop
  have hGint : Integrable (G x) := by
    refine (((heatD1_int (V := V) ht v).norm.comp_sub_left x).mul_const ‖u‖).mono'
      ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold G heatD1 baseD1 baseHeat baseHeatMass heatScale
      fun_prop
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y)
      (norm_nonneg (heatD1 t v (x - y)))
  have hDGmeas : AEStronglyMeasurable (DG x) (volume : Measure V) := by
    apply Continuous.aestronglyMeasurable
    unfold DG heatD2Map baseD2Map baseHeat baseHeatMass heatScale
    fun_prop
  have hbound : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (heatScale t),
      ‖DG z y‖ ≤ bound y := by
    apply Filter.Eventually.of_forall
    intro y z hz
    calc
      ‖DG z y‖ = ‖heatD2Map t v (z - y)‖ * ‖u y‖ := by
        unfold DG
        rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ (‖v‖ * heatD2Maj t (z - y)) * ‖u‖ :=
        mul_le_mul (heatD2Map_norm_le ht v (z - y))
          (u.norm_coe_le_norm y) (norm_nonneg _)
          (mul_nonneg (norm_nonneg v) (heatD2Maj_nonneg ht _))
      _ = ‖v‖ * ‖u‖ * heatD2Maj t (z - y) := by ring
      _ ≤ ‖v‖ * ‖u‖ * heatD2LocalMajor (V := V) t x y :=
        mul_le_mul_of_nonneg_left (heatD2Maj_le_localMajor ht x y hz)
          (mul_nonneg (norm_nonneg v) (norm_nonneg u))
      _ = bound y := rfl
  have hboundInt : Integrable bound :=
    (heatD2LocalMajor_int (V := V) ht x).const_mul (‖v‖ * ‖u‖)
  have hdiff : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x (heatScale t),
      HasFDerivAt (G · y) (DG z y) z := by
    apply Filter.Eventually.of_forall
    intro y z hz
    have hsub : HasFDerivAt (fun q : V => q - y)
        (ContinuousLinearMap.id Real V) z :=
      (hasFDerivAt_id z).sub_const y
    unfold G DG
    simpa using ((heatD1_hasFDeriv v (z - y)).comp z hsub).smul_const (u y)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound) hs hGmeas hGint hDGmeas
      hbound hboundInt hdiff
  have hfun : (fun z : V => ∫ y : V, G z y) = heatD1Sup t v u := by
    funext z
    unfold G heatD1Sup supKernel
    rw [← MeasureTheory.convolution_lsmul_swap]
    rfl
  rw [hfun] at h
  simpa only [DG, heatD2ConvolutionMap] using h

omit [CompleteSpace F] in
theorem heatSupHessian_apply {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F) (x w v : V) :
    heatSupHessian t u x w v = heatD2Convolution t v w u x := by
  let L : (V →L[Real] F) →L[Real] F :=
    (ContinuousLinearMap.apply Real F) v
  have heval := L.hasFDerivAt.comp x (heatSupGradient_hasFDerivAt ht u x)
  have hfun : (fun z : V => L (heatSupGradient t u z)) = heatD1Sup t v u := by
    funext z
    exact heatSupGradient_apply ht u z v
  have heval' : HasFDerivAt (heatD1Sup t v u)
      (L.comp (heatSupHessian t u x)) x := by
    rw [← hfun]
    exact heval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hraw := heatD1Sup_hasFDerivAt ht v u x
  have hmaps := heval'.unique hraw
  have happly := congrArg (fun A : V →L[Real] F => A w) hmaps
  simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    heatD2ConvolutionMap_apply ht] using happly

omit [CompleteSpace F] in
theorem heatSupHessian_eval_eq_heatD2ConvolutionMap {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F) (x v : V) :
    ((ContinuousLinearMap.apply Real F) v).comp (heatSupHessian t u x) =
      heatD2ConvolutionMap t v u x := by
  ext w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    heatSupHessian_apply ht, heatD2ConvolutionMap_apply ht]

end DifferentialGeometry.Analysis.Parabolic.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Regularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Realization.lean ======
section


noncomputable section

open MeasureTheory Real Set Filter
open scoped NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem heatSupGradient_norm_le {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F) (x : V) :
    ‖heatSupGradient t u x‖ ≤
      (heatScale t)⁻¹ * heatC1 V * ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (heatSupGradient t u x)
    (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (heatScale_pos ht).le)
        (heatC1_nonneg (V := V)))
      (norm_nonneg u))
  intro v
  rw [heatSupGradient_apply ht]
  exact (heatD1Sup_norm ht v u x).trans_eq (by ring)

omit [Nontrivial V] [CompleteSpace F] in
theorem heatSupHessian_norm_le {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F) (x : V) :
    ‖heatSupHessian t u x‖ ≤ t⁻¹ * heatC2 V * ‖u‖ := by
  cases subsingleton_or_nontrivial V with
  | inl h =>
    let := h
    have hz : heatSupHessian t u x = 0 := Subsingleton.elim _ _
    rw [hz, ContinuousLinearMap.opNorm_zero]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ht.le)
      (heatC2_nonneg (V := V))) (norm_nonneg u)
  | inr h =>
    let := h
    unfold heatSupHessian
    calc
      ‖∫ y : V, heatD2SmulRightMap t (x - y) (u y)‖ ≤
          ∫ y : V, heatD2Maj t (x - y) * ‖u‖ := by
        apply norm_integral_le_of_norm_le
          (((heatD2Maj_int (V := V) ht).comp_sub_left x).mul_const ‖u‖)
        filter_upwards with y
        exact (heatD2SmulRightMap_norm_le ht (x - y) (u y)).trans
          (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y) (heatD2Maj_nonneg ht _))
      _ = t⁻¹ * heatC2 V * ‖u‖ := by
        rw [integral_mul_const, integral_sub_left_eq_self, integral_heatD2Maj ht]

omit [Nontrivial V] [CompleteSpace F] in
theorem heatSupGradient_holderWith {alpha : NNReal} (halpha : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (u : BoundedContinuousFunction V F) :
    HolderWith
      ⟨(heatC2 V + 2 * heatC1 V) * ‖u‖ * t ^ (-(1 + (alpha : Real)) / 2), by
        have hC1 := heatC1_nonneg (V := V)
        have hC2 := heatC2_nonneg (V := V)
        positivity⟩ alpha (heatSupGradient t u) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    intro x y
    rw [Subsingleton.elim x y, edist_self]
    exact bot_le
  · let : Nontrivial V := hV
    have hC1 := heatC1_nonneg (V := V)
    have hC2 := heatC2_nonneg (V := V)
    let M : NNReal := ⟨(heatScale t)⁻¹ * heatC1 V * ‖u‖, by
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (heatScale_pos ht).le) hC1)
        (norm_nonneg u)⟩
    let L : NNReal := ⟨t⁻¹ * heatC2 V * ‖u‖, by positivity⟩
    let epsilon : NNReal := ⟨heatScale t, (heatScale_pos ht).le⟩
    have hlip : LipschitzWith L (heatSupGradient t u) := by
      apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := Real)
      · exact fun x => (heatSupGradient_hasFDerivAt ht u x).differentiableAt
      · intro x
        rw [(heatSupGradient_hasFDerivAt ht u x).fderiv]
        exact_mod_cast heatSupHessian_norm_le ht u x
    have hh := holderWith_restrict_of_norm_le_of_lipschitzOnWith
      (s := (Set.univ : Set V)) (M := M) (epsilon := epsilon)
      (show 0 < epsilon from heatScale_pos ht) halpha
      (fun x _ => heatSupGradient_norm_le ht u x) hlip.lipschitzOnWith
    have hh' := holderOnWith_univ.mp (HolderWith.restrict_iff.mp hh)
    have he1 : t⁻¹ * (heatScale t) ^ (1 - (alpha : Real)) =
        t ^ (-(1 + (alpha : Real)) / 2) := by
      unfold heatScale
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one,
        ← Real.rpow_add ht]
      congr 1
      ring
    have he2 : (heatScale t)⁻¹ / (heatScale t) ^ (alpha : Real) =
        t ^ (-(1 + (alpha : Real)) / 2) := by
      unfold heatScale
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul ht.le,
        ← Real.rpow_mul ht.le, ← Real.rpow_sub ht]
      congr 1
      ring
    apply hh'.mono
    change ((L * epsilon ^ ((1 : NNReal) - alpha : Real) +
      2 * M / epsilon ^ (alpha : Real) : NNReal) : Real) ≤
        (heatC2 V + 2 * heatC1 V) * ‖u‖ * t ^ (-(1 + (alpha : Real)) / 2)
    apply le_of_eq
    symm
    change _ = (t⁻¹ * heatC2 V * ‖u‖) * (heatScale t) ^ (1 - (alpha : Real)) +
      (2 * ((heatScale t)⁻¹ * heatC1 V * ‖u‖)) / (heatScale t) ^ (alpha : Real)
    calc
      (heatC2 V + 2 * heatC1 V) * ‖u‖ * t ^ (-(1 + (alpha : Real)) / 2) =
          heatC2 V * ‖u‖ * (t⁻¹ * (heatScale t) ^ (1 - (alpha : Real))) +
          2 * heatC1 V * ‖u‖ * ((heatScale t)⁻¹ / (heatScale t) ^ (alpha : Real)) := by
        rw [he1, he2]
        ring
      _ = _ := by ring

theorem heatSupHessian_norm_le_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {u : BoundedContinuousFunction V F}
    (hu : HolderWith K alpha u) (x : V) :
    ‖heatSupHessian t u x‖ ≤
      (K : Real) * holderHeatScale alpha t * heatC2Holder (V := V) alpha := by
  let C : Real :=
    (K : Real) * holderHeatScale alpha t * heatC2Holder (V := V) alpha
  have hC : 0 ≤ C := by
    unfold C
    exact mul_nonneg
      (mul_nonneg K.coe_nonneg (Real.rpow_nonneg (le_of_lt ht) _))
      (heatC2Holder_nonneg (V := V) alpha)
  apply ContinuousLinearMap.opNorm_le_bound (heatSupHessian t u x) hC
  intro w
  apply ContinuousLinearMap.opNorm_le_bound (heatSupHessian t u x w)
    (mul_nonneg hC (norm_nonneg w))
  intro v
  rw [heatSupHessian_apply ht,
    heatD2Convolution_eq_cancel_of_holder halpha0 halpha1 ht hu]
  exact (heatD2Cancel_norm_of_holder halpha1 ht hu v w x).trans_eq (by
    unfold C
    ring)

theorem heatD2ConvolutionMap_norm_le_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (v : V)
    {u : BoundedContinuousFunction V F} (hu : HolderWith K alpha u) (x : V) :
    ‖heatD2ConvolutionMap t v u x‖ ≤
      ‖v‖ * (K : Real) * holderHeatScale alpha t *
        heatC2Holder (V := V) alpha := by
  let C : Real :=
    ‖v‖ * (K : Real) * holderHeatScale alpha t * heatC2Holder (V := V) alpha
  have hC : 0 ≤ C := by
    unfold C
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (norm_nonneg v) K.coe_nonneg)
        (Real.rpow_nonneg (le_of_lt ht) _))
      (heatC2Holder_nonneg (V := V) alpha)
  apply ContinuousLinearMap.opNorm_le_bound (heatD2ConvolutionMap t v u x) hC
  intro w
  rw [heatD2ConvolutionMap_apply ht,
    heatD2Convolution_eq_cancel_of_holder halpha0 halpha1 ht hu]
  exact (heatD2Cancel_norm_of_holder halpha1 ht hu v w x).trans_eq (by
    unfold C
    ring)

def heatDuhamelGradientMap (t : Real)
    (f : Real → BoundedContinuousFunction V F) (x : V) : V →L[Real] F :=
  ∫ s : Real in 0..t, heatSupGradient (t - s) (f s) x

def heatDuhamelGradientMajor (B : NNReal) (t s : Real) : Real :=
  (B : Real) * heatC1 V * heatScale12 (t - s)

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem heatDuhamelGradientMajor_intble {t : Real} (B : NNReal) :
    IntervalIntegrable (heatDuhamelGradientMajor (V := V) B t) volume 0 t :=
  (scale12_intble).const_mul ((B : Real) * heatC1 V)

omit [CompleteSpace F] in
theorem heatDuhamel_hasFDerivAt {t : Real} (ht : 0 < t) {B : NNReal}
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (hmeas0 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSup (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (x : V) :
    HasFDerivAt (heatDuhamel t f) (heatDuhamelGradientMap t f x) x := by
  let G : V → Real → F := fun z s => heatSup (t - s) (f s) z
  let DG : V → Real → V →L[Real] F := fun z s =>
    heatSupGradient (t - s) (f s) z
  let bound : Real → Real := heatDuhamelGradientMajor (V := V) B t
  have hGmeas : ∀ᶠ z in 𝓝 x,
      AEStronglyMeasurable (G z) (volume.restrict (uIoc (0 : Real) t)) := by
    apply Filter.Eventually.of_forall
    exact hmeas0
  have hGint : IntervalIntegrable (G x) volume 0 t :=
    heatDuhamel_int ht f hf x (hmeas0 x)
  have hDGmeas : AEStronglyMeasurable (DG x)
      (volume.restrict (uIoc (0 : Real) t)) := hmeas1 x
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  have hbound : ∀ᵐ s ∂(volume : Measure Real), s ∈ uIoc (0 : Real) t →
      ∀ z ∈ (Set.univ : Set V), ‖DG z s‖ ≤ bound s := by
    filter_upwards [hne] with s hst
    intro hs z hz
    rw [uIoc_of_le ht.le] at hs
    have hpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    calc
      ‖DG z s‖ ≤ (heatScale (t - s))⁻¹ * heatC1 V * ‖f s‖ := by
        unfold DG
        exact heatSupGradient_norm_le hpos (f s) z
      _ ≤ (heatScale (t - s))⁻¹ * heatC1 V * (B : Real) := by
        exact mul_le_mul_of_nonneg_left (hf s ⟨hs.1.le, hs.2⟩)
          (mul_nonneg (inv_nonneg.mpr (heatScale_pos hpos).le)
            (heatC1_nonneg (V := V)))
      _ = bound s := by
        rw [← heatScale12_eq hpos]
        unfold bound heatDuhamelGradientMajor
        ring
  have hdiff : ∀ᵐ s ∂(volume : Measure Real), s ∈ uIoc (0 : Real) t →
      ∀ z ∈ (Set.univ : Set V), HasFDerivAt (G · s) (DG z s) z := by
    filter_upwards [hne] with s hst
    intro hs z hz
    rw [uIoc_of_le ht.le] at hs
    have hpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    unfold G DG
    exact heatSup_hasFDerivAt hpos (f s) z
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound) (s := (Set.univ : Set V))
      univ_mem hGmeas hGint hDGmeas hbound
      (heatDuhamelGradientMajor_intble (V := V) B) hdiff
  change HasFDerivAt
    (fun z : V => ∫ s : Real in 0..t, heatSup (t - s) (f s) z)
    (∫ s : Real in 0..t, heatSupGradient (t - s) (f s) x) x
  exact h

omit [CompleteSpace F] in
theorem heatDuhamelGradient_int {t : Real} (ht : 0 < t) {B : NNReal}
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B) (x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) x)
      (volume.restrict (uIoc (0 : Real) t))) :
    IntervalIntegrable
      (fun s : Real => heatSupGradient (t - s) (f s) x) volume 0 t := by
  apply (heatDuhamelGradientMajor_intble (V := V) B).mono_fun' hmeas
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := uIoc (0 : Real) t) hne] with s hs hst
  rw [uIoc_of_le ht.le] at hs
  have hpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  calc
    ‖heatSupGradient (t - s) (f s) x‖ ≤
        (heatScale (t - s))⁻¹ * heatC1 V * ‖f s‖ :=
      heatSupGradient_norm_le hpos (f s) x
    _ ≤ (heatScale (t - s))⁻¹ * heatC1 V * (B : Real) :=
      mul_le_mul_of_nonneg_left (hf s ⟨hs.1.le, hs.2⟩)
        (mul_nonneg (inv_nonneg.mpr (heatScale_pos hpos).le)
          (heatC1_nonneg (V := V)))
    _ = heatDuhamelGradientMajor (V := V) B t s := by
      rw [← heatScale12_eq hpos]
      unfold heatDuhamelGradientMajor
      ring

omit [Nontrivial V] [CompleteSpace F] in
theorem heatDuhamelGradientMap_norm_sub_le {alpha B : NNReal}
    (halpha : alpha < 1) {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (hmeas : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t))) (x y : V) :
    ‖heatDuhamelGradientMap t f x - heatDuhamelGradientMap t f y‖ ≤
      ((2 / (1 - (alpha : Real))) * (heatC2 V + 2 * heatC1 V) * B *
        t ^ ((1 - (alpha : Real)) / 2)) * ‖x - y‖ ^ (alpha : Real) := by
  have ha : (alpha : Real) < 1 := by exact_mod_cast halpha
  have hC1 := heatC1_nonneg (V := V)
  have hC2 := heatC2_nonneg (V := V)
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    rw [Subsingleton.elim x y, sub_self, norm_zero]
    positivity
  · let : Nontrivial V := hV
    let beta : NNReal := 1 - alpha
    have hb : 0 < beta := tsub_pos_iff_lt.mpr halpha
    have hbval : (beta : Real) = 1 - (alpha : Real) := by
      simp only [beta, NNReal.coe_sub halpha.le, NNReal.coe_one]
    have hscale (s : Real) : holderHeatScale beta s =
        s ^ (-(1 + (alpha : Real)) / 2) := by
      unfold holderHeatScale
      rw [hbval]
      congr 1
      ring
    let A : Real := (heatC2 V + 2 * heatC1 V) * B * ‖x - y‖ ^ (alpha : Real)
    have hint : IntervalIntegrable
        (fun s : Real => A * holderHeatScale beta (t - s)) volume 0 t :=
      (holderHeatScale_intble hb).const_mul A
    have hn : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
      simp [ae_iff, measure_singleton]
    have hbound : ∀ᵐ s ∂(volume : Measure Real), s ∈ Ioc (0 : Real) t →
        ‖heatSupGradient (t - s) (f s) x - heatSupGradient (t - s) (f s) y‖ ≤
          A * holderHeatScale beta (t - s) := by
      filter_upwards [hn] with s hs
      intro hst
      have hp : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hst.2 hs)
      have hh := (heatSupGradient_holderWith halpha.le hp (f s)).dist_le x y
      rw [dist_eq_norm, dist_eq_norm] at hh
      calc
        ‖heatSupGradient (t - s) (f s) x - heatSupGradient (t - s) (f s) y‖ ≤
            ((heatC2 V + 2 * heatC1 V) * ‖f s‖ *
              (t - s) ^ (-(1 + (alpha : Real)) / 2)) * ‖x - y‖ ^ (alpha : Real) := hh
        _ ≤ ((heatC2 V + 2 * heatC1 V) * B *
              (t - s) ^ (-(1 + (alpha : Real)) / 2)) * ‖x - y‖ ^ (alpha : Real) := by
          gcongr
          exact hf s ⟨hst.1.le, hst.2⟩
        _ = A * holderHeatScale beta (t - s) := by rw [hscale]; dsimp [A]; ring
    unfold heatDuhamelGradientMap
    rw [← intervalIntegral.integral_sub
      (heatDuhamelGradient_int ht f hf x (hmeas x))
      (heatDuhamelGradient_int ht f hf y (hmeas y))]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.le hbound hint).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, timeHolderHeatScale_int hb, hbval]
    dsimp [A]
    ring

omit [CompleteSpace F] in
theorem heatDuhamelGradientMap_apply {t : Real} (ht : 0 < t) {B : NNReal}
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) x)
      (volume.restrict (uIoc (0 : Real) t)))
    (v : V) :
    heatDuhamelGradientMap t f x v = heatD1Duhamel t v f x := by
  have hInt := heatDuhamelGradient_int (V := V) ht f hf x hmeas
  unfold heatDuhamelGradientMap heatD1Duhamel
  rw [ContinuousLinearMap.intervalIntegral_apply hInt v]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hst
  intro hs
  rw [uIoc_of_le ht.le] at hs
  exact heatSupGradient_apply
    (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) (f s) x v

def heatDuhamelHessian (t : Real)
    (f : Real → BoundedContinuousFunction V F) (x : V) :
    V →L[Real] (V →L[Real] F) :=
  ∫ s : Real in 0..t, heatSupHessian (t - s) (f s) x

def heatDuhamelHessianMajor (alpha K : NNReal) (t s : Real) : Real :=
  (K : Real) * heatC2Holder (V := V) alpha * holderHeatScale alpha (t - s)

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem heatDuhamelHessianMajor_intble {alpha : NNReal} (halpha : 0 < alpha)
    {t : Real} (K : NNReal) :
    IntervalIntegrable (heatDuhamelHessianMajor (V := V) alpha K t) volume 0 t :=
  (holderHeatScale_intble halpha).const_mul
    ((K : Real) * heatC2Holder (V := V) alpha)

theorem heatDuhamelGradientMap_hasFDerivAt
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupHessian (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (x : V) :
    HasFDerivAt (heatDuhamelGradientMap t f) (heatDuhamelHessian t f x) x := by
  let G : V → Real → V →L[Real] F := fun z s =>
    heatSupGradient (t - s) (f s) z
  let DG : V → Real → V →L[Real] (V →L[Real] F) := fun z s =>
    heatSupHessian (t - s) (f s) z
  let bound : Real → Real := heatDuhamelHessianMajor (V := V) alpha K t
  have hGmeas : ∀ᶠ z in 𝓝 x,
      AEStronglyMeasurable (G z) (volume.restrict (uIoc (0 : Real) t)) := by
    apply Filter.Eventually.of_forall
    exact hmeas1
  have hGint : IntervalIntegrable (G x) volume 0 t :=
    heatDuhamelGradient_int ht f hbound x (hmeas1 x)
  have hDGmeas : AEStronglyMeasurable (DG x)
      (volume.restrict (uIoc (0 : Real) t)) := hmeas2 x
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  have hmajor : ∀ᵐ s ∂(volume : Measure Real), s ∈ uIoc (0 : Real) t →
      ∀ z ∈ (Set.univ : Set V), ‖DG z s‖ ≤ bound s := by
    filter_upwards [hne] with s hst
    intro hs z hz
    rw [uIoc_of_le ht.le] at hs
    have hpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    calc
      ‖DG z s‖ ≤ (K : Real) * holderHeatScale alpha (t - s) *
          heatC2Holder (V := V) alpha := by
        unfold DG
        exact heatSupHessian_norm_le_of_holder halpha0 halpha1 hpos
          (hf s ⟨hs.1.le, hs.2⟩) z
      _ = bound s := by
        unfold bound heatDuhamelHessianMajor
        ring
  have hdiff : ∀ᵐ s ∂(volume : Measure Real), s ∈ uIoc (0 : Real) t →
      ∀ z ∈ (Set.univ : Set V), HasFDerivAt (G · s) (DG z s) z := by
    filter_upwards [hne] with s hst
    intro hs z hz
    rw [uIoc_of_le ht.le] at hs
    have hpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    unfold G DG
    exact heatSupGradient_hasFDerivAt hpos (f s) z
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound) (s := (Set.univ : Set V))
      univ_mem hGmeas hGint hDGmeas hmajor
      (heatDuhamelHessianMajor_intble (V := V) halpha0 K) hdiff
  change HasFDerivAt
    (fun z : V => ∫ s : Real in 0..t, heatSupGradient (t - s) (f s) z)
    (∫ s : Real in 0..t, heatSupHessian (t - s) (f s) x) x
  exact h

def heatD2DuhamelMap (t : Real) (v : V)
    (f : Real → BoundedContinuousFunction V F) (x : V) : V →L[Real] F :=
  ∫ s : Real in 0..t, heatD2ConvolutionMap (t - s) v (f s) x

def heatD2DuhamelMapMajor (alpha K : NNReal) (v : V) (t s : Real) : Real :=
  ‖v‖ * (K : Real) * heatC2Holder (V := V) alpha *
    holderHeatScale alpha (t - s)

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem heatD2DuhamelMapMajor_intble {alpha : NNReal} (halpha : 0 < alpha)
    {t : Real} (K : NNReal) (v : V) :
    IntervalIntegrable (heatD2DuhamelMapMajor (V := V) alpha K v t) volume 0 t :=
  (holderHeatScale_intble halpha).const_mul
    (‖v‖ * (K : Real) * heatC2Holder (V := V) alpha)

theorem heatD2DuhamelMap_int
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (v x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : Real => heatD2ConvolutionMap (t - s) v (f s) x)
      (volume.restrict (uIoc (0 : Real) t))) :
    IntervalIntegrable
      (fun s : Real => heatD2ConvolutionMap (t - s) v (f s) x) volume 0 t := by
  apply (heatD2DuhamelMapMajor_intble (V := V) halpha0 K v).mono_fun' hmeas
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := uIoc (0 : Real) t) hne] with s hs hst
  rw [uIoc_of_le ht.le] at hs
  have hpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  calc
    ‖heatD2ConvolutionMap (t - s) v (f s) x‖ ≤
        ‖v‖ * (K : Real) * holderHeatScale alpha (t - s) *
          heatC2Holder (V := V) alpha :=
      heatD2ConvolutionMap_norm_le_of_holder halpha0 halpha1 hpos v
        (hf s ⟨hs.1.le, hs.2⟩) x
    _ = heatD2DuhamelMapMajor (V := V) alpha K v t s := by
      unfold heatD2DuhamelMapMajor
      ring

theorem heatD2DuhamelMap_apply
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (v x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : Real => heatD2ConvolutionMap (t - s) v (f s) x)
      (volume.restrict (uIoc (0 : Real) t)))
    (w : V) :
    heatD2DuhamelMap t v f x w = heatD2Duhamel t v w (fun s => f s) x := by
  have hInt := heatD2DuhamelMap_int halpha0 halpha1 ht f hf v x hmeas
  unfold heatD2DuhamelMap heatD2Duhamel
  rw [ContinuousLinearMap.intervalIntegral_apply hInt w]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hst
  intro hs
  rw [uIoc_of_le ht.le] at hs
  exact heatD2ConvolutionMap_apply (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) v (f s) x w

theorem heatD1Duhamel_hasFDerivAt
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (v : V)
    (hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatD1Sup (t - s) v (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatD2ConvolutionMap (t - s) v (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (x : V) :
    HasFDerivAt (heatD1Duhamel t v f) (heatD2DuhamelMap t v f x) x := by
  let G : V → Real → F := fun z s => heatD1Sup (t - s) v (f s) z
  let DG : V → Real → V →L[Real] F := fun z s =>
    heatD2ConvolutionMap (t - s) v (f s) z
  let bound : Real → Real := heatD2DuhamelMapMajor (V := V) alpha K v t
  have hGmeas : ∀ᶠ z in 𝓝 x,
      AEStronglyMeasurable (G z) (volume.restrict (uIoc (0 : Real) t)) := by
    apply Filter.Eventually.of_forall
    exact hmeas1
  have hGint : IntervalIntegrable (G x) volume 0 t :=
    heatD1Duhamel_int ht f hbound v x (hmeas1 x)
  have hDGmeas : AEStronglyMeasurable (DG x)
      (volume.restrict (uIoc (0 : Real) t)) := hmeas2 x
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  have hmajor : ∀ᵐ s ∂(volume : Measure Real), s ∈ uIoc (0 : Real) t →
      ∀ z ∈ (Set.univ : Set V), ‖DG z s‖ ≤ bound s := by
    filter_upwards [hne] with s hst
    intro hs z hz
    rw [uIoc_of_le ht.le] at hs
    have hpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    calc
      ‖DG z s‖ ≤ ‖v‖ * (K : Real) * holderHeatScale alpha (t - s) *
          heatC2Holder (V := V) alpha := by
        unfold DG
        exact heatD2ConvolutionMap_norm_le_of_holder halpha0 halpha1 hpos v
          (hf s ⟨hs.1.le, hs.2⟩) z
      _ = bound s := by
        unfold bound heatD2DuhamelMapMajor
        ring
  have hdiff : ∀ᵐ s ∂(volume : Measure Real), s ∈ uIoc (0 : Real) t →
      ∀ z ∈ (Set.univ : Set V), HasFDerivAt (G · s) (DG z s) z := by
    filter_upwards [hne] with s hst
    intro hs z hz
    rw [uIoc_of_le ht.le] at hs
    have hpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    unfold G DG
    exact heatD1Sup_hasFDerivAt hpos v (f s) z
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound) (s := (Set.univ : Set V))
      univ_mem hGmeas hGint hDGmeas hmajor
      (heatD2DuhamelMapMajor_intble (V := V) halpha0 K v) hdiff
  change HasFDerivAt
    (fun z : V => ∫ s : Real in 0..t, heatD1Sup (t - s) v (f s) z)
    (∫ s : Real in 0..t, heatD2ConvolutionMap (t - s) v (f s) x) x
  exact h

omit [CompleteSpace F] in
private theorem heatD1Sup_time_aestronglyMeasurable
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hmeas : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (v z : V) :
    AEStronglyMeasurable
      (fun s : Real => heatD1Sup (t - s) v (f s) z)
      (volume.restrict (uIoc (0 : Real) t)) := by
  have hcomp := ((ContinuousLinearMap.apply Real F) v).continuous
    |>.comp_aestronglyMeasurable (hmeas z)
  apply hcomp.congr
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := uIoc (0 : Real) t) hne] with s hs hst
  rw [uIoc_of_le ht.le] at hs
  exact heatSupGradient_apply
    (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) (f s) z v

omit [CompleteSpace F] in
private theorem heatD2ConvolutionMap_time_aestronglyMeasurable
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hmeas : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupHessian (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (v z : V) :
    AEStronglyMeasurable
      (fun s : Real => heatD2ConvolutionMap (t - s) v (f s) z)
      (volume.restrict (uIoc (0 : Real) t)) := by
  let L : (V →L[Real] (V →L[Real] F)) →L[Real] (V →L[Real] F) :=
    ContinuousLinearMap.compL Real V (V →L[Real] F) F
      ((ContinuousLinearMap.apply Real F) v)
  have hcomp := L.continuous.comp_aestronglyMeasurable (hmeas z)
  apply hcomp.congr
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := uIoc (0 : Real) t) hne] with s hs hst
  rw [uIoc_of_le ht.le] at hs
  unfold L
  rw [ContinuousLinearMap.compL_apply]
  exact heatSupHessian_eval_eq_heatD2ConvolutionMap
    (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) (f s) z v

omit [CompleteSpace F] in
theorem heatD2Convolution_time_aestronglyMeasurable
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hmeas : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupHessian (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (v w z : V) :
    AEStronglyMeasurable
      (fun s : Real => heatD2Convolution (t - s) v w (f s) z)
      (volume.restrict (uIoc (0 : Real) t)) := by
  have hcomp := ((ContinuousLinearMap.apply Real F) w).continuous
    |>.comp_aestronglyMeasurable
      (heatD2ConvolutionMap_time_aestronglyMeasurable ht f hmeas v z)
  apply hcomp.congr
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := uIoc (0 : Real) t) hne] with s hs hst
  rw [uIoc_of_le ht.le] at hs
  exact heatD2ConvolutionMap_apply
    (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) v (f s) z w

theorem heatDuhamelHessian_apply
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupHessian (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (x w v : V) :
    heatDuhamelHessian t f x w v =
      heatD2Duhamel t v w (fun s => f s) x := by
  let L : (V →L[Real] F) →L[Real] F :=
    (ContinuousLinearMap.apply Real F) v
  have heval := L.hasFDerivAt.comp x
    (heatDuhamelGradientMap_hasFDerivAt halpha0 halpha1 ht f hbound hf
      hmeas1 hmeas2 x)
  have hfun : (fun z : V => L (heatDuhamelGradientMap t f z)) =
      heatD1Duhamel t v f := by
    funext z
    exact heatDuhamelGradientMap_apply ht f hbound z (hmeas1 z) v
  have heval' : HasFDerivAt (heatD1Duhamel t v f)
      (L.comp (heatDuhamelHessian t f x)) x := by
    rw [← hfun]
    exact heval.congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun _ => rfl
  have hraw := heatD1Duhamel_hasFDerivAt halpha0 halpha1 ht f hbound hf v
    (heatD1Sup_time_aestronglyMeasurable ht f hmeas1 v)
    (heatD2ConvolutionMap_time_aestronglyMeasurable ht f hmeas2 v) x
  have hmaps := heval'.unique hraw
  have happly := congrArg (fun A : V →L[Real] F => A w) hmaps
  simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    heatD2DuhamelMap_apply halpha0 halpha1 ht f hf v x
      (heatD2ConvolutionMap_time_aestronglyMeasurable ht f hmeas2 v x)] using happly

theorem heatDuhamel_iteratedFDeriv_two_apply
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (hmeas0 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSup (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupHessian (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (x : V) (m : Fin 2 → V) :
    iteratedFDeriv Real 2 (heatDuhamel t f) x m =
      heatD2Duhamel t (m 1) (m 0) (fun s => f s) x := by
  rw [iteratedFDeriv_two_apply]
  have hgrad : fderiv Real (heatDuhamel t f) = heatDuhamelGradientMap t f := by
    funext z
    exact (heatDuhamel_hasFDerivAt ht f hbound hmeas0 hmeas1 z).fderiv
  rw [hgrad,
    (heatDuhamelGradientMap_hasFDerivAt halpha0 halpha1 ht f hbound hf
      hmeas1 hmeas2 x).fderiv]
  exact heatDuhamelHessian_apply halpha0 halpha1 ht f hbound hf hmeas1 hmeas2
    x (m 0) (m 1)

theorem heatDuhamel_hessianCurryEquiv_iteratedFDeriv_two
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (hmeas0 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real ↦ heatSup (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real ↦ heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real ↦ heatSupHessian (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (x : V) :
    hessianCurryEquiv V F (iteratedFDeriv Real 2 (heatDuhamel t f) x) =
      heatDuhamelHessian t f x := by
  have hgrad : fderiv Real (heatDuhamel t f) = heatDuhamelGradientMap t f := by
    funext z
    exact (heatDuhamel_hasFDerivAt ht f hbound hmeas0 hmeas1 z).fderiv
  ext v w
  simp only [hessianCurryEquiv, LinearIsometryEquiv.trans_apply,
    continuousMultilinearCurryFin1_apply,
    continuousMultilinearCurryRightEquiv_apply', iteratedFDeriv_two_apply]
  rw [hgrad,
    (heatDuhamelGradientMap_hasFDerivAt halpha0 halpha1 ht f hbound hf
      hmeas1 hmeas2 x).fderiv]
  rfl

theorem heatDuhamel_parabolicSpatialJet_two
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (hmeas0 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSup (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupHessian (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (x : V) (m : Fin 2 → V) :
    parabolicSpatialJet 2 (fun r : Real => heatDuhamel r f)
        (parabolicPoint t x) m =
      heatD2Duhamel t (m 0) (m 1) (fun s => f s) x := by
  unfold parabolicSpatialJet
  simp only [parabolicPoint_time, parabolicPoint_space]
  rw [heatDuhamel_iteratedFDeriv_two_apply halpha0 halpha1 ht f hbound hf
    hmeas0 hmeas1 hmeas2]
  exact heatD2Duhamel_comm t (m 1) (m 0) (fun s => f s) x

end DifferentialGeometry.Analysis.Parabolic.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Realization.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/Schauder/ThirdDerivative.lean ======
section


noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def baseD3Holder (alpha : NNReal) (x : V) : Real :=
  ‖x‖ ^ (alpha : Real) * baseD3Maj x

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem baseD3Holder_nonneg (alpha : NNReal) (x : V) :
    0 ≤ baseD3Holder alpha x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (baseD3Maj_nonneg x)

theorem baseD3Holder_int {alpha : NNReal} (halpha : alpha ≤ 1) :
    Integrable (baseD3Holder alpha : V → Real) := by
  have hfirst : Integrable (fun x : V => ‖x‖ * baseD3Maj x) := by
    have h4 := (gaussMoment_int (V := V) 4
      (by positivity : (0 : Real) < (4 : Real)⁻¹)).const_mul
        ((8 : Real)⁻¹ * (baseHeatMass V)⁻¹)
    have h2 := (gaussMoment_int (V := V) 2
      (by positivity : (0 : Real) < (4 : Real)⁻¹)).const_mul
        ((3 / 4 : Real) * (baseHeatMass V)⁻¹)
    have heq : (fun x : V => ‖x‖ * baseD3Maj x) = fun x : V =>
        ((8 : Real)⁻¹ * (baseHeatMass V)⁻¹) *
            (‖x‖ ^ 4 * Real.exp (-(4 : Real)⁻¹ * ‖x‖ ^ 2)) +
          ((3 / 4 : Real) * (baseHeatMass V)⁻¹) *
            (‖x‖ ^ 2 * Real.exp (-(4 : Real)⁻¹ * ‖x‖ ^ 2)) := by
      funext x
      unfold baseD3Maj baseHeat
      ring
    rw [heq]
    exact h4.add h2
  have hmajor : Integrable (fun x : V => (1 + ‖x‖) * baseD3Maj x) := by
    have h := (baseD3Maj_int (V := V)).add hfirst
    have heq : (fun x : V => (1 + ‖x‖) * baseD3Maj x) =
        fun x : V => baseD3Maj x + ‖x‖ * baseD3Maj x := by
      funext x
      ring
    rw [heq]
    exact h
  refine hmajor.mono' ?_ ?_
  · have hpow : Continuous (fun x : V => ‖x‖ ^ (alpha : Real)) :=
      continuous_norm.rpow_const (fun _ => Or.inr alpha.coe_nonneg)
    have hmaj : Continuous (baseD3Maj : V → Real) := by
      unfold baseD3Maj baseHeat baseHeatMass
      fun_prop
    exact (hpow.mul hmaj).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (baseD3Holder_nonneg alpha x)]
  have hrpow : ‖x‖ ^ (alpha : Real) ≤ 1 + ‖x‖ := by
    by_cases hx : ‖x‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg x) hx alpha.coe_nonneg).trans
        (le_add_of_nonneg_right (norm_nonneg x))
    · have hx' : 1 ≤ ‖x‖ := le_of_not_ge hx
      exact (Real.rpow_le_self_of_one_le hx' (by exact_mod_cast halpha)).trans
        (le_add_of_nonneg_left zero_le_one)
  exact mul_le_mul_of_nonneg_right hrpow (baseD3Maj_nonneg x)

def heatC3Holder (alpha : NNReal) : Real :=
  ∫ x : V, baseD3Holder alpha x

omit [Nontrivial V] in
theorem heatC3Holder_nonneg (alpha : NNReal) : 0 ≤ heatC3Holder (V := V) alpha :=
  integral_nonneg (baseD3Holder_nonneg alpha)

def heatD3Holder (alpha : NNReal) (t : Real) (x : V) : Real :=
  ((heatScale t) ^ Module.finrank Real V)⁻¹ * (heatScale t)⁻¹ *
      (heatScale t)⁻¹ * (heatScale t)⁻¹ *
      (heatScale t) ^ (alpha : Real) *
        baseD3Holder alpha ((heatScale t)⁻¹ • x)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem heatD3Holder_nonneg (alpha : NNReal) {t : Real} (ht : 0 < t) (x : V) :
    0 ≤ heatD3Holder alpha t x := by
  unfold heatD3Holder
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht).le _))
            (inv_nonneg.mpr (heatScale_pos ht).le))
          (inv_nonneg.mpr (heatScale_pos ht).le))
        (inv_nonneg.mpr (heatScale_pos ht).le))
      (Real.rpow_nonneg (heatScale_pos ht).le _))
    (baseD3Holder_nonneg alpha _)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem heatD3Holder_eq (alpha : NNReal) {t : Real} (ht : 0 < t) (x : V) :
    heatD3Holder alpha t x = ‖x‖ ^ (alpha : Real) * heatD3Maj t x := by
  have hr : 0 < heatScale t := heatScale_pos ht
  have hx : x = heatScale t • ((heatScale t)⁻¹ • x) := by
    simp [hr.ne']
  have hrpow : ‖x‖ ^ (alpha : Real) =
      (heatScale t) ^ (alpha : Real) *
        ‖(heatScale t)⁻¹ • x‖ ^ (alpha : Real) := by
    calc
      ‖x‖ ^ (alpha : Real) =
          ‖heatScale t • ((heatScale t)⁻¹ • x)‖ ^ (alpha : Real) :=
        congrArg (fun z : V => ‖z‖ ^ (alpha : Real)) hx
      _ = (heatScale t * ‖(heatScale t)⁻¹ • x‖) ^ (alpha : Real) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ = (heatScale t) ^ (alpha : Real) *
          ‖(heatScale t)⁻¹ • x‖ ^ (alpha : Real) :=
        Real.mul_rpow hr.le (norm_nonneg _)
  unfold heatD3Holder heatD3Maj baseD3Holder
  rw [hrpow]
  ring

theorem heatD3Holder_int {alpha : NNReal} (halpha : alpha ≤ 1)
    {t : Real} (ht : 0 < t) :
    Integrable (heatD3Holder (V := V) alpha t) := by
  unfold heatD3Holder
  exact (baseD3Holder_int (V := V) halpha).comp_smul
    (inv_ne_zero (heatScale_pos ht).ne') |>.const_mul _

omit [Nontrivial V] in
theorem integral_heatD3Holder (alpha : NNReal) {t : Real} (ht : 0 < t) :
    ∫ x : V, heatD3Holder alpha t x =
      t⁻¹ * (heatScale t)⁻¹ * (heatScale t) ^ (alpha : Real) *
        heatC3Holder (V := V) alpha := by
  have hr : 0 < heatScale t := heatScale_pos ht
  have hsquare : heatScale t ^ 2 = t := by
    simpa [heatScale] using Real.sq_sqrt ht.le
  have hscale : (heatScale t)⁻¹ * (heatScale t)⁻¹ = t⁻¹ := by
    field_simp [hr.ne', ht.ne']
    nlinarith [hsquare]
  unfold heatD3Holder heatC3Holder
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg
      (volume : Measure V) (baseD3Holder alpha) hr.le]
  simp only [smul_eq_mul]
  calc
    (heatScale t ^ Module.finrank Real V)⁻¹ * (heatScale t)⁻¹ *
          (heatScale t)⁻¹ * (heatScale t)⁻¹ *
          heatScale t ^ (alpha : Real) *
          (heatScale t ^ Module.finrank Real V *
            ∫ x : V, baseD3Holder alpha x) =
        ((heatScale t)⁻¹ * (heatScale t)⁻¹) * (heatScale t)⁻¹ *
          heatScale t ^ (alpha : Real) *
            ∫ x : V, baseD3Holder alpha x := by
      field_simp [hr.ne']
    _ = t⁻¹ * (heatScale t)⁻¹ * (heatScale t) ^ (alpha : Real) *
        ∫ x : V, baseD3Holder alpha x := by rw [hscale]

def holderThirdHeatScale (alpha : NNReal) (t : Real) : Real :=
  t ^ ((alpha : Real) / 2 - 3 / 2)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem holderThirdHeatScale_eq (alpha : NNReal) {t : Real} (ht : 0 < t) :
    t⁻¹ * (heatScale t)⁻¹ * (heatScale t) ^ (alpha : Real) =
      holderThirdHeatScale alpha t := by
  unfold holderThirdHeatScale heatScale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one,
    ← Real.rpow_neg_one, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
    ← Real.rpow_add ht, ← Real.rpow_add ht]
  congr 1
  ring

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem heatD3_holder_bound (alpha : NNReal) {t : Real} (ht : 0 < t)
    (u v w x : V) :
    ‖heatD3 t u v w x‖ * ‖x‖ ^ (alpha : Real) ≤
      ‖u‖ * ‖v‖ * ‖w‖ * heatD3Holder alpha t x := by
  rw [heatD3Holder_eq alpha ht]
  calc
    ‖heatD3 t u v w x‖ * ‖x‖ ^ (alpha : Real) ≤
        (‖u‖ * ‖v‖ * ‖w‖ * heatD3Maj t x) *
          ‖x‖ ^ (alpha : Real) :=
      mul_le_mul_of_nonneg_right (heatD3_bound ht u v w x)
        (Real.rpow_nonneg (norm_nonneg x) _)
    _ = ‖u‖ * ‖v‖ * ‖w‖ *
        (‖x‖ ^ (alpha : Real) * heatD3Maj t x) := by ring

theorem integral_holderD3 {alpha : NNReal} (halpha : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (u v w : V) :
    (∫ x : V, ‖heatD3 t u v w x‖ * ‖x‖ ^ (alpha : Real)) ≤
      ‖u‖ * ‖v‖ * ‖w‖ * holderThirdHeatScale alpha t *
        heatC3Holder (V := V) alpha := by
  have hmajor : Integrable
      (fun x : V => (‖u‖ * ‖v‖ * ‖w‖) * heatD3Holder alpha t x) :=
    (heatD3Holder_int (V := V) halpha ht).const_mul _
  have hleft : Integrable
      (fun x : V => ‖heatD3 t u v w x‖ * ‖x‖ ^ (alpha : Real)) := by
    refine hmajor.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have hpow : Continuous (fun x : V => ‖x‖ ^ (alpha : Real)) :=
        continuous_norm.rpow_const (fun _ => Or.inr alpha.coe_nonneg)
      have hd3 : Continuous (fun x : V => heatD3 t u v w x) := by
        unfold heatD3 baseD3 baseHeat baseHeatMass heatScale
        fun_prop
      exact hd3.norm.mul hpow
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))]
    exact heatD3_holder_bound alpha ht u v w x
  calc
    (∫ x : V, ‖heatD3 t u v w x‖ * ‖x‖ ^ (alpha : Real)) ≤
        ∫ x : V, (‖u‖ * ‖v‖ * ‖w‖) * heatD3Holder alpha t x :=
      integral_mono hleft hmajor
        (fun x => heatD3_holder_bound alpha ht u v w x)
    _ = (‖u‖ * ‖v‖ * ‖w‖) *
        (t⁻¹ * (heatScale t)⁻¹ * (heatScale t) ^ (alpha : Real) *
          heatC3Holder (V := V) alpha) := by
      rw [integral_const_mul, integral_heatD3Holder alpha ht]
    _ = ‖u‖ * ‖v‖ * ‖w‖ * holderThirdHeatScale alpha t *
        heatC3Holder (V := V) alpha := by
      rw [holderThirdHeatScale_eq alpha ht]
      ring

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem heatD3_neg (t : Real) (u v w x : V) :
    heatD3 t u v w (-x) = -heatD3 t u v w x := by
  unfold heatD3 baseD3 baseHeat
  simp only [smul_neg, inner_neg_left, norm_neg]
  ring

theorem heatD3_int {t : Real} (ht : 0 < t) (u v w : V) :
    Integrable (heatD3 t u v w : V → Real) := by
  refine ((heatD3Maj_int (V := V) ht).const_mul
    (‖u‖ * ‖v‖ * ‖w‖)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold heatD3 baseD3 baseHeat baseHeatMass heatScale
    fun_prop
  filter_upwards with x
  simpa [mul_assoc] using heatD3_bound ht u v w x

omit [Nontrivial V] in
theorem integral_heatD3_zero (t : Real) (u v w : V) :
    ∫ x : V, heatD3 t u v w x = 0 := by
  have hneg := MeasureTheory.integral_neg_eq_self
    (fun x : V => heatD3 t u v w x) (volume : Measure V)
  simp_rw [heatD3_neg] at hneg
  rw [integral_neg] at hneg
  linarith

section Cancellation

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def heatD3Cancel (t : Real) (u v w : V) (f : V → F) (x : V) : F :=
  ∫ y : V, heatD3 t u v w y • (f (x - y) - f x)

def heatD3Convolution (t : Real) (u v w : V) (f : V → F) (x : V) : F :=
  ∫ y : V, heatD3 t u v w y • f (x - y)

omit [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedSpace Real F] [CompleteSpace F] in
private theorem holder_shift_bound_d3 {alpha K : NNReal} {f : V → F}
    (hf : HolderWith K alpha f) (x y : V) :
    ‖f (x - y) - f x‖ ≤ (K : Real) * ‖y‖ ^ (alpha : Real) := by
  have hxy : dist (x - y) x = ‖y‖ := by
    rw [dist_eq_norm]
    have : (x - y) - x = -y := by abel
    rw [this, norm_neg]
  have h := hf.dist_le (x - y) x
  rw [dist_eq_norm, hxy] at h
  exact h

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace F] in
omit [FiniteDimensional ℝ V] in
private theorem d3_cancel_bound_of_holder {alpha K : NNReal}
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (u v w x y : V) :
    ‖heatD3 t u v w y • (f (x - y) - f x)‖ ≤
      (‖u‖ * ‖v‖ * ‖w‖ * (K : Real)) * heatD3Holder alpha t y := by
  calc
    ‖heatD3 t u v w y • (f (x - y) - f x)‖ =
        ‖heatD3 t u v w y‖ * ‖f (x - y) - f x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖heatD3 t u v w y‖ * ((K : Real) * ‖y‖ ^ (alpha : Real)) :=
      mul_le_mul_of_nonneg_left (holder_shift_bound_d3 hf x y) (norm_nonneg _)
    _ ≤ (‖u‖ * ‖v‖ * ‖w‖ * heatD3Maj t y) *
        ((K : Real) * ‖y‖ ^ (alpha : Real)) := by
      gcongr
      exact heatD3_bound ht u v w y
    _ = (‖u‖ * ‖v‖ * ‖w‖ * (K : Real)) * heatD3Holder alpha t y := by
      rw [heatD3Holder_eq alpha ht]
      ring

omit [CompleteSpace F] in
theorem heatD3Cancel_int_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (u v w x : V) :
    Integrable (fun y : V => heatD3 t u v w y • (f (x - y) - f x)) := by
  have hfcont : Continuous f := hf.continuous halpha0
  have hmajor : Integrable
      (fun y : V => (‖u‖ * ‖v‖ * ‖w‖ * (K : Real)) *
        heatD3Holder alpha t y) :=
    (heatD3Holder_int (V := V) halpha1 ht).const_mul _
  refine hmajor.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold heatD3 baseD3 baseHeat baseHeatMass heatScale
    fun_prop
  filter_upwards with y
  exact d3_cancel_bound_of_holder ht hf u v w x y

omit [CompleteSpace F] in
theorem heatD3Convolution_int_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (u v w x : V) :
    Integrable (fun y : V => heatD3 t u v w y • f (x - y)) := by
  have hcancel := heatD3Cancel_int_of_holder halpha0 halpha1 ht hf u v w x
  have hconst := (heatD3_int (V := V) ht u v w).smul_const (f x)
  refine (hcancel.add hconst).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, smul_sub, sub_add_cancel]

theorem heatD3Convolution_eq_cancel_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (u v w x : V) :
    heatD3Convolution t u v w f x = heatD3Cancel t u v w f x := by
  have hcancel := heatD3Cancel_int_of_holder halpha0 halpha1 ht hf u v w x
  have hconst := (heatD3_int (V := V) ht u v w).smul_const (f x)
  unfold heatD3Convolution heatD3Cancel
  calc
    (∫ y : V, heatD3 t u v w y • f (x - y)) =
        ∫ y : V, heatD3 t u v w y • (f (x - y) - f x) +
          heatD3 t u v w y • f x := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [smul_sub, sub_add_cancel]
    _ = (∫ y : V, heatD3 t u v w y • (f (x - y) - f x)) +
          ∫ y : V, heatD3 t u v w y • f x := integral_add hcancel hconst
    _ = ∫ y : V, heatD3 t u v w y • (f (x - y) - f x) := by
      rw [integral_smul_const, integral_heatD3_zero, zero_smul, add_zero]

omit [CompleteSpace F] in
theorem heatD3Cancel_norm_of_holder {alpha K : NNReal}
    (halpha : alpha ≤ 1) {t : Real} (ht : 0 < t)
    {f : V → F} (hf : HolderWith K alpha f) (u v w x : V) :
    ‖heatD3Cancel t u v w f x‖ ≤
      ‖u‖ * ‖v‖ * ‖w‖ * (K : Real) * holderThirdHeatScale alpha t *
        heatC3Holder (V := V) alpha := by
  unfold heatD3Cancel
  calc
    ‖∫ y : V, heatD3 t u v w y • (f (x - y) - f x)‖ ≤
        ∫ y : V, (‖u‖ * ‖v‖ * ‖w‖ * (K : Real)) *
          heatD3Holder alpha t y :=
      norm_integral_le_of_norm_le
        ((heatD3Holder_int (V := V) halpha ht).const_mul _)
        (Filter.Eventually.of_forall fun y =>
          d3_cancel_bound_of_holder ht hf u v w x y)
    _ = (‖u‖ * ‖v‖ * ‖w‖ * (K : Real)) *
        (t⁻¹ * (heatScale t)⁻¹ * (heatScale t) ^ (alpha : Real) *
          heatC3Holder (V := V) alpha) := by
      rw [integral_const_mul, integral_heatD3Holder alpha ht]
    _ = ‖u‖ * ‖v‖ * ‖w‖ * (K : Real) * holderThirdHeatScale alpha t *
        heatC3Holder (V := V) alpha := by
      rw [holderThirdHeatScale_eq alpha ht]
      ring

theorem heatD3Convolution_norm_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (u v w x : V) :
    ‖heatD3Convolution t u v w f x‖ ≤
      ‖u‖ * ‖v‖ * ‖w‖ * (K : Real) * holderThirdHeatScale alpha t *
        heatC3Holder (V := V) alpha := by
  rw [heatD3Convolution_eq_cancel_of_holder halpha0 halpha1 ht hf]
  exact heatD3Cancel_norm_of_holder halpha1 ht hf u v w x

end Cancellation

theorem holderHeatScale_integral_sq {alpha : NNReal} (halpha : 0 < alpha)
    {r : Real} (hr : 0 ≤ r) :
    ∫ t : Real in 0..r ^ 2, holderHeatScale alpha t =
      (2 / (alpha : Real)) * r ^ (alpha : Real) := by
  unfold holderHeatScale
  rw [integral_rpow (Or.inl (by
    have : 0 < (alpha : Real) := by exact_mod_cast halpha
    linarith))]
  have halpha_real : (alpha : Real) ≠ 0 := by exact_mod_cast halpha.ne'
  have hexp : (alpha : Real) / 2 - 1 + 1 = (alpha : Real) / 2 := by ring
  rw [hexp, Real.zero_rpow (by positivity)]
  have hpow : (r ^ 2) ^ ((alpha : Real) / 2) = r ^ (alpha : Real) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hr]
    congr 1
    ring
  rw [hpow]
  field_simp
  ring

theorem holderThirdHeatScale_integral_le {alpha : NNReal}
    (halpha1 : alpha < 1)
    {r T : Real} (hr : 0 < r) (hT : r ^ 2 ≤ T) :
    ∫ t : Real in r ^ 2..T, holderThirdHeatScale alpha t ≤
      (2 / (1 - (alpha : Real))) * r ^ ((alpha : Real) - 1) := by
  let q : Real := ((alpha : Real) - 1) / 2
  have halpha_real : (alpha : Real) < 1 := by exact_mod_cast halpha1
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hT0 : 0 < T := hr2.trans_le hT
  have hq : q < 0 := by
    dsimp [q]
    linarith
  have hqne : q ≠ 0 := hq.ne
  have hone : 1 - (alpha : Real) ≠ 0 := by
    linarith
  have hone' : (alpha : Real) - 1 ≠ 0 := by linarith
  have hpne : (alpha : Real) / 2 - 3 / 2 ≠ -1 := by
    have : (alpha : Real) ≠ 1 := by exact_mod_cast halpha1.ne
    intro h
    apply this
    linarith
  have hzero : 0 ∉ Set.uIcc (r ^ 2) T := by
    rw [Set.uIcc_of_le hT]
    simp only [Set.mem_Icc, not_and_or]
    exact Or.inl (not_le.mpr hr2)
  unfold holderThirdHeatScale
  rw [integral_rpow (Or.inr ⟨hpne, hzero⟩)]
  have hexp : (alpha : Real) / 2 - 3 / 2 + 1 = q := by
    dsimp [q]
    ring
  rw [hexp]
  have hrewrite : (T ^ q - (r ^ 2) ^ q) / q =
      (2 / (1 - (alpha : Real))) * ((r ^ 2) ^ q - T ^ q) := by
    dsimp [q] at hqne ⊢
    field_simp [hone, hone', hqne]
    ring
  rw [hrewrite]
  have hcoef : 0 ≤ 2 / (1 - (alpha : Real)) := by
    exact div_nonneg (by norm_num) (sub_nonneg.mpr halpha_real.le)
  calc
    (2 / (1 - (alpha : Real))) * ((r ^ 2) ^ q - T ^ q) ≤
        (2 / (1 - (alpha : Real))) * (r ^ 2) ^ q := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg hT0.le q)) hcoef
    _ = (2 / (1 - (alpha : Real))) * r ^ ((alpha : Real) - 1) := by
      congr 1
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hr.le]
      congr 1
      dsimp [q]
      ring

theorem mul_holderThirdHeatScale_integral_le {alpha : NNReal}
    (halpha1 : alpha < 1)
    {r T : Real} (hr : 0 < r) (hT : r ^ 2 ≤ T) :
    r * (∫ t : Real in r ^ 2..T, holderThirdHeatScale alpha t) ≤
      (2 / (1 - (alpha : Real))) * r ^ (alpha : Real) := by
  have h := mul_le_mul_of_nonneg_left
    (holderThirdHeatScale_integral_le halpha1 hr hT) hr.le
  refine h.trans_eq ?_
  calc
    r * ((2 / (1 - (alpha : Real))) * r ^ ((alpha : Real) - 1)) =
        (2 / (1 - (alpha : Real))) *
          (r ^ (1 : Real) * r ^ ((alpha : Real) - 1)) := by
      rw [Real.rpow_one]
      ring_nf
    _ = (2 / (1 - (alpha : Real))) *
        r ^ (1 + ((alpha : Real) - 1)) := by
      rw [Real.rpow_add hr]
    _ = (2 / (1 - (alpha : Real))) * r ^ (alpha : Real) := by
      congr 1
      ring_nf

end DifferentialGeometry.Analysis.Parabolic.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/Schauder/ThirdDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/Schauder/TimeDerivative.lean ======
section



noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def baseD2DtHolder (alpha : NNReal) (x : V) : Real :=
  ‖x‖ ^ (alpha : Real) * baseD2DtMaj x

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem baseD2DtHolder_nonneg (alpha : NNReal) (x : V) :
    0 ≤ baseD2DtHolder alpha x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (baseD2DtMaj_nonneg x)

private theorem baseD2DtFirst_int :
    Integrable (fun x : V ↦ ‖x‖ * baseD2DtMaj x) := by
  let c : Real := ((Module.finrank Real V : Real) + 2) / 2
  have h5 := (gaussMoment_int (V := V) 5
    (by positivity : (0 : Real) < (4 : Real)⁻¹)).const_mul
      ((16 : Real)⁻¹ * (baseHeatMass V)⁻¹)
  have h3 := (gaussMoment_int (V := V) 3
    (by positivity : (0 : Real) < (4 : Real)⁻¹)).const_mul
      ((c * (4 : Real)⁻¹ + (3 / 8 : Real)) * (baseHeatMass V)⁻¹)
  have h1 := (gaussMoment_int (V := V) 1
    (by positivity : (0 : Real) < (4 : Real)⁻¹)).const_mul
      ((c * (2 : Real)⁻¹) * (baseHeatMass V)⁻¹)
  have heq : (fun x : V ↦ ‖x‖ * baseD2DtMaj x) = fun x : V ↦
      ((16 : Real)⁻¹ * (baseHeatMass V)⁻¹) *
          (‖x‖ ^ 5 * Real.exp (-(4 : Real)⁻¹ * ‖x‖ ^ 2)) +
        ((c * (4 : Real)⁻¹ + (3 / 8 : Real)) * (baseHeatMass V)⁻¹) *
          (‖x‖ ^ 3 * Real.exp (-(4 : Real)⁻¹ * ‖x‖ ^ 2)) +
        ((c * (2 : Real)⁻¹) * (baseHeatMass V)⁻¹) *
          (‖x‖ ^ 1 * Real.exp (-(4 : Real)⁻¹ * ‖x‖ ^ 2)) := by
    funext x
    unfold baseD2DtMaj baseD2Maj baseD3Maj baseHeat
    dsimp [c]
    ring
  rw [heq]
  exact (h5.add h3).add h1

theorem baseD2DtHolder_int {alpha : NNReal} (halpha : alpha ≤ 1) :
    Integrable (baseD2DtHolder alpha : V → Real) := by
  have hmajor : Integrable (fun x : V ↦ (1 + ‖x‖) * baseD2DtMaj x) := by
    have h := (baseD2DtMaj_int (V := V)).add baseD2DtFirst_int
    have heq : (fun x : V ↦ (1 + ‖x‖) * baseD2DtMaj x) =
        fun x : V ↦ baseD2DtMaj x + ‖x‖ * baseD2DtMaj x := by
      funext x
      ring
    rw [heq]
    exact h
  refine hmajor.mono' ?_ ?_
  · have hpow : Continuous (fun x : V ↦ ‖x‖ ^ (alpha : Real)) :=
      continuous_norm.rpow_const (fun _ ↦ Or.inr alpha.coe_nonneg)
    have hmaj : Continuous (baseD2DtMaj : V → Real) := by
      unfold baseD2DtMaj baseD2Maj baseD3Maj baseHeat baseHeatMass
      fun_prop
    exact (hpow.mul hmaj).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (baseD2DtHolder_nonneg alpha x)]
  have hrpow : ‖x‖ ^ (alpha : Real) ≤ 1 + ‖x‖ := by
    by_cases hx : ‖x‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg x) hx alpha.coe_nonneg).trans
        (le_add_of_nonneg_right (norm_nonneg x))
    · have hx' : 1 ≤ ‖x‖ := le_of_not_ge hx
      exact (Real.rpow_le_self_of_one_le hx' (by exact_mod_cast halpha)).trans
        (le_add_of_nonneg_left zero_le_one)
  exact mul_le_mul_of_nonneg_right hrpow (baseD2DtMaj_nonneg x)

def heatC2DtHolder (alpha : NNReal) : Real :=
  ∫ x : V, baseD2DtHolder alpha x

omit [Nontrivial V] in
theorem heatC2DtHolder_nonneg (alpha : NNReal) :
    0 ≤ heatC2DtHolder (V := V) alpha :=
  integral_nonneg (baseD2DtHolder_nonneg alpha)

def heatD2DtHolder (alpha : NNReal) (t : Real) (x : V) : Real :=
  ((heatScale t) ^ Module.finrank Real V)⁻¹ * (t ^ 2)⁻¹ *
    (heatScale t) ^ (alpha : Real) *
      baseD2DtHolder alpha ((heatScale t)⁻¹ • x)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem heatD2DtHolder_nonneg (alpha : NNReal) {t : Real}
    (ht : 0 < t) (x : V) :
    0 ≤ heatD2DtHolder alpha t x := by
  unfold heatD2DtHolder
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht).le _))
        (inv_nonneg.mpr (sq_nonneg t)))
      (Real.rpow_nonneg (heatScale_pos ht).le _))
    (baseD2DtHolder_nonneg alpha _)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem heatD2DtHolder_eq (alpha : NNReal) {t : Real}
    (ht : 0 < t) (x : V) :
    heatD2DtHolder alpha t x =
      ‖x‖ ^ (alpha : Real) * heatD2DtMaj t x := by
  have hr : 0 < heatScale t := heatScale_pos ht
  have hx : x = heatScale t • ((heatScale t)⁻¹ • x) := by
    simp [hr.ne']
  have hrpow : ‖x‖ ^ (alpha : Real) =
      (heatScale t) ^ (alpha : Real) *
        ‖(heatScale t)⁻¹ • x‖ ^ (alpha : Real) := by
    calc
      ‖x‖ ^ (alpha : Real) =
          ‖heatScale t • ((heatScale t)⁻¹ • x)‖ ^ (alpha : Real) :=
        congrArg (fun z : V ↦ ‖z‖ ^ (alpha : Real)) hx
      _ = (heatScale t * ‖(heatScale t)⁻¹ • x‖) ^ (alpha : Real) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ = (heatScale t) ^ (alpha : Real) *
          ‖(heatScale t)⁻¹ • x‖ ^ (alpha : Real) :=
        Real.mul_rpow hr.le (norm_nonneg _)
  unfold heatD2DtHolder heatD2DtMaj baseD2DtHolder
  rw [hrpow]
  ring

theorem heatD2DtHolder_int {alpha : NNReal} (halpha : alpha ≤ 1)
    {t : Real} (ht : 0 < t) :
    Integrable (heatD2DtHolder (V := V) alpha t) := by
  unfold heatD2DtHolder
  exact (baseD2DtHolder_int (V := V) halpha).comp_smul
    (inv_ne_zero (heatScale_pos ht).ne') |>.const_mul _

omit [Nontrivial V] in
theorem integral_heatD2DtHolder (alpha : NNReal) {t : Real}
    (ht : 0 < t) :
    ∫ x : V, heatD2DtHolder alpha t x =
      (t ^ 2)⁻¹ * (heatScale t) ^ (alpha : Real) *
        heatC2DtHolder (V := V) alpha := by
  have hr : 0 < heatScale t := heatScale_pos ht
  unfold heatD2DtHolder heatC2DtHolder
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg
      (volume : Measure V) (baseD2DtHolder alpha) hr.le]
  simp only [smul_eq_mul]
  field_simp [hr.ne']

def holderSecondTimeHeatScale (alpha : NNReal) (t : Real) : Real :=
  t ^ ((alpha : Real) / 2 - 2)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem holderSecondTimeHeatScale_eq (alpha : NNReal) {t : Real}
    (ht : 0 < t) :
    (t ^ 2)⁻¹ * (heatScale t) ^ (alpha : Real) =
      holderSecondTimeHeatScale alpha t := by
  unfold holderSecondTimeHeatScale heatScale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one,
    ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
    ← Real.rpow_add ht]
  congr 1
  ring

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem heatD2Dt_holder_bound (alpha : NNReal) {t : Real}
    (ht : 0 < t) (v w x : V) :
    ‖heatD2Dt t v w x‖ * ‖x‖ ^ (alpha : Real) ≤
      ‖v‖ * ‖w‖ * heatD2DtHolder alpha t x := by
  rw [heatD2DtHolder_eq alpha ht]
  calc
    ‖heatD2Dt t v w x‖ * ‖x‖ ^ (alpha : Real) ≤
        (‖v‖ * ‖w‖ * heatD2DtMaj t x) * ‖x‖ ^ (alpha : Real) :=
      mul_le_mul_of_nonneg_right (heatD2Dt_bound ht v w x)
        (Real.rpow_nonneg (norm_nonneg x) _)
    _ = ‖v‖ * ‖w‖ *
        (‖x‖ ^ (alpha : Real) * heatD2DtMaj t x) := by ring

theorem integral_holderD2Dt {alpha : NNReal} (halpha : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (v w : V) :
    (∫ x : V, ‖heatD2Dt t v w x‖ * ‖x‖ ^ (alpha : Real)) ≤
      ‖v‖ * ‖w‖ * holderSecondTimeHeatScale alpha t *
        heatC2DtHolder (V := V) alpha := by
  have hmajor : Integrable
      (fun x : V ↦ (‖v‖ * ‖w‖) * heatD2DtHolder alpha t x) :=
    (heatD2DtHolder_int (V := V) halpha ht).const_mul _
  have hleft : Integrable
      (fun x : V ↦ ‖heatD2Dt t v w x‖ * ‖x‖ ^ (alpha : Real)) := by
    refine hmajor.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have hpow : Continuous (fun x : V ↦ ‖x‖ ^ (alpha : Real)) :=
        continuous_norm.rpow_const (fun _ ↦ Or.inr alpha.coe_nonneg)
      have hd2dt : Continuous (fun x : V ↦ heatD2Dt t v w x) := by
        unfold heatD2Dt baseD2Dt baseD2 baseD3 baseHeat baseHeatMass heatScale
        fun_prop
      exact hd2dt.norm.mul hpow
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))]
    exact heatD2Dt_holder_bound alpha ht v w x
  calc
    (∫ x : V, ‖heatD2Dt t v w x‖ * ‖x‖ ^ (alpha : Real)) ≤
        ∫ x : V, (‖v‖ * ‖w‖) * heatD2DtHolder alpha t x :=
      integral_mono hleft hmajor
        (fun x ↦ heatD2Dt_holder_bound alpha ht v w x)
    _ = (‖v‖ * ‖w‖) *
        ((t ^ 2)⁻¹ * (heatScale t) ^ (alpha : Real) *
          heatC2DtHolder (V := V) alpha) := by
      rw [integral_const_mul, integral_heatD2DtHolder alpha ht]
    _ = ‖v‖ * ‖w‖ * holderSecondTimeHeatScale alpha t *
        heatC2DtHolder (V := V) alpha := by
      rw [holderSecondTimeHeatScale_eq alpha ht]
      ring

theorem holderSecondTimeHeatScale_intervalIntegrable {alpha : NNReal}
    {a b : Real} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (holderSecondTimeHeatScale alpha) volume a b := by
  unfold holderSecondTimeHeatScale
  apply ContinuousOn.intervalIntegrable
  intro t ht
  apply (Real.continuousAt_rpow_const t ((alpha : Real) / 2 - 2)
    (Or.inl ?_)).continuousWithinAt
  rw [uIcc_of_le hab] at ht
  exact (ha.trans_le ht.1).ne'

theorem holderSecondTimeHeatScale_integral_le {alpha : NNReal}
    (halpha : alpha < 2) {d T : Real} (hd : 0 < d) (hT : d ≤ T) :
    ∫ t : Real in d..T, holderSecondTimeHeatScale alpha t ≤
      (2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2 - 1) := by
  let q : Real := (alpha : Real) / 2 - 1
  have halpha_real : (alpha : Real) < 2 := by exact_mod_cast halpha
  have hT0 : 0 < T := hd.trans_le hT
  have hq : q < 0 := by
    dsimp [q]
    linarith
  have hqne : q ≠ 0 := hq.ne
  have hden : 2 - (alpha : Real) ≠ 0 := by linarith
  have hden' : (alpha : Real) - 2 ≠ 0 := by linarith
  have hpne : (alpha : Real) / 2 - 2 ≠ -1 := by
    intro heq
    linarith
  have hzero : 0 ∉ uIcc d T := by
    rw [uIcc_of_le hT]
    simp only [mem_Icc, not_and_or]
    exact Or.inl (not_le.mpr hd)
  unfold holderSecondTimeHeatScale
  rw [integral_rpow (Or.inr ⟨hpne, hzero⟩)]
  have hexp : (alpha : Real) / 2 - 2 + 1 = q := by
    dsimp [q]
    ring
  rw [hexp]
  have hrewrite : (T ^ q - d ^ q) / q =
      (2 / (2 - (alpha : Real))) * (d ^ q - T ^ q) := by
    dsimp [q] at hqne ⊢
    field_simp [hden, hden', hqne]
    ring
  rw [hrewrite]
  have hcoef : 0 ≤ 2 / (2 - (alpha : Real)) := by
    exact div_nonneg (by norm_num) (sub_nonneg.mpr halpha_real.le)
  calc
    (2 / (2 - (alpha : Real))) * (d ^ q - T ^ q) ≤
        (2 / (2 - (alpha : Real))) * d ^ q := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg hT0.le q)) hcoef
    _ = (2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2 - 1) := by
      rfl

theorem mul_holderSecondTimeHeatScale_integral_le {alpha : NNReal}
    (halpha : alpha < 2) {d T : Real} (hd : 0 < d) (hT : d ≤ T) :
    d * (∫ t : Real in d..T, holderSecondTimeHeatScale alpha t) ≤
      (2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2) := by
  have h := mul_le_mul_of_nonneg_left
    (holderSecondTimeHeatScale_integral_le halpha hd hT) hd.le
  refine h.trans_eq ?_
  calc
    d * ((2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2 - 1)) =
        (2 / (2 - (alpha : Real))) *
          (d ^ (1 : Real) * d ^ ((alpha : Real) / 2 - 1)) := by
      rw [Real.rpow_one]
      ring_nf
    _ = (2 / (2 - (alpha : Real))) *
        d ^ (1 + ((alpha : Real) / 2 - 1)) := by
      rw [Real.rpow_add hd]
    _ = (2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2) := by
      congr 1
      ring_nf

omit [MeasurableSpace V] [BorelSpace V] in
theorem heatD2_time_add_sub_eq_integral_heatD2Dt
    {t d : Real} (ht : 0 < t) (hd : 0 ≤ d) (v w x : V) :
    heatD2 (t + d) v w x - heatD2 t v w x =
      ∫ r : Real in t..t + d, heatD2Dt r v w x := by
  have hpos : ∀ r ∈ uIcc t (t + d), 0 < r := by
    intro r hr
    rw [uIcc_of_le (le_add_of_nonneg_right hd)] at hr
    exact ht.trans_le hr.1
  have hderiv : IntervalIntegrable
      (fun r : Real ↦ heatD2Dt r v w x) volume t (t + d) := by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    have hrpos := hpos r hr
    have hrne : r ≠ 0 := hrpos.ne'
    have hsne : heatScale r ≠ 0 := (heatScale_pos hrpos).ne'
    have hpne : heatScale r ^ Module.finrank Real V ≠ 0 := pow_ne_zero _ hsne
    have hr2ne : r ^ 2 ≠ 0 := pow_ne_zero _ hrne
    unfold heatD2Dt baseD2Dt baseD2 baseD3 baseHeat baseHeatMass heatScale
    fun_prop (disch := assumption)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ heatD2_time (hpos r hr) v w x) hderiv |>.symm

omit [MeasurableSpace V] [BorelSpace V] in
private theorem heatD2_time_add_diff_holder_point {alpha : NNReal}
    {t d : Real} (ht : 0 < t) (hd : 0 ≤ d) (v w x : V) :
    ‖heatD2 (t + d) v w x - heatD2 t v w x‖ *
        ‖x‖ ^ (alpha : Real) ≤
      ∫ r : Real in t..t + d,
        ‖heatD2Dt r v w x‖ * ‖x‖ ^ (alpha : Real) := by
  rw [heatD2_time_add_sub_eq_integral_heatD2Dt ht hd]
  calc
    ‖∫ r : Real in t..t + d, heatD2Dt r v w x‖ *
        ‖x‖ ^ (alpha : Real) ≤
      (∫ r : Real in t..t + d, ‖heatD2Dt r v w x‖) *
        ‖x‖ ^ (alpha : Real) := by
      gcongr
      exact intervalIntegral.norm_integral_le_integral_norm
        (le_add_of_nonneg_right hd)
    _ = ∫ r : Real in t..t + d,
        ‖heatD2Dt r v w x‖ * ‖x‖ ^ (alpha : Real) := by
      rw [intervalIntegral.integral_mul_const]

theorem heatD2_time_add_diff_holder {alpha : NNReal} (halpha : alpha ≤ 1)
    {t d : Real} (ht : 0 < t) (hd : 0 ≤ d) (v w : V) :
    (∫ x : V, ‖heatD2 (t + d) v w x - heatD2 t v w x‖ *
      ‖x‖ ^ (alpha : Real)) ≤
      d * ‖v‖ * ‖w‖ * holderSecondTimeHeatScale alpha t *
        heatC2DtHolder (V := V) alpha := by
  let μ : Measure Real := volume.restrict (Ioc t (t + d))
  let G : Real × V → Real := fun z ↦
    ‖heatD2Dt z.1 v w z.2‖ * ‖z.2‖ ^ (alpha : Real)
  let C : Real := ‖v‖ * ‖w‖ * holderSecondTimeHeatScale alpha t *
    heatC2DtHolder (V := V) alpha
  have htd : t ≤ t + d := le_add_of_nonneg_right hd
  have hq : (alpha : Real) / 2 - 2 ≤ 0 := by
    have ha : (alpha : Real) ≤ 1 := by exact_mod_cast halpha
    linarith
  have hslice_pos : ∀ r ∈ Icc t (t + d), 0 < r := by
    intro r hr
    exact ht.trans_le hr.1
  have hslice_int : ∀ r ∈ Icc t (t + d),
      Integrable (fun x : V ↦ G (r, x)) := by
    intro r hr
    have hrpos := hslice_pos r hr
    have hmajor : Integrable
        (fun x : V ↦ (‖v‖ * ‖w‖) * heatD2DtHolder alpha r x) :=
      (heatD2DtHolder_int (V := V) halpha hrpos).const_mul _
    refine hmajor.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have hpow : Continuous (fun x : V ↦ ‖x‖ ^ (alpha : Real)) :=
        continuous_norm.rpow_const (fun _ ↦ Or.inr alpha.coe_nonneg)
      have hd2dt : Continuous (fun x : V ↦ heatD2Dt r v w x) := by
        unfold heatD2Dt baseD2Dt baseD2 baseD3 baseHeat baseHeatMass heatScale
        fun_prop
      exact hd2dt.norm.mul hpow
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))]
    exact heatD2Dt_holder_bound alpha hrpos v w x
  have hslice_le : ∀ r ∈ Icc t (t + d),
      (∫ x : V, G (r, x)) ≤ C := by
    intro r hr
    have hrpos := hslice_pos r hr
    have hscale : holderSecondTimeHeatScale alpha r ≤
        holderSecondTimeHeatScale alpha t := by
      unfold holderSecondTimeHeatScale
      exact Real.rpow_le_rpow_of_nonpos ht hr.1 hq
    calc
      (∫ x : V, G (r, x)) ≤
          ‖v‖ * ‖w‖ * holderSecondTimeHeatScale alpha r *
            heatC2DtHolder (V := V) alpha :=
        integral_holderD2Dt halpha hrpos v w
      _ ≤ ‖v‖ * ‖w‖ * holderSecondTimeHeatScale alpha t *
            heatC2DtHolder (V := V) alpha := by
        gcongr
        exact heatC2DtHolder_nonneg alpha
      _ = C := by rfl
  have hGmeas : AEStronglyMeasurable G (μ.prod (volume : Measure V)) := by
    apply Measurable.aestronglyMeasurable
    unfold G heatD2Dt baseD2Dt baseD2 baseD3 baseHeat baseHeatMass heatScale
    fun_prop
  have houter : Integrable (fun r : Real ↦ ∫ x : V, ‖G (r, x)‖) μ := by
    have hconst : IntegrableOn (fun _ : Real ↦ C) (Ioc t (t + d)) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine hconst.mono' hGmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' : r ∈ Icc t (t + d) := ⟨hr.1.le, hr.2⟩
    have hnonneg : 0 ≤ ∫ x : V, ‖G (r, x)‖ :=
      integral_nonneg (fun _ ↦ norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have heq : (∫ x : V, ‖G (r, x)‖) = ∫ x : V, G (r, x) := by
      apply integral_congr_ae
      filter_upwards with x
      change |‖heatD2Dt r v w x‖ * ‖x‖ ^ (alpha : Real)| = _
      rw [abs_of_nonneg]
      exact mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (norm_nonneg x) _)
    rw [heq]
    exact hslice_le r hr'
  have hGint : Integrable G (μ.prod (volume : Measure V)) := by
    exact (integrable_prod_iff hGmeas).2 ⟨by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hslice_int r ⟨hr.1.le, hr.2⟩, houter⟩
  have hleft : Integrable (fun x : V ↦
      ‖heatD2 (t + d) v w x - heatD2 t v w x‖ *
        ‖x‖ ^ (alpha : Real)) := by
    have htargetmeas : AEStronglyMeasurable (fun x : V ↦
        ‖heatD2 (t + d) v w x - heatD2 t v w x‖ *
          ‖x‖ ^ (alpha : Real)) := by
      have hpow : Continuous (fun x : V ↦ ‖x‖ ^ (alpha : Real)) :=
        continuous_norm.rpow_const (fun _ ↦ Or.inr alpha.coe_nonneg)
      have hplus : Continuous (fun x : V ↦ heatD2 (t + d) v w x) := by
        unfold heatD2 baseD2 baseHeat baseHeatMass heatScale
        fun_prop
      have hnow : Continuous (fun x : V ↦ heatD2 t v w x) := by
        unfold heatD2 baseD2 baseHeat baseHeatMass heatScale
        fun_prop
      exact (hplus.sub hnow).norm.mul hpow |>.aestronglyMeasurable
    have hright := hGint.integral_prod_right
    refine hright.mono' htargetmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))]
    change _ ≤ ∫ r : Real in Ioc t (t + d), G (r, x)
    rw [← intervalIntegral.integral_of_le htd]
    simpa only [G] using
      heatD2_time_add_diff_holder_point (alpha := alpha) ht hd v w x
  have hright := hGint.integral_prod_right
  calc
    (∫ x : V, ‖heatD2 (t + d) v w x - heatD2 t v w x‖ *
        ‖x‖ ^ (alpha : Real)) ≤
        ∫ x : V, ∫ r : Real, G (r, x) ∂μ := by
      exact integral_mono hleft hright (fun x ↦ by
        change _ ≤ ∫ r : Real in Ioc t (t + d), G (r, x)
        rw [← intervalIntegral.integral_of_le htd]
        simpa only [G] using
          heatD2_time_add_diff_holder_point (alpha := alpha) ht hd v w x)
    _ = ∫ r : Real, (∫ x : V, G (r, x)) ∂μ := by
      exact (integral_integral_swap (f := fun r x ↦ G (r, x)) hGint).symm
    _ ≤ ∫ _r : Real, C ∂μ := by
      apply integral_mono_ae hGint.integral_prod_left
        (by
          change IntegrableOn (fun _ : Real ↦ C) (Ioc t (t + d))
          exact integrableOn_const measure_Ioc_lt_top.ne)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hslice_le r ⟨hr.1.le, hr.2⟩
    _ = d * C := by
      rw [MeasureTheory.integral_const]
      simp only [μ, measureReal_restrict_apply_univ,
        Real.volume_real_Ioc_of_le htd, add_sub_cancel_left, smul_eq_mul]
    _ = d * ‖v‖ * ‖w‖ * holderSecondTimeHeatScale alpha t *
        heatC2DtHolder (V := V) alpha := by
      unfold C
      ring

theorem heatD2_time_add_diff_holder_int {alpha : NNReal}
    (halpha : alpha ≤ 1) {t d : Real} (ht : 0 < t) (hd : 0 ≤ d)
    (v w : V) :
    Integrable (fun y : V ↦
      ‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
        ‖y‖ ^ (alpha : Real)) := by
  have hweighted : ∀ {r : Real}, 0 < r → Integrable (fun y : V ↦
      ‖heatD2 r v w y‖ * ‖y‖ ^ (alpha : Real)) := by
    intro r hr
    have hmajor : Integrable
        (fun y : V ↦ (‖v‖ * ‖w‖) * heatD2Holder alpha r y) :=
      (heatD2Holder_int (V := V) halpha hr).const_mul _
    refine hmajor.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have hpow : Continuous (fun y : V ↦ ‖y‖ ^ (alpha : Real)) :=
        continuous_norm.rpow_const (fun _ ↦ Or.inr alpha.coe_nonneg)
      have hd2 : Continuous (fun y : V ↦ heatD2 r v w y) := by
        unfold heatD2 baseD2 baseHeat baseHeatMass heatScale
        fun_prop
      exact hd2.norm.mul hpow
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg y) _))]
    exact heatD2_holder_bound alpha hr v w y
  have hplus := hweighted (ht.trans_le (le_add_of_nonneg_right hd))
  have hnow := hweighted ht
  refine (hplus.add hnow).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hpow : Continuous (fun y : V ↦ ‖y‖ ^ (alpha : Real)) :=
      continuous_norm.rpow_const (fun _ ↦ Or.inr alpha.coe_nonneg)
    have hplusc : Continuous (fun y : V ↦ heatD2 (t + d) v w y) := by
      unfold heatD2 baseD2 baseHeat baseHeatMass heatScale
      fun_prop
    have hnowc : Continuous (fun y : V ↦ heatD2 t v w y) := by
      unfold heatD2 baseD2 baseHeat baseHeatMass heatScale
      fun_prop
    exact (hplusc.sub hnowc).norm.mul hpow
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg y) _))]
  calc
    ‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
        ‖y‖ ^ (alpha : Real) ≤
      (‖heatD2 (t + d) v w y‖ + ‖heatD2 t v w y‖) *
        ‖y‖ ^ (alpha : Real) := by
      gcongr
      exact norm_sub_le _ _
    _ = ‖heatD2 (t + d) v w y‖ * ‖y‖ ^ (alpha : Real) +
        ‖heatD2 t v w y‖ * ‖y‖ ^ (alpha : Real) := by ring

end DifferentialGeometry.Analysis.Parabolic.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatKernel/Schauder/TimeDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Schauder.lean ======
section


noncomputable section

open MeasureTheory Real Set Filter
open scoped NNReal RealInnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Schauder

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
theorem heatD2_space_sub_eq_integral_heatD3 {t : Real} (h v w z : V) :
    heatD2 t v w (z - h) - heatD2 t v w z =
      ∫ s : Real in 0..1, -heatD3 t h v w (z + s • (-h)) := by
  let gamma : Real → V := fun s => z + s • (-h)
  have hgamma : ∀ s : Real, HasDerivAt gamma (-h) s := by
    intro s
    have hs : HasDerivAt (fun r : Real => r • (-h)) (-h) s := by
      simpa using (hasDerivAt_id s).smul_const (-h)
    simpa only [gamma] using hs.const_add z
  have hcomp : ∀ s : Real,
      HasDerivAt (fun r : Real => heatD2 t v w (gamma r))
        (-heatD3 t h v w (gamma s)) s := by
    intro s
    have h0 := (heatD2_hasFDeriv (t := t) v w (gamma s)).comp_hasDerivAt s (hgamma s)
    have hresult : HasDerivAt (fun r : Real => heatD2 t v w (gamma r))
        (-heatD3 t h v w (gamma s)) s :=
      (h0.congr_deriv (by
        simp [heatD3Map_apply, heatD3, baseD3]
        ring)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun _ => rfl
    exact hresult
  have hderiv : IntervalIntegrable
      (fun s : Real => -heatD3 t h v w (gamma s)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold gamma heatD3 baseD3 baseHeat baseHeatMass heatScale
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hcomp s) hderiv
  have hgamma0 : gamma 0 = z := by simp [gamma]
  have hgamma1 : gamma 1 = z - h := by simp [gamma, sub_eq_add_neg]
  simpa only [hgamma1, hgamma0] using hftc.symm

section Convolution

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace Real F]

omit [Nontrivial V] in
theorem heatD2Convolution_translate_kernel (t : Real) (h v w : V)
    (f : V → F) (x : V) :
    heatD2Convolution t v w f (x - h) =
      ∫ z : V, heatD2 t v w (z - h) • f (x - z) := by
  let g : V → F := fun z => heatD2 t v w (z - h) • f (x - z)
  have htranslate := MeasureTheory.integral_add_right_eq_self
    (μ := volume) g h
  unfold heatD2Convolution
  calc
    (∫ y : V, heatD2 t v w y • f (x - h - y)) =
        ∫ y : V, g (y + h) := by
      apply integral_congr_ae
      filter_upwards with y
      have hk : y + h - h = y := by abel
      have hfarg : x - h - y = x - (y + h) := by abel
      simp only [g, hk, hfarg]
    _ = ∫ z : V, g z := htranslate
    _ = ∫ z : V, heatD2 t v w (z - h) • f (x - z) := by rfl

variable [CompleteSpace F]

omit [CompleteSpace F] in
theorem heatD2Convolution_space_sub_eq_integral_kernel_diff_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (h v w x : V) :
    heatD2Convolution t v w f (x - h) - heatD2Convolution t v w f x =
      ∫ z : V, (heatD2 t v w (z - h) - heatD2 t v w z) • f (x - z) := by
  have hzero := heatD2Convolution_int_of_holder halpha0 halpha1 ht hf v w x
  have hone0 := heatD2Convolution_int_of_holder halpha0 halpha1 ht hf v w (x - h)
  have hone : Integrable
      (fun z : V => heatD2 t v w (z - h) • f (x - z)) := by
    have htranslated := hone0.comp_add_right (-h)
    refine htranslated.congr (Filter.Eventually.of_forall fun z => ?_)
    have hk : z + -h = z - h := by abel
    have hfarg : x - h - (z - h) = x - z := by abel
    simp only [hk, hfarg]
  rw [heatD2Convolution_translate_kernel]
  unfold heatD2Convolution
  rw [← integral_sub hone hzero]
  apply integral_congr_ae
  filter_upwards with z
  rw [sub_smul]

omit [Nontrivial V] [CompleteSpace F] in
theorem integral_heatD3_path_eq_neg_heatD3Convolution
    (t : Real) (h v w : V) (f : V → F) (x : V) (s : Real) :
    (∫ z : V, (-heatD3 t h v w (z + s • (-h))) • f (x - z)) =
      -heatD3Convolution t h v w f (x - s • h) := by
  let g : V → F := fun z =>
    (-heatD3 t h v w (z + s • (-h))) • f (x - z)
  have htranslate := MeasureTheory.integral_add_right_eq_self
    (μ := volume) g (s • h)
  calc
    (∫ z : V, (-heatD3 t h v w (z + s • (-h))) • f (x - z)) =
        ∫ z : V, g z := by rfl
    _ = ∫ z : V, g (z + s • h) := htranslate.symm
    _ = ∫ z : V, -(heatD3 t h v w z • f (x - s • h - z)) := by
      apply integral_congr_ae
      filter_upwards with z
      have hk : z + s • h + s • (-h) = z := by
        rw [smul_neg]
        abel
      have hfarg : x - (z + s • h) = x - s • h - z := by abel
      simp only [g, hk, hfarg, neg_smul]
    _ = -heatD3Convolution t h v w f (x - s • h) := by
      rw [integral_neg]
      rfl

omit [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedSpace Real F] [CompleteSpace F] in
private theorem holder_shift_bound_heatPotential {alpha K : NNReal}
    {f : V → F} (hf : HolderWith K alpha f) (x y : V) :
    ‖f (x - y) - f x‖ ≤ (K : Real) * ‖y‖ ^ (alpha : Real) := by
  have hxy : dist (x - y) x = ‖y‖ := by
    rw [dist_eq_norm]
    have : (x - y) - x = -y := by abel
    rw [this, norm_neg]
  have h := hf.dist_le (x - y) x
  rw [dist_eq_norm, hxy] at h
  exact h

omit [CompleteSpace F] in
private theorem heatD3_path_integrable_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (h v w x : V) :
    Integrable
      (fun z : Real × V ↦
        (-heatD3 t h v w (z.2 + z.1 • (-h))) • f (x - z.2))
      ((volume.restrict (Ioc 0 1)).prod volume) := by
  let μ : Measure Real := volume.restrict (Ioc 0 1)
  let G : Real × V → F := fun z ↦
    (-heatD3 t h v w (z.2 + z.1 • (-h))) • f (x - z.2)
  let A : Real := ‖h‖ * ‖v‖ * ‖w‖ * (K : Real)
  let B : Real → Real := fun s ↦
    ‖h‖ * ‖v‖ * ‖w‖ * ‖f (x - s • h)‖
  let C : Real → Real := fun s ↦
    A * (∫ y : V, heatD3Holder alpha t y) +
      B s * (∫ y : V, heatD3Maj t y)
  have hfcont : Continuous f := hf.continuous halpha0
  have hGmeas : AEStronglyMeasurable G (μ.prod (volume : Measure V)) := by
    apply Continuous.aestronglyMeasurable
    unfold G heatD3 baseD3 baseHeat baseHeatMass heatScale
    fun_prop
  have hslice_int : ∀ s : Real, Integrable (fun y : V ↦ G (s, y)) := by
    intro s
    have hs :=
      (heatD3Convolution_int_of_holder halpha0 halpha1 ht hf h v w (x - s • h)).neg
        |>.comp_add_right (s • (-h))
    refine hs.congr (Eventually.of_forall fun y ↦ ?_)
    have hfarg : x - s • h - (y + s • (-h)) = x - y := by
      rw [smul_neg]
      abel
    simp only [G, hfarg, Pi.neg_apply, neg_smul]
  have hpoint : ∀ (s : Real) (y : V),
      ‖heatD3 t h v w y • f (x - s • h - y)‖ ≤
        A * heatD3Holder alpha t y + B s * heatD3Maj t y := by
    intro s y
    have hfvalue : ‖f (x - s • h - y)‖ ≤
        (K : Real) * ‖y‖ ^ (alpha : Real) + ‖f (x - s • h)‖ := by
      calc
        ‖f (x - s • h - y)‖ =
            ‖(f (x - s • h - y) - f (x - s • h)) +
              f (x - s • h)‖ := by rw [sub_add_cancel]
        _ ≤ ‖f (x - s • h - y) - f (x - s • h)‖ +
              ‖f (x - s • h)‖ := norm_add_le _ _
        _ ≤ (K : Real) * ‖y‖ ^ (alpha : Real) +
              ‖f (x - s • h)‖ := by
          gcongr
          exact holder_shift_bound_heatPotential hf (x - s • h) y
    rw [norm_smul]
    have hd3 := heatD3_bound ht h v w y
    have hd3holder := heatD3_holder_bound alpha ht h v w y
    calc
      ‖heatD3 t h v w y‖ * ‖f (x - s • h - y)‖ ≤
          ‖heatD3 t h v w y‖ *
            ((K : Real) * ‖y‖ ^ (alpha : Real) +
              ‖f (x - s • h)‖) := by
        gcongr
      _ = ((K : Real) *
            (‖heatD3 t h v w y‖ * ‖y‖ ^ (alpha : Real))) +
          ‖f (x - s • h)‖ * ‖heatD3 t h v w y‖ := by ring
      _ ≤ (K : Real) *
            (‖h‖ * ‖v‖ * ‖w‖ * heatD3Holder alpha t y) +
          ‖f (x - s • h)‖ *
            (‖h‖ * ‖v‖ * ‖w‖ * heatD3Maj t y) := by
        gcongr
      _ = A * heatD3Holder alpha t y + B s * heatD3Maj t y := by
        unfold A B
        ring
  have hslice_bound : ∀ s : Real,
      (∫ y : V, ‖G (s, y)‖) ≤ C s := by
    intro s
    let q : V → Real := fun y ↦
      ‖heatD3 t h v w y • f (x - s • h - y)‖
    have htranslate := MeasureTheory.integral_add_right_eq_self
      (μ := volume) q (s • (-h))
    have hleft_eq : (∫ y : V, ‖G (s, y)‖) = ∫ y : V, q y := by
      rw [← htranslate]
      apply integral_congr_ae
      filter_upwards with y
      have hfarg : x - s • h - (y + s • (-h)) = x - y := by
        rw [smul_neg]
        abel
      simp only [G, q, hfarg, norm_smul, Real.norm_eq_abs, abs_neg]
    have hmajor : Integrable (fun y : V ↦
        A * heatD3Holder alpha t y + B s * heatD3Maj t y) :=
      ((heatD3Holder_int (V := V) halpha1 ht).const_mul A).add
        ((heatD3Maj_int (V := V) ht).const_mul (B s))
    have hq : Integrable q := by
      have hs := heatD3Convolution_int_of_holder halpha0 halpha1 ht hf h v w
        (x - s • h)
      exact hs.norm
    rw [hleft_eq]
    calc
      (∫ y : V, q y) ≤
          ∫ y : V, A * heatD3Holder alpha t y + B s * heatD3Maj t y := by
        exact integral_mono hq hmajor (fun y ↦ hpoint s y)
      _ = C s := by
        have hfirst := (heatD3Holder_int (V := V) halpha1 ht).const_mul A
        have hsecond := (heatD3Maj_int (V := V) ht).const_mul (B s)
        unfold C
        rw [integral_add hfirst hsecond,
          integral_const_mul, integral_const_mul]
  have hCcont : Continuous C := by
    have hcenter : Continuous (fun s : Real ↦ f (x - s • h)) := by
      exact hfcont.comp (by fun_prop)
    unfold C B A
    exact continuous_const.add
      ((continuous_const.mul hcenter.norm).mul continuous_const)
  have hCint : Integrable C μ := by
    have hi := hCcont.intervalIntegrable (μ := volume)
      (a := (0 : Real)) (b := 1)
    change Integrable C (volume.restrict (Ioc (0 : Real) 1))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by norm_num : (0 : Real) ≤ 1)).mp hi |>.integrable
  have hCnonneg : ∀ s : Real, 0 ≤ C s := by
    intro s
    have hholder : 0 ≤ ∫ y : V, heatD3Holder alpha t y :=
      integral_nonneg (heatD3Holder_nonneg alpha ht)
    have hmaj : 0 ≤ ∫ y : V, heatD3Maj t y :=
      integral_nonneg (heatD3Maj_nonneg ht)
    unfold C A B
    exact add_nonneg
      (mul_nonneg (by positivity) hholder)
      (mul_nonneg (by positivity) hmaj)
  have houter : Integrable (fun s : Real ↦ ∫ y : V, ‖G (s, y)‖) μ := by
    refine hCint.mono hGmeas.norm.integral_prod_right' ?_
    filter_upwards with s
    rw [Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun y ↦ norm_nonneg (G (s, y))),
      Real.norm_eq_abs, abs_of_nonneg (hCnonneg s)]
    exact hslice_bound s
  exact (integrable_prod_iff hGmeas).2
    ⟨Eventually.of_forall hslice_int, houter⟩

theorem heatD2Convolution_space_sub_eq_integral_heatD3Convolution_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (h v w x : V) :
    heatD2Convolution t v w f (x - h) - heatD2Convolution t v w f x =
      ∫ s : Real in 0..1, -heatD3Convolution t h v w f (x - s • h) := by
  let μ : Measure Real := volume.restrict (Ioc 0 1)
  let G : Real × V → F := fun z ↦
    (-heatD3 t h v w (z.2 + z.1 • (-h))) • f (x - z.2)
  have hGint : Integrable G (μ.prod (volume : Measure V)) := by
    simpa only [G, μ] using
      heatD3_path_integrable_of_holder halpha0 halpha1 ht hf h v w x
  rw [heatD2Convolution_space_sub_eq_integral_kernel_diff_of_holder
    halpha0 halpha1 ht hf]
  calc
    (∫ z : V, (heatD2 t v w (z - h) - heatD2 t v w z) • f (x - z)) =
        ∫ z : V, (∫ s : Real in 0..1,
          -heatD3 t h v w (z + s • (-h))) • f (x - z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [heatD2_space_sub_eq_integral_heatD3]
    _ = ∫ z : V, ∫ s : Real in 0..1,
        (-heatD3 t h v w (z + s • (-h))) • f (x - z) := by
      apply integral_congr_ae
      filter_upwards with z
      exact (intervalIntegral.integral_smul_const
        (fun s : Real ↦ -heatD3 t h v w (z + s • (-h))) (f (x - z))).symm
    _ = ∫ z : V, (∫ s : Real, G (s, z) ∂μ) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [intervalIntegral.integral_of_le (by norm_num)]
    _ = ∫ s : Real, (∫ z : V, G (s, z)) ∂μ := by
      have huncurry : Integrable
          (Function.uncurry (fun s : Real ↦ fun z : V ↦ G (s, z)))
          (μ.prod (volume : Measure V)) := by
        exact hGint.congr <| Filter.Eventually.of_forall fun _ => rfl
      have hswap :
          (∫ s : Real, (∫ z : V, G (s, z)) ∂μ) =
            ∫ z : V, (∫ s : Real, G (s, z) ∂μ) :=
        integral_integral_swap huncurry
      exact hswap.symm
    _ = ∫ s : Real in 0..1, -heatD3Convolution t h v w f (x - s • h) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      apply integral_congr_ae
      filter_upwards with s
      simpa only [G] using integral_heatD3_path_eq_neg_heatD3Convolution t h v w f x s

omit [CompleteSpace F] in
theorem heatD3Convolution_path_intervalIntegrable_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (h v w x : V) :
    IntervalIntegrable
      (fun s : Real ↦ heatD3Convolution t h v w f (x - s • h)) volume 0 1 := by
  let μ : Measure Real := volume.restrict (Ioc 0 1)
  let G : Real × V → F := fun z ↦
    (-heatD3 t h v w (z.2 + z.1 • (-h))) • f (x - z.2)
  have hGint : Integrable G (μ.prod (volume : Measure V)) := by
    simpa only [G, μ] using
      heatD3_path_integrable_of_holder halpha0 halpha1 ht hf h v w x
  have hneg : Integrable
      (fun s : Real ↦ -heatD3Convolution t h v w f (x - s • h)) μ := by
    refine hGint.integral_prod_left.congr (Eventually.of_forall fun s ↦ ?_)
    simpa only [G] using integral_heatD3_path_eq_neg_heatD3Convolution t h v w f x s
  have hconv : Integrable
      (fun s : Real ↦ heatD3Convolution t h v w f (x - s • h)) μ := by
    refine hneg.neg.congr (Eventually.of_forall fun s ↦ ?_)
    simp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0 : Real) ≤ 1)]
  change Integrable _ (volume.restrict (Ioc (0 : Real) 1))
  exact hconv

theorem heatD2Convolution_space_sub_norm_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (h v w x : V) :
    ‖heatD2Convolution t v w f (x - h) - heatD2Convolution t v w f x‖ ≤
      ‖h‖ * ‖v‖ * ‖w‖ * (K : Real) * holderThirdHeatScale alpha t *
        heatC3Holder (V := V) alpha := by
  let M : Real :=
    ‖h‖ * ‖v‖ * ‖w‖ * (K : Real) * holderThirdHeatScale alpha t *
      heatC3Holder (V := V) alpha
  have hpath :=
    heatD3Convolution_path_intervalIntegrable_of_holder halpha0 halpha1 ht hf h v w x
  have hconst : IntervalIntegrable (fun _ : Real ↦ M) volume 0 1 :=
    (continuous_const : Continuous (fun _ : Real ↦ M)).intervalIntegrable
      (μ := volume) 0 1
  rw [heatD2Convolution_space_sub_eq_integral_heatD3Convolution_of_holder
    halpha0 halpha1 ht hf]
  calc
    ‖∫ s : Real in 0..1, -heatD3Convolution t h v w f (x - s • h)‖ ≤
        ∫ s : Real in 0..1, ‖-heatD3Convolution t h v w f (x - s • h)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _s : Real in 0..1, M := by
      refine intervalIntegral.integral_mono (by norm_num) hpath.neg.norm hconst ?_
      intro s
      dsimp only
      rw [norm_neg]
      simpa only [M] using
        heatD3Convolution_norm_of_holder halpha0 halpha1 ht hf h v w (x - s • h)
    _ = M := by simp
    _ = ‖h‖ * ‖v‖ * ‖w‖ * (K : Real) * holderThirdHeatScale alpha t *
        heatC3Holder (V := V) alpha := by rfl

theorem heatD2Convolution_space_sub_norm_le_recent_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) {f : V → F} (hf : HolderWith K alpha f)
    (h v w x : V) :
    ‖heatD2Convolution t v w f (x - h) - heatD2Convolution t v w f x‖ ≤
      2 * (‖v‖ * ‖w‖ * (K : Real) * holderHeatScale alpha t *
        heatC2Holder (V := V) alpha) := by
  calc
    ‖heatD2Convolution t v w f (x - h) - heatD2Convolution t v w f x‖ ≤
        ‖heatD2Convolution t v w f (x - h)‖ +
          ‖heatD2Convolution t v w f x‖ := norm_sub_le _ _
    _ ≤ (‖v‖ * ‖w‖ * (K : Real) * holderHeatScale alpha t *
          heatC2Holder (V := V) alpha) +
        (‖v‖ * ‖w‖ * (K : Real) * holderHeatScale alpha t *
          heatC2Holder (V := V) alpha) := by
      exact add_le_add
        (by
          rw [heatD2Convolution_eq_cancel_of_holder halpha0 halpha1 ht hf]
          exact heatD2Cancel_norm_of_holder halpha1 ht hf v w (x - h))
        (by
          rw [heatD2Convolution_eq_cancel_of_holder halpha0 halpha1 ht hf]
          exact heatD2Cancel_norm_of_holder halpha1 ht hf v w x)
    _ = 2 * (‖v‖ * ‖w‖ * (K : Real) * holderHeatScale alpha t *
        heatC2Holder (V := V) alpha) := by ring

omit [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F] in
private theorem holderHeatScale_intervalIntegrable {alpha : NNReal}
    (halpha0 : 0 < alpha) (a b : Real) :
    IntervalIntegrable (holderHeatScale alpha) volume a b := by
  unfold holderHeatScale
  apply intervalIntegral.intervalIntegrable_rpow'
  have ha : 0 < (alpha : Real) := by exact_mod_cast halpha0
  linarith

omit [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F] in
private theorem holderHeatScale_terminal_interval_int {alpha : NNReal}
    (halpha0 : 0 < alpha) {a b : Real} :
    ∫ s : Real in a..b, holderHeatScale alpha (b - s) =
      (2 / (alpha : Real)) * (b - a) ^ ((alpha : Real) / 2) := by
  rw [intervalIntegral.integral_comp_sub_left]
  have h := timeHolderHeatScale_int (t := b - a) halpha0
  rw [intervalIntegral.integral_comp_sub_left] at h
  simpa only [sub_self, sub_zero] using h

omit [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F] in
private theorem holderHeatScale_add_le {alpha : NNReal}
    (halpha1 : alpha ≤ 1) {u d : Real} (hu : 0 < u) (hd : 0 ≤ d) :
    holderHeatScale alpha (u + d) ≤ holderHeatScale alpha u := by
  unfold holderHeatScale
  apply Real.rpow_le_rpow_of_nonpos hu (le_add_of_nonneg_right hd)
  have halpha_real : (alpha : Real) ≤ 1 := by exact_mod_cast halpha1
  linarith

omit [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F] in
private theorem holderThirdHeatScale_intervalIntegrable_of_pos
    {alpha : NNReal} {a b : Real} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (holderThirdHeatScale alpha) volume a b := by
  unfold holderThirdHeatScale
  apply ContinuousOn.intervalIntegrable
  intro y hy
  apply (Real.continuousAt_rpow_const y ((alpha : Real) / 2 - 3 / 2)
    (Or.inl ?_)).continuousWithinAt
  rw [uIcc_of_le hab] at hy
  exact (ha.trans_le hy.1).ne'

def d2DuhamelSpaceHolderConst (alpha : NNReal) (v w : V) (K : NNReal) : Real :=
  ‖v‖ * ‖w‖ * (K : Real) *
    ((4 / (alpha : Real)) * heatC2Holder (V := V) alpha +
      (2 / (1 - (alpha : Real))) * heatC3Holder (V := V) alpha)

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem d2DuhamelSpaceHolderConst_nonneg {alpha : NNReal} (halpha : alpha ≤ 1)
    (v w : V) (K : NNReal) :
    0 ≤ d2DuhamelSpaceHolderConst alpha v w K := by
  have halpha_real : (alpha : Real) ≤ 1 := by exact_mod_cast halpha
  unfold d2DuhamelSpaceHolderConst
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
    (add_nonneg
      (mul_nonneg (div_nonneg (by norm_num) alpha.coe_nonneg)
        (heatC2Holder_nonneg (V := V) alpha))
      (mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr halpha_real))
        (heatC3Holder_nonneg (V := V) alpha)))

theorem heatD2Duhamel_space_sub_eq_integral {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (h v w x : V)
    (hmeas0 : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (t - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (t - s) v w (f s) (x - h))
      (volume.restrict (uIoc (0 : Real) t))) :
    heatD2Duhamel t v w f (x - h) - heatD2Duhamel t v w f x =
      ∫ s : Real in 0..t,
        heatD2Convolution (t - s) v w (f s) (x - h) -
          heatD2Convolution (t - s) v w (f s) x := by
  have h0 := heatD2Duhamel_int_of_holder halpha0 halpha1 ht f hf v w x hmeas0
  have h1 :=
    heatD2Duhamel_int_of_holder halpha0 halpha1 ht f hf v w (x - h) hmeas1
  unfold heatD2Duhamel
  exact (intervalIntegral.integral_sub h1 h0).symm

theorem heatD2Duhamel_space_sub_norm_le_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {t : Real} (ht : 0 < t) (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (h v w x : V)
    (hmeas0 : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (t - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (t - s) v w (f s) (x - h))
      (volume.restrict (uIoc (0 : Real) t))) :
    ‖heatD2Duhamel t v w f (x - h) - heatD2Duhamel t v w f x‖ ≤
      d2DuhamelSpaceHolderConst alpha v w K * ‖h‖ ^ (alpha : Real) := by
  have halpha_le : alpha ≤ 1 := halpha1.le
  have h0 := heatD2Duhamel_int_of_holder halpha0 halpha_le ht f hf v w x hmeas0
  have h1 :=
    heatD2Duhamel_int_of_holder halpha0 halpha_le ht f hf v w (x - h) hmeas1
  let q : Real → F := fun s ↦
    heatD2Convolution (t - s) v w (f s) (x - h) -
      heatD2Convolution (t - s) v w (f s) x
  have hq : IntervalIntegrable q volume 0 t := h1.sub h0
  rw [heatD2Duhamel_space_sub_eq_integral halpha0 halpha_le ht f hf h v w x
    hmeas0 hmeas1]
  change ‖∫ s : Real in 0..t, q s‖ ≤ _
  by_cases hh0 : ‖h‖ = 0
  · have hh : h = 0 := norm_eq_zero.mp hh0
    subst h
    have halpha_ne : (alpha : Real) ≠ 0 := by exact_mod_cast halpha0.ne'
    have hpow0 : (0 : Real) ^ (alpha : Real) = 0 :=
      Real.zero_rpow halpha_ne
    simp [q, hpow0]
  have hr : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
  let A2 : Real := 2 * (‖v‖ * ‖w‖ * (K : Real) *
    heatC2Holder (V := V) alpha)
  let A3 : Real := ‖v‖ * ‖w‖ * (K : Real) *
    heatC3Holder (V := V) alpha
  have hA2 : 0 ≤ A2 := by
    unfold A2
    exact mul_nonneg (by norm_num) <|
      mul_nonneg
        (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
        (heatC2Holder_nonneg (V := V) alpha)
  have hA3 : 0 ≤ A3 := by
    unfold A3
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
      (heatC3Holder_nonneg (V := V) alpha)
  by_cases hsplit : ‖h‖ ^ 2 ≤ t
  · let c : Real := t - ‖h‖ ^ 2
    have hc0 : 0 ≤ c := sub_nonneg.mpr hsplit
    have hct : c ≤ t := sub_le_self t (sq_nonneg ‖h‖)
    have hqe : IntervalIntegrable q volume 0 c := by
      apply hq.mono_set
      rw [uIcc_of_le hc0, uIcc_of_le ht.le]
      exact Icc_subset_Icc le_rfl hct
    have hqr : IntervalIntegrable q volume c t := by
      apply hq.mono_set
      rw [uIcc_of_le hct, uIcc_of_le ht.le]
      exact Icc_subset_Icc hc0 le_rfl
    have hscale2 : IntervalIntegrable
        (fun s : Real ↦ holderHeatScale alpha (t - s)) volume c t := by
      have hs :=
        (holderHeatScale_intervalIntegrable halpha0 0 (‖h‖ ^ 2)).comp_sub_left t
      simpa only [c, sub_zero, sub_sub_cancel] using hs.symm
    have hscale3 : IntervalIntegrable
        (fun s : Real ↦ holderThirdHeatScale alpha (t - s)) volume 0 c := by
      have hs :=
        (holderThirdHeatScale_intervalIntegrable_of_pos
          (sq_pos_of_pos hr) hsplit).comp_sub_left t
      simpa only [c, sub_self, sub_sub_cancel] using hs.symm
    have hearly :
        ‖∫ s : Real in 0..c, q s‖ ≤
          ∫ s : Real in 0..c,
            (‖h‖ * A3) * holderThirdHeatScale alpha (t - s) := by
      calc
        ‖∫ s : Real in 0..c, q s‖ ≤
            ∫ s : Real in 0..c, ‖q s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hc0
        _ ≤ ∫ s : Real in 0..c,
            (‖h‖ * A3) * holderThirdHeatScale alpha (t - s) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo hc0 hqe.norm
            (hscale3.const_mul (‖h‖ * A3))
          intro s hs
          have hst : 0 < t - s := sub_pos.mpr (hs.2.trans_le hct)
          have hfs : HolderWith K alpha (f s) :=
            hf s ⟨hs.1.le, (hs.2.trans_le hct).le⟩
          change ‖heatD2Convolution (t - s) v w (f s) (x - h) -
              heatD2Convolution (t - s) v w (f s) x‖ ≤ _
          refine (heatD2Convolution_space_sub_norm_le_of_holder
            halpha0 halpha_le hst hfs h v w x).trans_eq ?_
          unfold A3
          ring
    have hrecent :
        ‖∫ s : Real in c..t, q s‖ ≤
          ∫ s : Real in c..t, A2 * holderHeatScale alpha (t - s) := by
      calc
        ‖∫ s : Real in c..t, q s‖ ≤
            ∫ s : Real in c..t, ‖q s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hct
        _ ≤ ∫ s : Real in c..t, A2 * holderHeatScale alpha (t - s) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo hct hqr.norm
            (hscale2.const_mul A2)
          intro s hs
          have hst : 0 < t - s := sub_pos.mpr hs.2
          have hfs : HolderWith K alpha (f s) :=
            hf s ⟨hc0.trans_lt hs.1 |>.le, hs.2.le⟩
          change ‖heatD2Convolution (t - s) v w (f s) (x - h) -
              heatD2Convolution (t - s) v w (f s) x‖ ≤ _
          refine (heatD2Convolution_space_sub_norm_le_recent_of_holder
            halpha0 halpha_le hst hfs h v w x).trans_eq ?_
          unfold A2
          ring
    have hearly_scale :
        (∫ s : Real in 0..c,
          (‖h‖ * A3) * holderThirdHeatScale alpha (t - s)) ≤
        A3 * ((2 / (1 - (alpha : Real))) * ‖h‖ ^ (alpha : Real)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left]
      simp only [c, sub_zero, sub_sub_cancel]
      have hm := mul_holderThirdHeatScale_integral_le halpha1 hr hsplit
      calc
        (‖h‖ * A3) *
            ∫ y : Real in ‖h‖ ^ 2..t, holderThirdHeatScale alpha y =
            A3 * (‖h‖ *
              ∫ y : Real in ‖h‖ ^ 2..t, holderThirdHeatScale alpha y) := by ring
        _ ≤ A3 * ((2 / (1 - (alpha : Real))) *
            ‖h‖ ^ (alpha : Real)) := mul_le_mul_of_nonneg_left hm hA3
    have hrecent_scale :
        (∫ s : Real in c..t, A2 * holderHeatScale alpha (t - s)) =
        A2 * ((2 / (alpha : Real)) * ‖h‖ ^ (alpha : Real)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left]
      simp only [c, sub_self, sub_sub_cancel]
      rw [holderHeatScale_integral_sq halpha0 hr.le]
    have hadd := intervalIntegral.integral_add_adjacent_intervals hqe hqr
    calc
      ‖∫ s : Real in 0..t, q s‖ =
          ‖(∫ s : Real in 0..c, q s) + ∫ s : Real in c..t, q s‖ := by
        rw [hadd]
      _ ≤ ‖∫ s : Real in 0..c, q s‖ +
          ‖∫ s : Real in c..t, q s‖ := norm_add_le _ _
      _ ≤ (∫ s : Real in 0..c,
            (‖h‖ * A3) * holderThirdHeatScale alpha (t - s)) +
          ∫ s : Real in c..t, A2 * holderHeatScale alpha (t - s) :=
        add_le_add hearly hrecent
      _ ≤ A3 * ((2 / (1 - (alpha : Real))) * ‖h‖ ^ (alpha : Real)) +
          A2 * ((2 / (alpha : Real)) * ‖h‖ ^ (alpha : Real)) := by
        rw [hrecent_scale]
        gcongr
      _ = d2DuhamelSpaceHolderConst alpha v w K * ‖h‖ ^ (alpha : Real) := by
        unfold A2 A3 d2DuhamelSpaceHolderConst
        ring
  · have htr : t ≤ ‖h‖ ^ 2 := le_of_lt (lt_of_not_ge hsplit)
    have hscale : IntervalIntegrable
        (fun s : Real ↦ holderHeatScale alpha (t - s)) volume 0 t :=
      holderHeatScale_intble halpha0
    have hfull :
        ‖∫ s : Real in 0..t, q s‖ ≤
          ∫ s : Real in 0..t, A2 * holderHeatScale alpha (t - s) := by
      calc
        ‖∫ s : Real in 0..t, q s‖ ≤
            ∫ s : Real in 0..t, ‖q s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.le
        _ ≤ ∫ s : Real in 0..t, A2 * holderHeatScale alpha (t - s) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le hq.norm
            (hscale.const_mul A2)
          intro s hs
          have hst : 0 < t - s := sub_pos.mpr hs.2
          have hfs : HolderWith K alpha (f s) := hf s ⟨hs.1.le, hs.2.le⟩
          change ‖heatD2Convolution (t - s) v w (f s) (x - h) -
              heatD2Convolution (t - s) v w (f s) x‖ ≤ _
          refine (heatD2Convolution_space_sub_norm_le_recent_of_holder
            halpha0 halpha_le hst hfs h v w x).trans_eq ?_
          unfold A2
          ring
    have hpow : t ^ ((alpha : Real) / 2) ≤ ‖h‖ ^ (alpha : Real) := by
      have hmono := Real.rpow_le_rpow ht.le htr
        (by positivity : 0 ≤ (alpha : Real) / 2)
      calc
        t ^ ((alpha : Real) / 2) ≤ (‖h‖ ^ 2) ^ ((alpha : Real) / 2) := hmono
        _ = ‖h‖ ^ (alpha : Real) := by
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_mul hr.le]
          congr 1
          ring
    calc
      ‖∫ s : Real in 0..t, q s‖ ≤
          ∫ s : Real in 0..t, A2 * holderHeatScale alpha (t - s) := hfull
      _ = A2 * ((2 / (alpha : Real)) * t ^ ((alpha : Real) / 2)) := by
        rw [intervalIntegral.integral_const_mul,
          timeHolderHeatScale_int halpha0]
      _ ≤ A2 * ((2 / (alpha : Real)) * ‖h‖ ^ (alpha : Real)) := by
        gcongr
      _ ≤ d2DuhamelSpaceHolderConst alpha v w K * ‖h‖ ^ (alpha : Real) := by
        unfold A2 d2DuhamelSpaceHolderConst
        have hlate : 0 ≤ (2 / (1 - (alpha : Real))) *
            heatC3Holder (V := V) alpha := by
          exact mul_nonneg
            (div_nonneg (by norm_num)
              (sub_nonneg.mpr (by exact_mod_cast halpha1.le)))
            (heatC3Holder_nonneg (V := V) alpha)
        calc
          2 * (‖v‖ * ‖w‖ * (K : Real) * heatC2Holder alpha) *
              (2 / (alpha : Real) * ‖h‖ ^ (alpha : Real)) =
              (‖v‖ * ‖w‖ * (K : Real)) *
                ((4 / (alpha : Real)) * heatC2Holder alpha) *
                  ‖h‖ ^ (alpha : Real) := by ring
          _ ≤ (‖v‖ * ‖w‖ * (K : Real)) *
                ((4 / (alpha : Real)) * heatC2Holder alpha +
                  (2 / (1 - (alpha : Real))) * heatC3Holder alpha) *
                ‖h‖ ^ (alpha : Real) := by
            gcongr
            exact le_add_of_nonneg_right hlate

theorem heatD2Duhamel_norm_sub_le_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {t : Real} (ht : 0 < t) (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (v w x y : V)
    (hmeasx : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (t - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeasy : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (t - s) v w (f s) y)
      (volume.restrict (uIoc (0 : Real) t))) :
    ‖heatD2Duhamel t v w f y - heatD2Duhamel t v w f x‖ ≤
      d2DuhamelSpaceHolderConst alpha v w K * ‖y - x‖ ^ (alpha : Real) := by
  have h := heatD2Duhamel_space_sub_norm_le_of_holder
    halpha0 halpha1 ht f hf (x - y) v w x hmeasx (by
      simpa only [sub_sub_cancel] using hmeasy)
  simpa only [sub_sub_cancel, norm_sub_rev] using h

theorem heatD2Convolution_time_add_sub_eq_cancel_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t d : Real} (ht : 0 < t) (hd : 0 ≤ d)
    {f : V → F} (hf : HolderWith K alpha f) (v w x : V) :
    heatD2Convolution (t + d) v w f x - heatD2Convolution t v w f x =
      ∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
        (f (x - y) - f x) := by
  have htplus : 0 < t + d := ht.trans_le (le_add_of_nonneg_right hd)
  have hrawplus := heatD2Convolution_int_of_holder halpha0 halpha1 htplus hf v w x
  have hrawnow := heatD2Convolution_int_of_holder halpha0 halpha1 ht hf v w x
  have hker := (heatD2_int htplus v w).sub (heatD2_int ht v w)
  have hconst := hker.smul_const (f x)
  have hrawdiff := hrawplus.sub hrawnow
  have hcancel : Integrable (fun y : V ↦
      (heatD2 (t + d) v w y - heatD2 t v w y) •
        (f (x - y) - f x)) := by
    refine (hrawdiff.sub hconst).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply, sub_smul, smul_sub]
  unfold heatD2Convolution
  rw [← integral_sub hrawplus hrawnow]
  calc
    (∫ y : V, heatD2 (t + d) v w y • f (x - y) -
        heatD2 t v w y • f (x - y)) =
        ∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
          (f (x - y) - f x) +
            (heatD2 (t + d) v w y - heatD2 t v w y) • f x := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [sub_smul, smul_sub]
      module
    _ = (∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
          (f (x - y) - f x)) +
        ∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) • f x :=
      integral_add hcancel hconst
    _ = ∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
        (f (x - y) - f x) := by
      rw [integral_smul_const, integral_sub (heatD2_int htplus v w)
        (heatD2_int ht v w), integral_heatD2_zero htplus,
        integral_heatD2_zero ht, sub_zero, zero_smul, add_zero]

theorem heatD2Convolution_time_add_sub_norm_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t d : Real} (ht : 0 < t) (hd : 0 ≤ d)
    {f : V → F} (hf : HolderWith K alpha f) (v w x : V) :
    ‖heatD2Convolution (t + d) v w f x - heatD2Convolution t v w f x‖ ≤
      d * ‖v‖ * ‖w‖ * (K : Real) * holderSecondTimeHeatScale alpha t *
        heatC2DtHolder (V := V) alpha := by
  rw [heatD2Convolution_time_add_sub_eq_cancel_of_holder
    halpha0 halpha1 ht hd hf]
  have hmajor :=
    (heatD2_time_add_diff_holder_int halpha1 ht hd v w).const_mul (K : Real)
  calc
    ‖∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
        (f (x - y) - f x)‖ ≤
      ∫ y : V, (K : Real) *
        (‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
          ‖y‖ ^ (alpha : Real)) := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have hshift := holder_shift_bound_heatPotential hf x y
      rw [← Real.norm_eq_abs]
      calc
        ‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
            ‖f (x - y) - f x‖ ≤
          ‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
            ((K : Real) * ‖y‖ ^ (alpha : Real)) := by gcongr
        _ = (K : Real) *
            (‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
              ‖y‖ ^ (alpha : Real)) := by ring
    _ ≤ (K : Real) *
        (d * ‖v‖ * ‖w‖ * holderSecondTimeHeatScale alpha t *
          heatC2DtHolder (V := V) alpha) := by
      rw [integral_const_mul]
      gcongr
      exact heatD2_time_add_diff_holder halpha1 ht hd v w
    _ = d * ‖v‖ * ‖w‖ * (K : Real) * holderSecondTimeHeatScale alpha t *
        heatC2DtHolder (V := V) alpha := by ring

def d2DuhamelTimeHolderConst (alpha : NNReal) (v w : V) (K : NNReal) : Real :=
  ‖v‖ * ‖w‖ * (K : Real) *
    ((6 / (alpha : Real)) * heatC2Holder (V := V) alpha +
      (2 / (2 - (alpha : Real))) * heatC2DtHolder (V := V) alpha)

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem d2DuhamelTimeHolderConst_nonneg {alpha : NNReal} (halpha : alpha ≤ 1)
    (v w : V) (K : NNReal) :
    0 ≤ d2DuhamelTimeHolderConst alpha v w K := by
  have halpha_real : (alpha : Real) ≤ 1 := by exact_mod_cast halpha
  have hfirst : 0 ≤ (6 / (alpha : Real)) * heatC2Holder (V := V) alpha :=
    mul_nonneg (div_nonneg (by norm_num) alpha.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  have hsecond : 0 ≤ (2 / (2 - (alpha : Real))) *
      heatC2DtHolder (V := V) alpha :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith))
      (heatC2DtHolder_nonneg (V := V) alpha)
  unfold d2DuhamelTimeHolderConst
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
    (add_nonneg hfirst hsecond)

theorem heatD2Duhamel_time_add_sub_eq {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 < tau) (hd : 0 ≤ d)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hmeasplus : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) (tau + d))))
    (hmeasnow : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) tau))) :
    heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x =
      (∫ s : Real in 0..tau,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x) +
      ∫ s : Real in tau..tau + d,
        heatD2Convolution (tau + d - s) v w (f s) x := by
  have htplus : 0 < tau + d := htau.trans_le (le_add_of_nonneg_right hd)
  have hplus := heatD2Duhamel_int_of_holder halpha0 halpha1 htplus f hf v w x hmeasplus
  have hfnow : ∀ s ∈ Icc (0 : Real) tau, HolderWith K alpha (f s) := by
    intro s hs
    exact hf s ⟨hs.1, hs.2.trans (le_add_of_nonneg_right hd)⟩
  have hnow := heatD2Duhamel_int_of_holder halpha0 halpha1 htau f hfnow v w x hmeasnow
  have hplusOld : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume 0 tau := by
    apply hplus.mono_set
    rw [uIcc_of_le htau.le, uIcc_of_le htplus.le]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right hd)
  have hplusNew : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume tau (tau + d) := by
    apply hplus.mono_set
    rw [uIcc_of_le (le_add_of_nonneg_right hd), uIcc_of_le htplus.le]
    exact Icc_subset_Icc htau.le le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals hplusOld hplusNew
  have holdsub := intervalIntegral.integral_sub hplusOld hnow
  unfold heatD2Duhamel
  calc
    (∫ s : Real in 0..tau + d, heatD2Convolution (tau + d - s) v w (f s) x) -
        ∫ s : Real in 0..tau, heatD2Convolution (tau - s) v w (f s) x =
      ((∫ s : Real in 0..tau, heatD2Convolution (tau + d - s) v w (f s) x) +
        ∫ s : Real in tau..tau + d,
          heatD2Convolution (tau + d - s) v w (f s) x) -
        ∫ s : Real in 0..tau, heatD2Convolution (tau - s) v w (f s) x := by
      rw [hadd]
    _ = (∫ s : Real in 0..tau,
        heatD2Convolution (tau + d - s) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x) +
        ∫ s : Real in tau..tau + d,
          heatD2Convolution (tau + d - s) v w (f s) x := by
      rw [holdsub]
      abel
    _ = (∫ s : Real in 0..tau,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x) +
        ∫ s : Real in tau..tau + d,
          heatD2Convolution (tau + d - s) v w (f s) x := by
      simp only [sub_add_eq_add_sub]

private theorem heatD2Duhamel_time_add_sub_norm_le_large
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 < tau) (htd : tau ≤ d)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hmeasplus : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) (tau + d))))
    (hmeasnow : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) tau))) :
    ‖heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x‖ ≤
      d2DuhamelTimeHolderConst alpha v w K * d ^ ((alpha : Real) / 2) := by
  have hd : 0 < d := htau.trans_le htd
  have htplus : 0 < tau + d := htau.trans (lt_add_of_pos_right tau hd)
  have hfnow : ∀ s ∈ Icc (0 : Real) tau, HolderWith K alpha (f s) := by
    intro s hs
    exact hf s ⟨hs.1, hs.2.trans (le_add_of_nonneg_right hd.le)⟩
  have hplus := heatD2Duhamel_norm_of_holder
    halpha0 halpha1 htplus f hf v w x hmeasplus
  have hnow := heatD2Duhamel_norm_of_holder
    halpha0 halpha1 htau f hfnow v w x hmeasnow
  let p : Real := (alpha : Real) / 2
  have hp0 : 0 ≤ p := by
    dsimp [p]
    positivity
  have hp1 : p ≤ 1 := by
    have halpha_real : (alpha : Real) ≤ 1 := by exact_mod_cast halpha1
    dsimp [p]
    linarith
  have htauPow : tau ^ p ≤ d ^ p :=
    Real.rpow_le_rpow htau.le htd hp0
  have htplusPow : (tau + d) ^ p ≤ 2 * d ^ p := by
    calc
      (tau + d) ^ p ≤ (2 * d) ^ p := by
        apply Real.rpow_le_rpow htplus.le
        · linarith
        · exact hp0
      _ = 2 ^ p * d ^ p := Real.mul_rpow (by norm_num) hd.le
      _ ≤ 2 * d ^ p := by
        gcongr
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : Real) ≤ 2) hp1
  have hduh : 0 ≤ d2DuhamelHolderConst alpha v w K := by
    unfold d2DuhamelHolderConst
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  calc
    ‖heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x‖ ≤
        ‖heatD2Duhamel (tau + d) v w f x‖ + ‖heatD2Duhamel tau v w f x‖ :=
      norm_sub_le _ _
    _ ≤ d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * (tau + d) ^ p) +
        d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * tau ^ p) := add_le_add hplus hnow
    _ ≤ d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * (2 * d ^ p)) +
        d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * d ^ p) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htplusPow (by positivity)) hduh)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htauPow (by positivity)) hduh)
    _ ≤ d2DuhamelTimeHolderConst alpha v w K * d ^ p := by
      unfold d2DuhamelHolderConst d2DuhamelTimeHolderConst
      have hlate : 0 ≤ (2 / (2 - (alpha : Real))) *
          heatC2DtHolder (V := V) alpha := by
        have halpha_real : (alpha : Real) ≤ 1 := by exact_mod_cast halpha1
        exact mul_nonneg (div_nonneg (by norm_num) (by linarith))
          (heatC2DtHolder_nonneg (V := V) alpha)
      have hbase : 0 ≤ ‖v‖ * ‖w‖ * (K : Real) := by positivity
      have hpow : 0 ≤ d ^ p := Real.rpow_nonneg hd.le p
      calc
        (‖v‖ * ‖w‖ * (K : Real) * heatC2Holder alpha) *
              (2 / (alpha : Real) * (2 * d ^ p)) +
            (‖v‖ * ‖w‖ * (K : Real) * heatC2Holder alpha) *
              (2 / (alpha : Real) * d ^ p) =
            (‖v‖ * ‖w‖ * (K : Real)) *
              ((6 / (alpha : Real)) * heatC2Holder alpha) * d ^ p := by ring
        _ ≤ (‖v‖ * ‖w‖ * (K : Real)) *
              ((6 / (alpha : Real)) * heatC2Holder alpha +
                (2 / (2 - (alpha : Real))) * heatC2DtHolder alpha) *
              d ^ p := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlate) hbase) hpow

private theorem heatD2Duhamel_time_add_new_norm_le
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 ≤ tau) (hd : 0 < d) (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hnew : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume tau (tau + d)) :
    ‖∫ s : Real in tau..tau + d,
        heatD2Convolution (tau + d - s) v w (f s) x‖ ≤
      d2DuhamelHolderConst alpha v w K *
        ((2 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) := by
  have hscale : IntervalIntegrable
      (fun s : Real ↦ holderHeatScale alpha (tau + d - s))
      volume tau (tau + d) := by
    have hs :=
      (holderHeatScale_intervalIntegrable halpha0 0 d).comp_sub_left (tau + d)
    simpa only [sub_zero, add_sub_cancel_right] using hs.symm
  calc
    ‖∫ s : Real in tau..tau + d,
        heatD2Convolution (tau + d - s) v w (f s) x‖ ≤
      ∫ s : Real in tau..tau + d,
        ‖heatD2Convolution (tau + d - s) v w (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm
        (le_add_of_nonneg_right hd.le)
    _ ≤ ∫ s : Real in tau..tau + d,
        d2DuhamelHolderConst alpha v w K *
          holderHeatScale alpha (tau + d - s) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo
        (le_add_of_nonneg_right hd.le) hnew.norm
        (hscale.const_mul (d2DuhamelHolderConst alpha v w K))
      intro s hs
      have htime : 0 < tau + d - s := sub_pos.mpr hs.2
      rw [heatD2Convolution_eq_cancel_of_holder halpha0 halpha1 htime
        (hf s ⟨htau.trans hs.1.le, hs.2.le⟩) v w x]
      refine (heatD2Cancel_norm_of_holder halpha1 htime
        (hf s ⟨htau.trans hs.1.le, hs.2.le⟩) v w x).trans_eq ?_
      unfold d2DuhamelHolderConst
      ring
    _ = d2DuhamelHolderConst alpha v w K *
        ((2 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) := by
      rw [intervalIntegral.integral_const_mul,
        holderHeatScale_terminal_interval_int halpha0, add_sub_cancel_left]

private theorem heatD2Duhamel_time_add_late_norm_le
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (hd : 0 < d) (hdt : d < tau)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hq : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume 0 (tau - d)) :
    ‖∫ s : Real in 0..tau - d,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ ≤
      (‖v‖ * ‖w‖ * (K : Real) * heatC2DtHolder (V := V) alpha) *
        ((2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2)) := by
  let B : Real := ‖v‖ * ‖w‖ * (K : Real) * heatC2DtHolder (V := V) alpha
  have hB : 0 ≤ B := by
    unfold B
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
      (heatC2DtHolder_nonneg (V := V) alpha)
  have hscale0 := holderSecondTimeHeatScale_intervalIntegrable
    (alpha := alpha) hd hdt.le
  have hscale : IntervalIntegrable
      (fun s : Real ↦ holderSecondTimeHeatScale alpha (tau - s))
      volume 0 (tau - d) := by
    have hs := hscale0.comp_sub_left tau
    simpa only [sub_self] using hs.symm
  have halpha2 : alpha < 2 := halpha1.trans_lt (by norm_num)
  calc
    ‖∫ s : Real in 0..tau - d,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ ≤
      ∫ s : Real in 0..tau - d,
        ‖heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (sub_nonneg.mpr hdt.le)
    _ ≤ ∫ s : Real in 0..tau - d,
        (d * B) * holderSecondTimeHeatScale alpha (tau - s) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo
        (sub_nonneg.mpr hdt.le) hq.norm (hscale.const_mul (d * B))
      intro s hs
      have htime : 0 < tau - s := by linarith [hs.2]
      have hfs : HolderWith K alpha (f s) :=
        hf s ⟨hs.1.le, by linarith [hs.2]⟩
      refine (heatD2Convolution_time_add_sub_norm_le_of_holder
        halpha0 halpha1 htime hd.le hfs v w x).trans_eq ?_
      unfold B
      ring_nf
    _ = B * (d *
        ∫ u : Real in d..tau, holderSecondTimeHeatScale alpha u) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left]
      simp only [sub_sub_cancel]
      ring_nf
    _ ≤ B * ((2 / (2 - (alpha : Real))) *
        d ^ ((alpha : Real) / 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_holderSecondTimeHeatScale_integral_le halpha2 hd hdt.le) hB
    _ = (‖v‖ * ‖w‖ * (K : Real) * heatC2DtHolder alpha) *
        ((2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2)) := by
      rfl

private theorem heatD2Duhamel_time_add_near_norm_le
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (hd : 0 < d) (hdt : d < tau)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hq : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume (tau - d) tau) :
    ‖∫ s : Real in tau - d..tau,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ ≤
      d2DuhamelHolderConst alpha v w K *
        ((4 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) := by
  have hscale : IntervalIntegrable
      (fun s : Real ↦ holderHeatScale alpha (tau - s))
      volume (tau - d) tau := by
    have hs :=
      (holderHeatScale_intervalIntegrable halpha0 0 d).comp_sub_left tau
    simpa only [sub_zero] using hs.symm
  have hC : 0 ≤ d2DuhamelHolderConst alpha v w K := by
    unfold d2DuhamelHolderConst
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  calc
    ‖∫ s : Real in tau - d..tau,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ ≤
      ∫ s : Real in tau - d..tau,
        ‖heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (sub_le_self tau hd.le)
    _ ≤ ∫ s : Real in tau - d..tau,
        (2 * d2DuhamelHolderConst alpha v w K) *
          holderHeatScale alpha (tau - s) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo
        (sub_le_self tau hd.le) hq.norm
        (hscale.const_mul (2 * d2DuhamelHolderConst alpha v w K))
      intro s hs
      have htime : 0 < tau - s := sub_pos.mpr hs.2
      have htimeplus : 0 < (tau - s) + d :=
        htime.trans_le (le_add_of_nonneg_right hd.le)
      have hfs : HolderWith K alpha (f s) :=
        hf s ⟨by linarith [hs.1, hdt], by linarith [hs.2]⟩
      have hplus : ‖heatD2Convolution ((tau - s) + d) v w (f s) x‖ ≤
          d2DuhamelHolderConst alpha v w K *
            holderHeatScale alpha ((tau - s) + d) := by
        rw [heatD2Convolution_eq_cancel_of_holder
          halpha0 halpha1 htimeplus hfs v w x]
        refine (heatD2Cancel_norm_of_holder halpha1 htimeplus hfs v w x).trans_eq ?_
        unfold d2DuhamelHolderConst
        ring
      have hnow : ‖heatD2Convolution (tau - s) v w (f s) x‖ ≤
          d2DuhamelHolderConst alpha v w K * holderHeatScale alpha (tau - s) := by
        rw [heatD2Convolution_eq_cancel_of_holder halpha0 halpha1 htime hfs v w x]
        refine (heatD2Cancel_norm_of_holder halpha1 htime hfs v w x).trans_eq ?_
        unfold d2DuhamelHolderConst
        ring
      have hscaleAdd := holderHeatScale_add_le halpha1 htime hd.le
      calc
        ‖heatD2Convolution ((tau - s) + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x‖ ≤
          ‖heatD2Convolution ((tau - s) + d) v w (f s) x‖ +
            ‖heatD2Convolution (tau - s) v w (f s) x‖ := norm_sub_le _ _
        _ ≤ d2DuhamelHolderConst alpha v w K *
              holderHeatScale alpha ((tau - s) + d) +
            d2DuhamelHolderConst alpha v w K *
              holderHeatScale alpha (tau - s) := add_le_add hplus hnow
        _ ≤ d2DuhamelHolderConst alpha v w K * holderHeatScale alpha (tau - s) +
            d2DuhamelHolderConst alpha v w K * holderHeatScale alpha (tau - s) := by
          gcongr
        _ = (2 * d2DuhamelHolderConst alpha v w K) *
            holderHeatScale alpha (tau - s) := by ring
    _ = d2DuhamelHolderConst alpha v w K *
        ((4 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) := by
      rw [intervalIntegral.integral_const_mul,
        holderHeatScale_terminal_interval_int halpha0, sub_sub_cancel]
      ring

private theorem heatD2Duhamel_time_add_sub_norm_le_small
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 < tau) (hd : 0 < d) (hdt : d < tau)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hmeasplus : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) (tau + d))))
    (hmeasnow : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) tau))) :
    ‖heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x‖ ≤
      d2DuhamelTimeHolderConst alpha v w K * d ^ ((alpha : Real) / 2) := by
  have htplus : 0 < tau + d := htau.trans (lt_add_of_pos_right tau hd)
  have hplus := heatD2Duhamel_int_of_holder
    halpha0 halpha1 htplus f hf v w x hmeasplus
  have hfnow : ∀ s ∈ Icc (0 : Real) tau, HolderWith K alpha (f s) := by
    intro s hs
    exact hf s ⟨hs.1, hs.2.trans (le_add_of_nonneg_right hd.le)⟩
  have hnow := heatD2Duhamel_int_of_holder
    halpha0 halpha1 htau f hfnow v w x hmeasnow
  have hplusOld : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume 0 tau := by
    apply hplus.mono_set
    rw [uIcc_of_le htau.le, uIcc_of_le htplus.le]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right hd.le)
  have hnew : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume tau (tau + d) := by
    apply hplus.mono_set
    rw [uIcc_of_le (le_add_of_nonneg_right hd.le), uIcc_of_le htplus.le]
    exact Icc_subset_Icc htau.le le_rfl
  have hq : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume 0 tau := by
    have hraw := hplusOld.sub hnow
    refine hraw.congr ?_
    intro s _
    ring_nf
  have hlate : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume 0 (tau - d) := by
    apply hq.mono_set
    rw [uIcc_of_le (sub_nonneg.mpr hdt.le), uIcc_of_le htau.le]
    exact Icc_subset_Icc le_rfl (sub_le_self tau hd.le)
  have hnear : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume (tau - d) tau := by
    apply hq.mono_set
    rw [uIcc_of_le (sub_le_self tau hd.le), uIcc_of_le htau.le]
    exact Icc_subset_Icc (sub_nonneg.mpr hdt.le) le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hlate hnear
  have hlateBound := heatD2Duhamel_time_add_late_norm_le
    halpha0 halpha1 hd hdt f hf v w x hlate
  have hnearBound := heatD2Duhamel_time_add_near_norm_le
    halpha0 halpha1 hd hdt f hf v w x hnear
  have hnewBound := heatD2Duhamel_time_add_new_norm_le
    halpha0 halpha1 htau.le hd f hf v w x hnew
  rw [heatD2Duhamel_time_add_sub_eq halpha0 halpha1 htau hd.le
    f hf v w x hmeasplus hmeasnow, ← hsplit]
  calc
    ‖((∫ s : Real in 0..tau - d,
          heatD2Convolution (tau - s + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x) +
        ∫ s : Real in tau - d..tau,
          heatD2Convolution (tau - s + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x) +
      ∫ s : Real in tau..tau + d,
        heatD2Convolution (tau + d - s) v w (f s) x‖ ≤
      ‖∫ s : Real in 0..tau - d,
          heatD2Convolution (tau - s + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x‖ +
        ‖∫ s : Real in tau - d..tau,
          heatD2Convolution (tau - s + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x‖ +
        ‖∫ s : Real in tau..tau + d,
          heatD2Convolution (tau + d - s) v w (f s) x‖ := by
      exact (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖v‖ * ‖w‖ * (K : Real) * heatC2DtHolder alpha) *
          ((2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2)) +
        d2DuhamelHolderConst alpha v w K *
          ((4 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) +
        d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) :=
      add_le_add (add_le_add hlateBound hnearBound) hnewBound
    _ = d2DuhamelTimeHolderConst alpha v w K * d ^ ((alpha : Real) / 2) := by
      unfold d2DuhamelHolderConst d2DuhamelTimeHolderConst
      ring

theorem heatD2Duhamel_time_add_sub_norm_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 < tau) (hd : 0 ≤ d)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hmeasplus : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) (tau + d))))
    (hmeasnow : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) tau))) :
    ‖heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x‖ ≤
      d2DuhamelTimeHolderConst alpha v w K * d ^ ((alpha : Real) / 2) := by
  by_cases hd0 : d = 0
  · subst d
    simp only [add_zero, sub_self, norm_zero]
    rw [Real.zero_rpow]
    · simp
    · positivity
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  by_cases htd : tau ≤ d
  · exact heatD2Duhamel_time_add_sub_norm_le_large
      halpha0 halpha1 htau htd f hf v w x hmeasplus hmeasnow
  · exact heatD2Duhamel_time_add_sub_norm_le_small
      halpha0 halpha1 htau hdpos (lt_of_not_ge htd)
      f hf v w x hmeasplus hmeasnow

theorem heatD2Duhamel_time_norm_sub_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {s t : Real} (hs : 0 < s) (ht : 0 < t)
    (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) (max s t), HolderWith K alpha (f r))
    (v w x : V)
    (hmeass : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (s - r) v w (f r) x)
      (volume.restrict (uIoc (0 : Real) s)))
    (hmeast : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) x)
      (volume.restrict (uIoc (0 : Real) t))) :
    ‖heatD2Duhamel t v w f x - heatD2Duhamel s v w f x‖ ≤
      d2DuhamelTimeHolderConst alpha v w K *
        |t - s| ^ ((alpha : Real) / 2) := by
  rcases le_total s t with hst | hts
  · have heq : s + (t - s) = t := by ring
    have hf' : ∀ r ∈ Icc (0 : Real) (s + (t - s)),
        HolderWith K alpha (f r) := by
      rw [heq]
      simpa only [max_eq_right hst] using hf
    have h := heatD2Duhamel_time_add_sub_norm_le_of_holder
      halpha0 halpha1 hs (sub_nonneg.mpr hst) f hf' v w x (by
        simpa only [heq] using hmeast) hmeass
    simpa only [heq, abs_of_nonneg (sub_nonneg.mpr hst)] using h
  · have heq : t + (s - t) = s := by ring
    have hf' : ∀ r ∈ Icc (0 : Real) (t + (s - t)),
        HolderWith K alpha (f r) := by
      rw [heq]
      simpa only [max_eq_left hts] using hf
    have h := heatD2Duhamel_time_add_sub_norm_le_of_holder
      halpha0 halpha1 ht (sub_nonneg.mpr hts) f hf' v w x (by
        simpa only [heq] using hmeass) hmeast
    simpa only [heq, norm_sub_rev,
      abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using h

def d2DuhamelParabolicHolderConst (alpha : NNReal) (v w : V) (K : NNReal) : Real :=
  d2DuhamelSpaceHolderConst alpha v w K + d2DuhamelTimeHolderConst alpha v w K

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem d2DuhamelParabolicHolderConst_nonneg {alpha : NNReal} (halpha : alpha ≤ 1)
    (v w : V) (K : NNReal) :
    0 ≤ d2DuhamelParabolicHolderConst alpha v w K := by
  exact add_nonneg (d2DuhamelSpaceHolderConst_nonneg (V := V) halpha v w K)
    (d2DuhamelTimeHolderConst_nonneg (V := V) halpha v w K)

theorem heatD2Duhamel_parabolic_norm_sub_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {s t : Real} (hs : 0 < s) (ht : 0 < t)
    (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) (max s t), HolderWith K alpha (f r))
    (v w x y : V)
    (hmeastx : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) x)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeasty : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) y)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeassy : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (s - r) v w (f r) y)
      (volume.restrict (uIoc (0 : Real) s))) :
    ‖heatD2Duhamel t v w f x - heatD2Duhamel s v w f y‖ ≤
      d2DuhamelParabolicHolderConst alpha v w K *
        (max (|t - s| ^ (1 / 2 : Real)) ‖x - y‖) ^ (alpha : Real) := by
  have halpha_le : alpha ≤ 1 := halpha1.le
  have hft : ∀ r ∈ Icc (0 : Real) t, HolderWith K alpha (f r) := by
    intro r hr
    exact hf r ⟨hr.1, hr.2.trans (le_max_right s t)⟩
  have hspace := heatD2Duhamel_norm_sub_le_of_holder
    halpha0 halpha1 ht f hft v w x y hmeastx hmeasty
  have htime := heatD2Duhamel_time_norm_sub_le_of_holder
    halpha0 halpha_le hs ht f hf v w y hmeassy hmeasty
  let D : Real := max (|t - s| ^ (1 / 2 : Real)) ‖x - y‖
  have hspaceD : ‖x - y‖ ^ (alpha : Real) ≤ D ^ (alpha : Real) := by
    apply Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) alpha.coe_nonneg
  have htimeD : |t - s| ^ ((alpha : Real) / 2) ≤ D ^ (alpha : Real) := by
    have hhalf : |t - s| ^ (1 / 2 : Real) ≤ D := le_max_left _ _
    calc
      |t - s| ^ ((alpha : Real) / 2) =
          (|t - s| ^ (1 / 2 : Real)) ^ (alpha : Real) := by
        rw [← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring
      _ ≤ D ^ (alpha : Real) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
          hhalf alpha.coe_nonneg
  have hCs := d2DuhamelSpaceHolderConst_nonneg (V := V) halpha_le v w K
  have hCt := d2DuhamelTimeHolderConst_nonneg (V := V) halpha_le v w K
  calc
    ‖heatD2Duhamel t v w f x - heatD2Duhamel s v w f y‖ =
        ‖(heatD2Duhamel t v w f x - heatD2Duhamel t v w f y) +
          (heatD2Duhamel t v w f y - heatD2Duhamel s v w f y)‖ := by
      congr 1
      abel
    _ ≤ ‖heatD2Duhamel t v w f x - heatD2Duhamel t v w f y‖ +
          ‖heatD2Duhamel t v w f y - heatD2Duhamel s v w f y‖ := norm_add_le _ _
    _ ≤ d2DuhamelSpaceHolderConst alpha v w K * ‖x - y‖ ^ (alpha : Real) +
        d2DuhamelTimeHolderConst alpha v w K * |t - s| ^ ((alpha : Real) / 2) :=
      add_le_add (by simpa only [norm_sub_rev] using hspace) htime
    _ ≤ d2DuhamelSpaceHolderConst alpha v w K * D ^ (alpha : Real) +
        d2DuhamelTimeHolderConst alpha v w K * D ^ (alpha : Real) :=
      add_le_add (mul_le_mul_of_nonneg_left hspaceD hCs)
        (mul_le_mul_of_nonneg_left htimeD hCt)
    _ = d2DuhamelParabolicHolderConst alpha v w K * D ^ (alpha : Real) := by
      unfold d2DuhamelParabolicHolderConst
      ring

def heatD2DuhamelField (v w : V) (f : Real → V → F) : ParabolicPoint V → F :=
  fun p ↦ heatD2Duhamel p.time v w f p.space

theorem heatD2DuhamelField_holderOnWith_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (v w : V)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderOnWith (Real.toNNReal (d2DuhamelParabolicHolderConst alpha v w K)) alpha
      (heatD2DuhamelField v w f)
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ) := by
  intro p hp q hq
  have hf' : ∀ r ∈ Icc (0 : Real) (max q.time p.time),
      HolderWith K alpha (f r) := by
    intro r hr
    exact hf r ⟨hr.1, hr.2.trans (max_le hq.1.2 hp.1.2)⟩
  have hreal := heatD2Duhamel_parabolic_norm_sub_le_of_holder
    halpha0 halpha1 hq.1.1 hp.1.1 f hf' v w p.space q.space
    (hmeas p.time hp.1 p.space) (hmeas p.time hp.1 q.space)
    (hmeas q.time hq.1 q.space)
  have hp_repr : parabolicPoint p.time p.space = p := by
    rcases p with ⟨⟨pt⟩, px⟩
    rfl
  have hq_repr : parabolicPoint q.time q.space = q := by
    rcases q with ⟨⟨qt⟩, qx⟩
    rfl
  have hdist : dist p q =
      max (|p.time - q.time| ^ (1 / 2 : Real)) ‖p.space - q.space‖ := by
    rw [← hp_repr, ← hq_repr, dist_parabolicPoint, dist_eq_norm]
    simp only [parabolicPoint_time, parabolicPoint_space]
  change edist (heatD2Duhamel p.time v w f p.space)
      (heatD2Duhamel q.time v w f q.space) ≤ _
  rw [edist_dist, edist_dist, hdist, ENNReal.ofNNReal_toNNReal,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) alpha.coe_nonneg,
    ← ENNReal.ofReal_mul
      (d2DuhamelParabolicHolderConst_nonneg (V := V) halpha1.le v w K)]
  simpa only [dist_eq_norm] using ENNReal.ofReal_le_ofReal hreal

theorem heatD2DuhamelField_holderWith_restrict_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (v w : V)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderWith (Real.toNNReal (d2DuhamelParabolicHolderConst alpha v w K)) alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (heatD2DuhamelField v w f)) :=
  (heatD2DuhamelField_holderOnWith_of_holder
    halpha0 halpha1 f hf v w hmeas).holderWith

def d2DuhamelJetHolderConst (alpha K : NNReal) : NNReal :=
  ∑ β : Fin 2 → Fin (Module.finrank Real V),
    Real.toNNReal (d2DuhamelParabolicHolderConst alpha
      ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) K)

def d2DuhamelJetNormConst (alpha K : NNReal) (T : Real) : NNReal :=
  ∑ β : Fin 2 → Fin (Module.finrank Real V),
    Real.toNNReal (d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)))

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelJetNormConst_term_nonneg
    {alpha : NNReal} (halpha0 : 0 < alpha) (K : NNReal) {T : Real} (hT : 0 ≤ T)
    (β : Fin 2 → Fin (Module.finrank Real V)) :
    0 ≤ d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) := by
  have halphaReal : 0 < (alpha : Real) := by exact_mod_cast halpha0
  have hconst : 0 ≤ d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) K := by
    unfold d2DuhamelHolderConst
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) K.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  exact mul_nonneg hconst
    (mul_nonneg (div_nonneg (by norm_num) halphaReal.le)
      (Real.rpow_nonneg hT _))

theorem parabolicSpatialJet_two_norm_le_of_heatD2Duhamel
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {T : Real} (hT : 0 ≤ T) (u f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hrealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ∀ m : Fin 2 → V,
        parabolicSpatialJet 2 u p m =
          heatD2Duhamel p.time (m 0) (m 1) f p.space)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ β : Fin 2 → Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) (f r) x)
        (volume.restrict (uIoc (0 : Real) t)))
    (p : ParabolicPoint V)
    (hp : p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ) :
    ‖parabolicSpatialJet 2 u p‖ ≤ d2DuhamelJetNormConst (V := V) alpha K T := by
  have hbasis := continuousMultilinearMap_norm_le_sum_stdOrthonormalBasis
    (parabolicSpatialJet 2 u p)
  calc
    ‖parabolicSpatialJet 2 u p‖ ≤
        ∑ β : Fin 2 → Fin (Module.finrank Real V),
          ‖parabolicSpatialJet 2 u p
            (fun i ↦ (stdOrthonormalBasis Real V) (β i))‖ := hbasis
    _ ≤ ∑ β : Fin 2 → Fin (Module.finrank Real V),
        d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) K *
            ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) := by
      gcongr with β
      rw [hrealize p hp]
      have hslice : ∀ r ∈ Icc (0 : Real) p.time, HolderWith K alpha (f r) := by
        intro r hr
        exact hf r ⟨hr.1, hr.2.trans hp.1.2⟩
      have hraw := heatD2Duhamel_norm_of_holder halpha0 halpha1 hp.1.1 f hslice
        ((stdOrthonormalBasis Real V) (β 0))
        ((stdOrthonormalBasis Real V) (β 1)) p.space
        (hmeas p.time hp.1 p.space β)
      refine hraw.trans ?_
      have hcoef : 0 ≤ d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) K := by
        unfold d2DuhamelHolderConst
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) K.coe_nonneg)
          (heatC2Holder_nonneg (V := V) alpha)
      have hfactor : 0 ≤ 2 / (alpha : Real) := by
        exact div_nonneg (by norm_num) (by exact_mod_cast halpha0.le)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hp.1.1.le hp.1.2 (by positivity)) hfactor) hcoef
    _ = d2DuhamelJetNormConst (V := V) alpha K T := by
      unfold d2DuhamelJetNormConst
      push_cast
      apply Finset.sum_congr rfl
      intro β _
      exact (Real.coe_toNNReal _
        (d2DuhamelJetNormConst_term_nonneg (V := V) halpha0 K hT β)).symm

theorem parabolicSpatialJet_two_holderWith_restrict_of_heatD2Duhamel
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (u f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hu : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ∀ m : Fin 2 → V,
        parabolicSpatialJet 2 u p m =
          heatD2Duhamel p.time (m 0) (m 1) f p.space)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ β : Fin 2 → Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderWith (d2DuhamelJetHolderConst (V := V) alpha K) alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (parabolicSpatialJet 2 u)) := by
  apply holderWith_continuousMultilinearMap_of_stdOrthonormalBasis
    (C := fun β : Fin 2 → Fin (Module.finrank Real V) ↦
      Real.toNNReal (d2DuhamelParabolicHolderConst alpha
        ((stdOrthonormalBasis Real V) (β 0))
        ((stdOrthonormalBasis Real V) (β 1)) K))
  intro β
  have hdir := heatD2DuhamelField_holderWith_restrict_of_holder
    halpha0 halpha1 f hf
    ((stdOrthonormalBasis Real V) (β 0))
    ((stdOrthonormalBasis Real V) (β 1))
    (fun t ht x ↦ hmeas t ht x β)
  intro p q
  simp only [Set.domRestrict_apply]
  rw [hu p.1 p.2 (fun i ↦ (stdOrthonormalBasis Real V) (β i)),
    hu q.1 q.2 (fun i ↦ (stdOrthonormalBasis Real V) (β i))]
  simpa only [Set.domRestrict_apply, heatD2DuhamelField, edist_dist] using hdir p q

def heatLapDuhamel (t : Real) (f : Real → V → F) (x : V) : F :=
  ∑ i : Fin (Module.finrank Real V),
    heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) f x

def lapDuhamelParabolicHolderConst (alpha K : NNReal) : Real :=
  ∑ i : Fin (Module.finrank Real V),
    d2DuhamelParabolicHolderConst alpha ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) K

def lapDuhamelNormConst (alpha K : NNReal) (T : Real) : NNReal :=
  ∑ i : Fin (Module.finrank Real V),
    Real.toNNReal (d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)))

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem lapDuhamelNormConst_term_nonneg
    {alpha : NNReal} (halpha0 : 0 < alpha) (K : NNReal) {T : Real} (hT : 0 ≤ T)
    (i : Fin (Module.finrank Real V)) :
    0 ≤ d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) := by
  have halphaReal : 0 < (alpha : Real) := by exact_mod_cast halpha0
  have hconst : 0 ≤ d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) K := by
    unfold d2DuhamelHolderConst
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) K.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  exact mul_nonneg hconst
    (mul_nonneg (div_nonneg (by norm_num) halphaReal.le)
      (Real.rpow_nonneg hT _))

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem lapDuhamelParabolicHolderConst_nonneg {alpha : NNReal}
    (halpha : alpha ≤ 1) (K : NNReal) :
    0 ≤ lapDuhamelParabolicHolderConst (V := V) alpha K := by
  unfold lapDuhamelParabolicHolderConst
  exact Finset.sum_nonneg fun i _ ↦
    d2DuhamelParabolicHolderConst_nonneg halpha _ _ K

theorem heatLapDuhamel_norm_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {T : Real} (hT : 0 ≤ T) (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t)))
    {t : Real} (ht : t ∈ Ioc (0 : Real) T) (x : V) :
    ‖heatLapDuhamel t f x‖ ≤ lapDuhamelNormConst (V := V) alpha K T := by
  unfold heatLapDuhamel
  calc
    ‖∑ i : Fin (Module.finrank Real V),
        heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f x‖ ≤
      ∑ i : Fin (Module.finrank Real V),
        ‖heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f x‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (Module.finrank Real V),
        d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) K *
            ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) := by
      gcongr with i
      have hslice : ∀ r ∈ Icc (0 : Real) t, HolderWith K alpha (f r) := by
        intro r hr
        exact hf r ⟨hr.1, hr.2.trans ht.2⟩
      have hraw := heatD2Duhamel_norm_of_holder halpha0 halpha1 ht.1 f hslice
        ((stdOrthonormalBasis Real V) i) ((stdOrthonormalBasis Real V) i) x
        (hmeas t ht x i)
      refine hraw.trans ?_
      have hcoef : 0 ≤ d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) K := by
        unfold d2DuhamelHolderConst
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) K.coe_nonneg)
          (heatC2Holder_nonneg (V := V) alpha)
      have hfactor : 0 ≤ 2 / (alpha : Real) := by
        exact div_nonneg (by norm_num) (by exact_mod_cast halpha0.le)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ht.1.le ht.2 (by positivity)) hfactor) hcoef
    _ = lapDuhamelNormConst (V := V) alpha K T := by
      unfold lapDuhamelNormConst
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      exact (Real.coe_toNNReal _
        (lapDuhamelNormConst_term_nonneg (V := V) halpha0 K hT i)).symm

theorem heatLapDuhamel_parabolic_norm_sub_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {s t : Real} (hs : 0 < s) (ht : 0 < t)
    (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) (max s t), HolderWith K alpha (f r))
    (x y : V)
    (hmeas : ∀ q ∈ ({s, t} : Set Real), ∀ z ∈ ({x, y} : Set V),
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (q - r) ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) z)
        (volume.restrict (uIoc (0 : Real) q))) :
    ‖heatLapDuhamel t f x - heatLapDuhamel s f y‖ ≤
      lapDuhamelParabolicHolderConst (V := V) alpha K *
        (max (|t - s| ^ (1 / 2 : Real)) ‖x - y‖) ^ (alpha : Real) := by
  let D : Real := max (|t - s| ^ (1 / 2 : Real)) ‖x - y‖
  unfold heatLapDuhamel
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i : Fin (Module.finrank Real V),
        (heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f x -
        heatD2Duhamel s ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f y)‖ ≤
      ∑ i : Fin (Module.finrank Real V),
        ‖heatD2Duhamel t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f x -
        heatD2Duhamel s ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) f y‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (Module.finrank Real V),
        d2DuhamelParabolicHolderConst alpha ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) K * D ^ (alpha : Real) := by
      gcongr with i
      exact heatD2Duhamel_parabolic_norm_sub_le_of_holder
        halpha0 halpha1 hs ht f hf _ _ x y
        (hmeas t (by simp) x (by simp) i)
        (hmeas t (by simp) y (by simp) i)
        (hmeas s (by simp) y (by simp) i)
    _ = lapDuhamelParabolicHolderConst (V := V) alpha K *
        D ^ (alpha : Real) := by
      unfold lapDuhamelParabolicHolderConst
      exact (Finset.sum_mul Finset.univ
        (fun i : Fin (Module.finrank Real V) ↦
          d2DuhamelParabolicHolderConst alpha ((stdOrthonormalBasis Real V) i)
            ((stdOrthonormalBasis Real V) i) K)
        (D ^ (alpha : Real))).symm

def heatLapDuhamelField (f : Real → V → F) : ParabolicPoint V → F :=
  fun p ↦ heatLapDuhamel p.time f p.space

theorem heatLapDuhamelField_holderOnWith_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderOnWith (Real.toNNReal (lapDuhamelParabolicHolderConst (V := V) alpha K))
      alpha (heatLapDuhamelField f)
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ) := by
  intro p hp q hq
  have hf' : ∀ r ∈ Icc (0 : Real) (max q.time p.time),
      HolderWith K alpha (f r) := by
    intro r hr
    exact hf r ⟨hr.1, hr.2.trans (max_le hq.1.2 hp.1.2)⟩
  have hreal := heatLapDuhamel_parabolic_norm_sub_le_of_holder
    halpha0 halpha1 hq.1.1 hp.1.1 f hf' p.space q.space
    (fun z hz a ha i ↦ hmeas z (by
      rcases hz with rfl | rfl
      · exact hq.1
      · exact hp.1) a i)
  have hp_repr : parabolicPoint p.time p.space = p := by
    rcases p with ⟨⟨pt⟩, px⟩
    rfl
  have hq_repr : parabolicPoint q.time q.space = q := by
    rcases q with ⟨⟨qt⟩, qx⟩
    rfl
  have hdist : dist p q =
      max (|p.time - q.time| ^ (1 / 2 : Real)) ‖p.space - q.space‖ := by
    rw [← hp_repr, ← hq_repr, dist_parabolicPoint, dist_eq_norm]
    simp only [parabolicPoint_time, parabolicPoint_space]
  change edist (heatLapDuhamel p.time f p.space) (heatLapDuhamel q.time f q.space) ≤ _
  rw [edist_dist, edist_dist, hdist, ENNReal.ofNNReal_toNNReal,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) alpha.coe_nonneg,
    ← ENNReal.ofReal_mul
      (lapDuhamelParabolicHolderConst_nonneg (V := V) halpha1.le K)]
  simpa only [dist_eq_norm] using ENNReal.ofReal_le_ofReal hreal

def heatDuhamelTimeDerivative (t : Real) (f : Real → V → F) (x : V) : F :=
  f t x + heatLapDuhamel t f x

def heatDuhamelTimeDerivativeField (f : Real → V → F) : ParabolicPoint V → F :=
  fun p ↦ heatDuhamelTimeDerivative p.time f p.space

theorem heatDuhamelTimeDerivativeField_holderWith_restrict_of_holder
    {alpha K C : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith C alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p ↦ f p.time p.space)))
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderWith (C + Real.toNNReal
      (lapDuhamelParabolicHolderConst (V := V) alpha K)) alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (heatDuhamelTimeDerivativeField f)) := by
  have hlap :=
    (heatLapDuhamelField_holderOnWith_of_holder halpha0 halpha1 f hf hmeas).holderWith
  intro p q
  simpa only [heatDuhamelTimeDerivativeField, heatDuhamelTimeDerivative,
    heatLapDuhamelField, Set.domRestrict_apply, Pi.add_apply, edist_dist] using
      (hsource.add hlap) p q

theorem parabolicTimeDerivative_norm_le_of_heatDuhamelTimeDerivative
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {T : Real} (hT : 0 ≤ T) (u f : Real → V → F)
    (hbound : ∀ r ∈ Icc (0 : Real) T, ∀ x : V, ‖f r x‖ ≤ B)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hrealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real ↦ u t p.space)
        (heatDuhamelTimeDerivativeField f p) p.time)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t)))
    (p : ParabolicPoint V)
    (hp : p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ) :
    ‖parabolicTimeDerivative u p‖ ≤
      B + lapDuhamelNormConst (V := V) alpha K T := by
  have heq : parabolicTimeDerivative u p = heatDuhamelTimeDerivativeField f p := by
    unfold parabolicTimeDerivative
    rw [(hrealize p hp).hasFDerivAt.fderiv]
    simp
  rw [heq]
  unfold heatDuhamelTimeDerivativeField heatDuhamelTimeDerivative
  exact (norm_add_le _ _).trans
    (add_le_add (hbound p.time ⟨hp.1.1.le, hp.1.2⟩ p.space)
      (heatLapDuhamel_norm_le_of_holder halpha0 halpha1 hT f hf hmeas hp.1 p.space))

theorem parabolicTimeDerivative_holderWith_restrict_of_heatDuhamelTimeDerivative
    {alpha K C : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (u f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith C alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p ↦ f p.time p.space)))
    (hu : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real ↦ u t p.space)
        (heatDuhamelTimeDerivativeField f p) p.time)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r) ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    HolderWith (C + Real.toNNReal
      (lapDuhamelParabolicHolderConst (V := V) alpha K)) alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (parabolicTimeDerivative u)) := by
  have hcand := heatDuhamelTimeDerivativeField_holderWith_restrict_of_holder
    halpha0 halpha1 f hf hsource hmeas
  have heq :
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
          (parabolicTimeDerivative u) =
        (parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
          (heatDuhamelTimeDerivativeField f) := by
    funext p
    unfold parabolicTimeDerivative
    change (fderiv Real (fun t : Real ↦ u t p.1.space) p.1.time) 1 =
      heatDuhamelTimeDerivativeField f p.1
    rw [(hu p p.2).hasFDerivAt.fderiv]
    simp
  rw [heq]
  exact hcand

theorem eParabolicC2HolderGaugeOn_le_of_heat_potential_jets
    {alpha K Csource : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (u f : Real → V → F)
    (Cspatial : Nat → NNReal) (Ctime : NNReal)
    (hspatial : ∀ j < 3,
      ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
        ‖parabolicSpatialJet j u p‖ ≤ Cspatial j)
    (htime : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicTimeDerivative u p‖ ≤ Ctime)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p ↦ f p.time p.space)))
    (hspaceRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ∀ m : Fin 2 → V,
        parabolicSpatialJet 2 u p m =
          heatD2Duhamel p.time (m 0) (m 1) f p.space)
    (htimeRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real ↦ u t p.space)
        (heatDuhamelTimeDerivativeField f p) p.time)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ β : Fin 2 → Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ) u ≤
      (∑ j ∈ Finset.range 3, (Cspatial j : ENNReal)) + Ctime +
        d2DuhamelJetHolderConst (V := V) alpha K +
          (Csource + Real.toNNReal
            (lapDuhamelParabolicHolderConst (V := V) alpha K)) := by
  apply eParabolicC2HolderGaugeOn_le Cspatial Ctime
    (d2DuhamelJetHolderConst (V := V) alpha K)
    (Csource + Real.toNNReal
      (lapDuhamelParabolicHolderConst (V := V) alpha K)) hspatial htime
  · exact parabolicSpatialJet_two_holderWith_restrict_of_heatD2Duhamel
      halpha0 halpha1 u f hf hspaceRealize hmeas
  · exact parabolicTimeDerivative_holderWith_restrict_of_heatDuhamelTimeDerivative
      halpha0 halpha1 u f hf hsource htimeRealize (fun t ht x i => by
        simpa using hmeas t ht x (fun _ => i))

def heatPotentialC2HolderGaugeConst
    (alpha K B Csource C0 C1 : NNReal) (T : Real) : ENNReal :=
  C0 + C1 + d2DuhamelJetNormConst (V := V) alpha K T +
    (B + lapDuhamelNormConst (V := V) alpha K T) +
    d2DuhamelJetHolderConst (V := V) alpha K +
    (Csource + Real.toNNReal
      (lapDuhamelParabolicHolderConst (V := V) alpha K))

theorem eParabolicC2HolderGaugeOn_le_of_heat_potential_lower_jets
    {alpha K B Csource C0 C1 : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (hT : 0 ≤ T) (u f : Real → V → F)
    (hzero : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 0 u p‖ ≤ C0)
    (hone : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 1 u p‖ ≤ C1)
    (hbound : ∀ r ∈ Icc (0 : Real) T, ∀ x : V, ‖f r x‖ ≤ B)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p ↦ f p.time p.space)))
    (hspaceRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ∀ m : Fin 2 → V,
        parabolicSpatialJet 2 u p m =
          heatD2Duhamel p.time (m 0) (m 1) f p.space)
    (htimeRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real ↦ u t p.space)
        (heatDuhamelTimeDerivativeField f p) p.time)
    (hmeas : ∀ t ∈ Ioc (0 : Real) T, ∀ x : V,
      ∀ β : Fin 2 → Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun r : Real ↦ heatD2Convolution (t - r)
          ((stdOrthonormalBasis Real V) (β 0))
          ((stdOrthonormalBasis Real V) (β 1)) (f r) x)
        (volume.restrict (uIoc (0 : Real) t))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ) u ≤
      heatPotentialC2HolderGaugeConst (V := V)
        alpha K B Csource C0 C1 T := by
  let Cspatial : Nat → NNReal := fun j =>
    match j with
    | 0 => C0
    | 1 => C1
    | _ => d2DuhamelJetNormConst (V := V) alpha K T
  have hspatial : ∀ j < 3,
      ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
        ‖parabolicSpatialJet j u p‖ ≤ Cspatial j := by
    intro j hj p hp
    interval_cases j
    · exact hzero p hp
    · exact hone p hp
    · exact parabolicSpatialJet_two_norm_le_of_heatD2Duhamel
        halpha0 halpha1.le hT u f hf hspaceRealize hmeas p hp
  have htime : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicTimeDerivative u p‖ ≤
        B + lapDuhamelNormConst (V := V) alpha K T :=
    fun p hp => parabolicTimeDerivative_norm_le_of_heatDuhamelTimeDerivative
      halpha0 halpha1.le hT u f hbound hf htimeRealize
        (fun t ht x i => by simpa using hmeas t ht x (fun _ => i)) p hp
  have hraw := eParabolicC2HolderGaugeOn_le_of_heat_potential_jets
    halpha0 halpha1 u f Cspatial
    (B + lapDuhamelNormConst (V := V) alpha K T)
    hspatial htime hf hsource hspaceRealize htimeRealize hmeas
  unfold heatPotentialC2HolderGaugeConst
  convert hraw using 1
  norm_num [Cspatial, Finset.sum_range_succ]

theorem eParabolicC2HolderGaugeOn_heatDuhamel_le_of_lower_jets_of_time_realization
    {alpha K B Csource C0 C1 : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {T : Real} (hT : 0 ≤ T)
    (f : Real → BoundedContinuousFunction V F)
    (hzero : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 0 (fun t x => heatDuhamel t f x) p‖ ≤ C0)
    (hone : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 1 (fun t x => heatDuhamel t f x) p‖ ≤ C1)
    (hbound : ∀ r ∈ Icc (0 : Real) T, ‖f r‖ ≤ B)
    (hf : ∀ r ∈ Icc (0 : Real) T, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) T) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (htimeRealize : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      HasDerivAt (fun t : Real => heatDuhamel t f p.space)
        (heatDuhamelTimeDerivativeField (fun r x => f r x) p) p.time)
    (hmeas0 : ∀ t ∈ Ioc (0 : Real) T, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSup (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : ∀ t ∈ Ioc (0 : Real) T, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupGradient (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ t ∈ Ioc (0 : Real) T, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupHessian (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ)
      (fun t x => heatDuhamel t f x) ≤
      heatPotentialC2HolderGaugeConst (V := V)
        alpha K B Csource C0 C1 T := by
  apply eParabolicC2HolderGaugeOn_le_of_heat_potential_lower_jets
    halpha0 halpha1 hT (fun t x => heatDuhamel t f x) (fun r x => f r x)
      hzero hone
  · intro r hr x
    exact (f r).norm_coe_le_norm x |>.trans (hbound r hr)
  · exact hf
  · exact hsource
  · intro p hp m
    exact heatDuhamel_parabolicSpatialJet_two halpha0 halpha1.le hp.1.1 f
      (fun s hs => hbound s ⟨hs.1, hs.2.trans hp.1.2⟩)
      (fun s hs => hf s ⟨hs.1, hs.2.trans hp.1.2⟩)
      (hmeas0 p.time hp.1) (hmeas1 p.time hp.1)
      (hmeas2 p.time hp.1) p.space m
  · exact htimeRealize
  · intro t ht x β
    exact heatD2Convolution_time_aestronglyMeasurable ht.1 f
      (hmeas2 t ht) ((stdOrthonormalBasis Real V) (β 0))
      ((stdOrthonormalBasis Real V) (β 1)) x

end Convolution

end DifferentialGeometry.Analysis.Parabolic.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Schauder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/TimeRealization.lean ======
section


noncomputable section

open Filter MeasureTheory Real Set
open scoped Interval NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

private def heatD2TimeLocalMajor (t : Real) (y : V) : Real :=
  ((heatScale (t / 2)) ^ Module.finrank Real V)⁻¹ *
    (heatScale (t / 2))⁻¹ * (heatScale (t / 2))⁻¹ *
      (baseHeatMass V)⁻¹ *
        ((2 : Real)⁻¹ *
          (1 + ‖(heatScale t)⁻¹ • y‖ ^ 2) *
            Real.exp (-(1 / 8 : Real) * ‖(heatScale t)⁻¹ • y‖ ^ 2))

private theorem heatD2TimeLocalMajor_int {t : Real} (ht : 0 < t) :
    Integrable (heatD2TimeLocalMajor (V := V) t) := by
  let g : V → Real := fun z =>
    (2 : Real)⁻¹ * (1 + ‖z‖ ^ 2) *
      Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2)
  have h0 := gaussMoment_int (V := V) 0
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have h2 := gaussMoment_int (V := V) 2
    (by norm_num : (0 : Real) < (1 / 8 : Real))
  have hg : Integrable g := by
    have heq : g = fun z : V =>
        (2 : Real)⁻¹ *
          (‖z‖ ^ 0 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2) +
            ‖z‖ ^ 2 * Real.exp (-(1 / 8 : Real) * ‖z‖ ^ 2)) := by
      funext z
      simp only [g, pow_zero, one_mul]
      ring
    rw [heq]
    exact (h0.add h2).const_mul _
  have hs := hg.comp_smul (inv_ne_zero (heatScale_pos ht).ne')
  refine (hs.const_mul
    (((heatScale (t / 2)) ^ Module.finrank Real V)⁻¹ *
      (heatScale (t / 2))⁻¹ * (heatScale (t / 2))⁻¹ *
        (baseHeatMass V)⁻¹)).congr (Filter.Eventually.of_forall ?_)
  intro y
  simp only [heatD2TimeLocalMajor, g]

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace F] in
omit [FiniteDimensional ℝ V] in
private theorem heatD2Maj_le_timeLocalMajor {t q : Real} (ht : 0 < t)
    (hq0 : t / 2 < q) (hq1 : q < 2 * t) (y : V) :
    heatD2Maj q y ≤ heatD2TimeLocalMajor (V := V) t y := by
  have ht2 : 0 < t / 2 := by linarith
  have hq : 0 < q := ht2.trans hq0
  let rt := heatScale t
  let rh := heatScale (t / 2)
  let rq := heatScale q
  let a : V := rt⁻¹ • y
  let z : V := rq⁻¹ • y
  have hrt : 0 < rt := by simpa only [rt] using heatScale_pos ht
  have hrh : 0 < rh := by simpa only [rh] using heatScale_pos ht2
  have hrq : 0 < rq := by simpa only [rq] using heatScale_pos hq
  have hrtSq : rt ^ 2 = t := by
    simpa only [rt, heatScale] using Real.sq_sqrt ht.le
  have hrqSq : rq ^ 2 = q := by
    simpa only [rq, heatScale] using Real.sq_sqrt hq.le
  have hrh_le : rh ≤ rq := by
    unfold rh rq heatScale
    exact Real.sqrt_le_sqrt hq0.le
  have hfront :
      ((rq ^ Module.finrank Real V)⁻¹ * rq⁻¹ * rq⁻¹) ≤
        (rh ^ Module.finrank Real V)⁻¹ * rh⁻¹ * rh⁻¹ := by
    have hinv : rq⁻¹ ≤ rh⁻¹ := (inv_le_inv₀ hrq hrh).2 hrh_le
    have hpow : (rq ^ Module.finrank Real V)⁻¹ ≤
        (rh ^ Module.finrank Real V)⁻¹ := by
      rw [← inv_pow, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hrq.le) hinv _
    gcongr
  have hqinv : q⁻¹ ≤ 2 * t⁻¹ := by
    have hraw : q⁻¹ < (t / 2)⁻¹ := by
      simpa only [one_div] using one_div_lt_one_div_of_lt ht2 hq0
    calc
      q⁻¹ ≤ (t / 2)⁻¹ := hraw.le
      _ = 2 * t⁻¹ := by field_simp [ht.ne']
  have htinv : (2 : Real)⁻¹ * t⁻¹ ≤ q⁻¹ := by
    have hraw : (2 * t)⁻¹ < q⁻¹ := by
      simpa only [one_div] using one_div_lt_one_div_of_lt hq hq1
    calc
      (2 : Real)⁻¹ * t⁻¹ = (2 * t)⁻¹ := by field_simp [ht.ne']
      _ ≤ q⁻¹ := hraw.le
  have hzEq : ‖z‖ ^ 2 = q⁻¹ * ‖y‖ ^ 2 := by
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrq), mul_pow,
      inv_pow, hrqSq]
  have haEq : ‖a‖ ^ 2 = t⁻¹ * ‖y‖ ^ 2 := by
    unfold a
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrt), mul_pow,
      inv_pow, hrtSq]
  have hzSq : ‖z‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 := by
    rw [hzEq, haEq]
    nlinarith [mul_le_mul_of_nonneg_right hqinv (sq_nonneg ‖y‖)]
  have haSq : ‖a‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
    rw [hzEq, haEq]
    nlinarith [mul_le_mul_of_nonneg_right htinv (sq_nonneg ‖y‖)]
  have hpoly : (4 : Real)⁻¹ * ‖z‖ ^ 2 + (2 : Real)⁻¹ ≤
      (2 : Real)⁻¹ * (1 + ‖a‖ ^ 2) := by
    nlinarith
  have hexpArg : -(1 / 4 : Real) * ‖z‖ ^ 2 ≤
      -(1 / 8 : Real) * ‖a‖ ^ 2 := by
    nlinarith
  have hexp : Real.exp (-(1 / 4 : Real) * ‖z‖ ^ 2) ≤
      Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2) :=
    Real.exp_le_exp.mpr hexpArg
  have hbase : baseD2Maj z ≤
      (baseHeatMass V)⁻¹ *
        ((2 : Real)⁻¹ * (1 + ‖a‖ ^ 2) *
          Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
    have hmass : 0 ≤ (baseHeatMass V)⁻¹ :=
      inv_nonneg.mpr (baseHeatMass_pos (V := V)).le
    have hpolyNonneg : 0 ≤ (2 : Real)⁻¹ * (1 + ‖a‖ ^ 2) := by positivity
    unfold baseD2Maj baseHeat
    calc
      ((4 : Real)⁻¹ * ‖z‖ ^ 2 + (2 : Real)⁻¹) *
          ((baseHeatMass V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) ≤
        ((2 : Real)⁻¹ * (1 + ‖a‖ ^ 2)) *
          ((baseHeatMass V)⁻¹ * Real.exp (-(4 : Real)⁻¹ * ‖z‖ ^ 2)) := by
        gcongr
      _ ≤ ((2 : Real)⁻¹ * (1 + ‖a‖ ^ 2)) *
          ((baseHeatMass V)⁻¹ *
            Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hexp) hmass)
          hpolyNonneg
      _ = (baseHeatMass V)⁻¹ *
          ((2 : Real)⁻¹ * (1 + ‖a‖ ^ 2) *
            Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2)) := by ring
  have hfrontNonneg : 0 ≤
      (rq ^ Module.finrank Real V)⁻¹ * rq⁻¹ * rq⁻¹ := by positivity
  unfold heatD2Maj heatD2TimeLocalMajor
  change ((rq ^ Module.finrank Real V)⁻¹ * rq⁻¹ * rq⁻¹) * baseD2Maj z ≤ _
  calc
    ((rq ^ Module.finrank Real V)⁻¹ * rq⁻¹ * rq⁻¹) * baseD2Maj z ≤
        ((rq ^ Module.finrank Real V)⁻¹ * rq⁻¹ * rq⁻¹) *
          ((baseHeatMass V)⁻¹ *
            ((2 : Real)⁻¹ * (1 + ‖a‖ ^ 2) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left hbase hfrontNonneg
    _ ≤ ((rh ^ Module.finrank Real V)⁻¹ * rh⁻¹ * rh⁻¹) *
          ((baseHeatMass V)⁻¹ *
            ((2 : Real)⁻¹ * (1 + ‖a‖ ^ 2) *
              Real.exp (-(1 / 8 : Real) * ‖a‖ ^ 2))) := by
      exact mul_le_mul_of_nonneg_right hfront
        (mul_nonneg (inv_nonneg.mpr (baseHeatMass_pos (V := V)).le)
          (mul_nonneg
            (mul_nonneg (inv_nonneg.mpr (by norm_num)) (by positivity))
            (Real.exp_pos _).le))
    _ = ((heatScale (t / 2) ^ Module.finrank Real V)⁻¹ *
          (heatScale (t / 2))⁻¹ * (heatScale (t / 2))⁻¹ *
            (baseHeatMass V)⁻¹) *
        ((2 : Real)⁻¹ *
          (1 + ‖(heatScale t)⁻¹ • y‖ ^ 2) *
            Real.exp (-(1 / 8 : Real) * ‖(heatScale t)⁻¹ • y‖ ^ 2)) := by
      simp only [rt, rh, a]
      ring

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace F] in
omit [FiniteDimensional ℝ V] in
private theorem heatD2TimeLocalMajor_nonneg {t : Real} (ht : 0 < t) (y : V) :
    0 ≤ heatD2TimeLocalMajor (V := V) t y := by
  have ht2 : 0 < t / 2 := by linarith
  unfold heatD2TimeLocalMajor
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht2).le _))
          (inv_nonneg.mpr (heatScale_pos ht2).le))
        (inv_nonneg.mpr (heatScale_pos ht2).le))
      (inv_nonneg.mpr (baseHeatMass_pos (V := V)).le))
    (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (by norm_num)) (by positivity))
      (Real.exp_pos _).le)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace F] in
private theorem heatDt_norm_le_timeLocalMajor {t q : Real} (ht : 0 < t)
    (hq0 : t / 2 < q) (hq1 : q < 2 * t) (y : V) :
    ‖heatDt q y‖ ≤
      Module.finrank Real V * heatD2TimeLocalMajor (V := V) t y := by
  have hq : 0 < q := (by linarith : 0 < t / 2).trans hq0
  rw [heatDt_eq_trace hq]
  calc
    ‖∑ i : Fin (Module.finrank Real V),
        heatD2 q ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) y‖ ≤
      ∑ i : Fin (Module.finrank Real V),
        ‖heatD2 q ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) y‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank Real V),
        heatD2TimeLocalMajor (V := V) t y := by
      apply Finset.sum_le_sum
      intro i hi
      have hraw := heatD2_bound hq ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i) y
      rw [(stdOrthonormalBasis Real V).norm_eq_one i, one_mul] at hraw
      have hraw' : ‖heatD2 q ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) y‖ ≤ heatD2Maj q y := by
        simpa only [one_mul] using hraw
      exact hraw'.trans (heatD2Maj_le_timeLocalMajor ht hq0 hq1 y)
    _ = Module.finrank Real V * heatD2TimeLocalMajor (V := V) t y := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

def heatLapSup (t : Real) (u : BoundedContinuousFunction V F) (x : V) : F :=
  ∑ i : Fin (Module.finrank Real V),
    heatD2Convolution t ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) u x

omit [CompleteSpace F] in
theorem heatSup_time_eq_heatLapSup {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F) (x : V) :
    HasDerivAt (fun q : Real => heatSup q u x) (heatLapSup t u x) t := by
  let F0 : Real → V → F := fun q y => heatKernel q y • u (x - y)
  let F1 : Real → V → F := fun q y => heatDt q y • u (x - y)
  let bound : V → Real := fun y =>
    Module.finrank Real V * ‖u‖ * heatD2TimeLocalMajor (V := V) t y
  have hs : Ioo (t / 2) (2 * t) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hmeas : ∀ᶠ q in 𝓝 t,
      AEStronglyMeasurable (F0 q) (volume : Measure V) := by
    apply Filter.Eventually.of_forall
    intro q
    apply Continuous.aestronglyMeasurable
    unfold F0 heatKernel baseHeat baseHeatMass heatScale
    fun_prop
  have hint : Integrable (F0 t) := by
    simpa only [F0] using supKernel_int (heatKernel_int (V := V) ht) u x
  have hderMeas : AEStronglyMeasurable (F1 t) (volume : Measure V) := by
    apply Continuous.aestronglyMeasurable
    unfold F1 heatDt baseHeat baseHeatMass heatScale
    fun_prop (disch := positivity)
  have hbound : ∀ᵐ y ∂(volume : Measure V), ∀ q ∈ Ioo (t / 2) (2 * t),
      ‖F1 q y‖ ≤ bound y := by
    apply Filter.Eventually.of_forall
    intro y q hq
    unfold F1 bound
    rw [norm_smul]
    calc
      ‖heatDt q y‖ * ‖u (x - y)‖ ≤
          (Module.finrank Real V * heatD2TimeLocalMajor (V := V) t y) * ‖u‖ :=
        mul_le_mul (heatDt_norm_le_timeLocalMajor ht hq.1 hq.2 y)
          (u.norm_coe_le_norm (x - y)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (heatD2TimeLocalMajor_nonneg ht y))
      _ = bound y := by ring
  have hboundInt : Integrable bound :=
    (heatD2TimeLocalMajor_int (V := V) ht).const_mul
      (Module.finrank Real V * ‖u‖)
  have hdiff : ∀ᵐ y ∂(volume : Measure V), ∀ q ∈ Ioo (t / 2) (2 * t),
      HasDerivAt (F0 · y) (F1 q y) q := by
    apply Filter.Eventually.of_forall
    intro y q hq
    unfold F0 F1
    exact (heatKernel_time (by linarith [ht, hq.1]) y).smul_const (u (x - y))
  have hraw := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F0) (F' := F1) (bound := bound) hs hmeas hint hderMeas
      hbound hboundInt hdiff
  have htrace : (∫ y : V, F1 t y) = heatLapSup t u x := by
    have hterm : ∀ i : Fin (Module.finrank Real V), Integrable (fun y : V =>
        heatD2 t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) y • u (x - y)) := by
      intro i
      exact supKernel_int (heatD2_int ht ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i)) u x
    unfold heatLapSup heatD2Convolution
    rw [← MeasureTheory.integral_finsetSum _ (fun i _ => hterm i)]
    apply integral_congr_ae
    filter_upwards with y
    unfold F1
    rw [heatDt_eq_trace ht, Finset.sum_smul]
  unfold heatSup supKernel
  rw [htrace] at hraw
  simpa only [F0] using hraw.2

theorem heatLapSup_norm_le_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    {u : BoundedContinuousFunction V F} (hu : HolderWith K alpha u) (x : V) :
    ‖heatLapSup t u x‖ ≤
      Module.finrank Real V * ((K : Real) * holderHeatScale alpha t *
        heatC2Holder (V := V) alpha) := by
  unfold heatLapSup
  calc
    ‖∑ i : Fin (Module.finrank Real V),
        heatD2Convolution t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) u x‖ ≤
      ∑ i : Fin (Module.finrank Real V),
        ‖heatD2Convolution t ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) u x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank Real V),
        ((K : Real) * holderHeatScale alpha t *
          heatC2Holder (V := V) alpha) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [heatD2Convolution_eq_cancel_of_holder halpha0 halpha1 ht hu]
      have hraw := heatD2Cancel_norm_of_holder halpha1 ht hu
        ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i) x
      simpa only [(stdOrthonormalBasis Real V).norm_eq_one i, one_mul] using hraw
    _ = Module.finrank Real V * ((K : Real) * holderHeatScale alpha t *
        heatC2Holder (V := V) alpha) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

private theorem heatLapSup_aestronglyMeasurable
    (u : BoundedContinuousFunction V F) (x : V) {t : Real} (ht : 0 < t) :
    AEStronglyMeasurable (fun q : Real => heatLapSup q u x)
      (volume.restrict (uIoc (0 : Real) t)) := by
  have hder : AEStronglyMeasurable
      (deriv fun q : Real => heatSup q u x)
      (volume.restrict (uIoc (0 : Real) t)) :=
    (aestronglyMeasurable_deriv
      (fun q : Real => heatSup q u x) volume).restrict
  apply hder.congr
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with q hq
  rw [uIoc_of_le ht.le] at hq
  exact (heatSup_time_eq_heatLapSup hq.1 u x).deriv

theorem heatLapSup_int {alpha K : NNReal} (halpha0 : 0 < alpha)
    (halpha1 : alpha ≤ 1) {t : Real} (ht : 0 < t)
    {u : BoundedContinuousFunction V F} (hu : HolderWith K alpha u) (x : V) :
    IntervalIntegrable (fun q : Real => heatLapSup q u x) volume 0 t := by
  have hscale : IntervalIntegrable (holderHeatScale alpha) volume 0 t := by
    unfold holderHeatScale
    exact intervalIntegral.intervalIntegrable_rpow' (by
      have halphaReal : 0 < (alpha : Real) := by exact_mod_cast halpha0
      linarith)
  have hmajor := hscale.const_mul
    (Module.finrank Real V * ((K : Real) * heatC2Holder (V := V) alpha))
  apply hmajor.mono_fun'
    (heatLapSup_aestronglyMeasurable u x ht)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with q hq
  rw [uIoc_of_le ht.le] at hq
  calc
    ‖heatLapSup q u x‖ ≤
        Module.finrank Real V * ((K : Real) * holderHeatScale alpha q *
          heatC2Holder (V := V) alpha) :=
      heatLapSup_norm_le_of_holder halpha0 halpha1 hq.1 hu x
    _ = Module.finrank Real V * ((K : Real) *
        heatC2Holder (V := V) alpha) * holderHeatScale alpha q := by ring

theorem heatSup_primitive_of_holder {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (u : BoundedContinuousFunction V F)
    (hu : HolderWith K alpha u) (x : V) :
    (∫ q : Real in 0..t, heatLapSup q u x) = heatSup t u x - u x := by
  have hderiv : ∀ q ∈ Ioo (0 : Real) t,
      HasDerivAt (fun r : Real => heatSup r u x) (heatLapSup q u x) q := by
    intro q hq
    exact heatSup_time_eq_heatLapSup hq.1 u x
  have hzero := heatSup_zero_of_holder halpha0 halpha1 u hu x
  have htlim : Tendsto (fun q : Real => heatSup q u x) (𝓝[<] t)
      (𝓝 (heatSup t u x)) :=
    (heatSup_time_eq_heatLapSup ht u x).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hderiv
    (heatLapSup_int halpha0 halpha1 ht hu x) hzero htlim

def heatLapPotential (t : Real)
    (f : Real → BoundedContinuousFunction V F) (x : V) : F :=
  ∫ s : Real in 0..t, heatLapSup (t - s) (f s) x

theorem heatLapPotential_eq_heatLapDuhamel
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (hmeas2 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupHessian (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (x : V) :
    heatLapPotential t f x = heatLapDuhamel t (fun s z => f s z) x := by
  have hterm : ∀ i : Fin (Module.finrank Real V), IntervalIntegrable
      (fun s : Real => heatD2Convolution (t - s)
        ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i) (f s) x) volume 0 t := by
    intro i
    exact heatD2Duhamel_int_of_holder halpha0 halpha1 ht (fun s z => f s z) hf
      ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) x
      (heatD2Convolution_time_aestronglyMeasurable ht f hmeas2
        ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i) x)
  unfold heatLapPotential heatLapSup heatLapDuhamel heatD2Duhamel
  rw [intervalIntegral.integral_finsetSum (fun i _ => hterm i)]

def heatLapTriangle
    (f : Real → BoundedContinuousFunction V F) (x : V) (z : Real × Real) : F :=
  if z.2 < z.1 then heatLapSup (z.1 - z.2) (f z.2) x else 0

private def heatLapTriangleIntegrand
    (f : Real → BoundedContinuousFunction V F) (x : V)
    (i : Fin (Module.finrank Real V)) (z : (Real × Real) × V) : F :=
  if z.1.2 < z.1.1 then
    heatD2 (z.1.1 - z.1.2) ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) z.2 • f z.1.2 (x - z.2)
  else 0

omit [Nontrivial V] [CompleteSpace F] in
private theorem heatLapTriangleIntegrand_aestronglyMeasurable
    {alpha Csource : NNReal} (halpha0 : 0 < alpha)
    {S t : Real} (htS : t ≤ S)
    (f : Real → BoundedContinuousFunction V F)
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (x : V) (i : Fin (Module.finrank Real V)) :
    AEStronglyMeasurable (heatLapTriangleIntegrand f x i)
      (((volume.restrict (Ioc (0 : Real) t)).prod
          (volume.restrict (Ioc (0 : Real) t))).prod volume) := by
  let D : Set ((Real × Real) × V) :=
    {z | z.1.2 ∈ Ioc (0 : Real) S ∧ z.1.2 < z.1.1}
  let Q : Set (ParabolicPoint V) :=
    parabolicCylinder (Ioc (0 : Real) S) Set.univ
  let psi : D → Q := fun z =>
    ⟨parabolicPoint z.1.1.2 (x - z.1.2), ⟨z.2.1, Set.mem_univ _⟩⟩
  let g : ((Real × Real) × V) → F := fun z =>
    heatD2 (z.1.1 - z.1.2) ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) z.2 • f z.1.2 (x - z.2)
  have hD : MeasurableSet D := by
    apply MeasurableSet.inter (s₁ := {z : (Real × Real) × V | z.1.2 ∈ Ioc (0 : Real) S}) (s₂ := {z | z.1.2 < z.1.1})
    · exact measurableSet_Ioc.preimage (measurable_snd.comp measurable_fst)
    · exact measurableSet_lt (measurable_snd.comp measurable_fst)
        (measurable_fst.comp measurable_fst)
  have hpsi : Continuous psi := by
    unfold psi parabolicPoint
    fun_prop
  have hsourceD : Continuous (fun z : D => f z.1.1.2 (x - z.1.2)) := by
    exact ((hsource.continuous halpha0).comp hpsi).congr fun _ => rfl
  have hkernelD : Continuous (fun z : D =>
      heatD2 (z.1.1.1 - z.1.1.2) ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i) z.1.2) := by
    let ρ : D → Real := fun z => Real.sqrt (z.1.1.1 - z.1.1.2)
    have hq : Continuous (fun z : D => z.1.1.1 - z.1.1.2) := by fun_prop
    have hρ : Continuous ρ := by
      exact Real.continuous_sqrt.comp hq
    have hρne : ∀ z : D, ρ z ≠ 0 := by
      intro z
      exact (Real.sqrt_pos.2 (sub_pos.mpr z.2.2)).ne'
    have hρinv : Continuous (fun z : D => (ρ z)⁻¹) :=
      hρ.inv₀ hρne
    have hpowInv : Continuous
        (fun z : D => (ρ z ^ Module.finrank Real V)⁻¹) :=
      (hρ.pow _).inv₀ (fun z => pow_ne_zero _ (hρne z))
    have harg : Continuous (fun z : D => (ρ z)⁻¹ • z.1.2) :=
      hρinv.smul (continuous_snd.comp continuous_subtype_val)
    have hbase : Continuous (fun y : V =>
        baseD2 ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) y) := by
      unfold baseD2 baseHeat
      fun_prop
    unfold heatD2 heatScale
    change Continuous (fun z : D =>
      (ρ z ^ Module.finrank Real V)⁻¹ * (ρ z)⁻¹ * (ρ z)⁻¹ *
        baseD2 ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) ((ρ z)⁻¹ • z.1.2))
    exact (((hpowInv.mul hρinv).mul hρinv).mul (hbase.comp harg))
  have hg : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hkernelD.smul hsourceD
  have hind : AEStronglyMeasurable (D.indicator g)
      (((volume : Measure Real).prod volume).prod volume) := by
    rw [aestronglyMeasurable_indicator_iff hD]
    exact hg.aestronglyMeasurable hD
  rw [Measure.prod_restrict, Measure.restrict_prod_eq_prod_univ]
  refine hind.restrict.congr ?_
  filter_upwards [ae_restrict_mem
    ((measurableSet_Ioc.prod measurableSet_Ioc).prod MeasurableSet.univ)] with z hz
  have hzs : z.1.2 ∈ Ioc (0 : Real) S :=
    ⟨hz.1.2.1, hz.1.2.2.trans htS⟩
  by_cases hsr : z.1.2 < z.1.1
  · have hzD : z ∈ D := ⟨hzs, hsr⟩
    rw [Set.indicator_of_mem hzD]
    simp only [heatLapTriangleIntegrand, ite_eq_left hsr, g]
  · have hzD : z ∉ D := fun h => hsr h.2
    rw [Set.indicator_of_notMem hzD]
    simp only [heatLapTriangleIntegrand, ite_eq_right hsr]

omit [Nontrivial V] [CompleteSpace F] in
private theorem heatLapTriangle_aestronglyMeasurable_of_holder
    {alpha Csource : NNReal} (halpha0 : 0 < alpha)
    {S t : Real} (htS : t ≤ S)
    (f : Real → BoundedContinuousFunction V F)
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (x : V) :
    AEStronglyMeasurable (heatLapTriangle f x)
      ((volume.restrict (Ioc (0 : Real) t)).prod
        (volume.restrict (Ioc (0 : Real) t))) := by
  let μ : Measure Real := volume.restrict (Ioc (0 : Real) t)
  have hterm : ∀ i : Fin (Module.finrank Real V),
      AEStronglyMeasurable
        (fun z : Real × Real => if z.2 < z.1 then
          heatD2Convolution (z.1 - z.2) ((stdOrthonormalBasis Real V) i)
            ((stdOrthonormalBasis Real V) i) (f z.2) x else 0) (μ.prod μ) := by
    intro i
    have hraw := (heatLapTriangleIntegrand_aestronglyMeasurable
      halpha0 htS f hsource x i).integral_prod_right'
    apply hraw.congr
    filter_upwards with z
    by_cases hsr : z.2 < z.1
    · simp only [heatLapTriangleIntegrand, ite_eq_left hsr]
      rfl
    · simp only [heatLapTriangleIntegrand, ite_eq_right hsr, integral_zero]
  have hsum : AEStronglyMeasurable
      (fun z : Real × Real =>
        ∑ i : Fin (Module.finrank Real V), if z.2 < z.1 then
          heatD2Convolution (z.1 - z.2) ((stdOrthonormalBasis Real V) i)
            ((stdOrthonormalBasis Real V) i) (f z.2) x else 0) (μ.prod μ) := by
    fun_prop
  apply hsum.congr
  filter_upwards with z
  by_cases hsr : z.2 < z.1
  · simp only [heatLapTriangle, heatLapSup, ite_eq_left hsr]
  · simp only [heatLapTriangle, ite_eq_right hsr, Finset.sum_const_zero]

private def heatLapTriangleMajor (alpha K : NNReal) (z : Real × Real) : Real :=
  if z.2 < z.1 then
    Module.finrank Real V * ((K : Real) * heatC2Holder (V := V) alpha) *
      holderHeatScale alpha (z.1 - z.2)
  else 0

omit [Nontrivial V] in
private theorem heatLapTriangleMajor_nonneg
    {alpha K : NNReal} (z : Real × Real) :
    0 ≤ heatLapTriangleMajor (V := V) alpha K z := by
  by_cases h : z.2 < z.1
  · simp only [heatLapTriangleMajor, ite_eq_left h]
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (NNReal.coe_nonneg K)
          (heatC2Holder_nonneg (V := V) alpha)))
      (Real.rpow_nonneg (sub_pos.mpr h).le _)
  · simp only [heatLapTriangleMajor, ite_eq_right h, le_refl]

omit [Nontrivial V] in
private theorem heatLapTriangleMajor_aestronglyMeasurable
    {alpha K : NNReal} {t : Real} :
    AEStronglyMeasurable (heatLapTriangleMajor (V := V) alpha K)
      ((volume.restrict (Ioc (0 : Real) t)).prod
        (volume.restrict (Ioc (0 : Real) t))) := by
  let A : Set (Real × Real) := {z | z.2 < z.1}
  let g : Real × Real → Real := fun z =>
    Module.finrank Real V * ((K : Real) * heatC2Holder (V := V) alpha) *
      holderHeatScale alpha (z.1 - z.2)
  have hA : MeasurableSet A := by
    exact measurableSet_lt measurable_snd measurable_fst
  have hg : ContinuousOn g A := by
    unfold g holderHeatScale
    apply continuousOn_const.mul
    apply ContinuousOn.rpow_const
      (continuous_fst.sub continuous_snd).continuousOn
    intro z hz
    exact Or.inl (sub_ne_zero.mpr (ne_of_gt hz))
  have hind : AEStronglyMeasurable (A.indicator g)
      ((volume : Measure Real).prod volume) := by
    rw [aestronglyMeasurable_indicator_iff hA]
    exact hg.aestronglyMeasurable hA
  rw [Measure.prod_restrict]
  refine hind.restrict.congr ?_
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : z ∈ A
  · have hz' : z.2 < z.1 := by simpa only [A, Set.mem_ofPred_eq] using hz
    rw [Set.indicator_of_mem hz]
    simp only [heatLapTriangleMajor, ite_eq_left hz', g]
  · have hz' : ¬ z.2 < z.1 := by simpa only [A, Set.mem_ofPred_eq] using hz
    rw [Set.indicator_of_notMem hz]
    simp only [heatLapTriangleMajor, ite_eq_right hz']

omit [Nontrivial V] in
private theorem integral_heatLapTriangleMajor_right
    {alpha K : NNReal} (halpha : 0 < alpha)
    {t r : Real} (hr : r ∈ Ioc (0 : Real) t) :
    (∫ s : Real, heatLapTriangleMajor (V := V) alpha K (r, s)
      ∂(volume.restrict (Ioc (0 : Real) t))) =
      Module.finrank Real V * ((K : Real) * heatC2Holder (V := V) alpha) *
        ((2 / (alpha : Real)) * r ^ ((alpha : Real) / 2)) := by
  have hsection :
      (∫ s : Real, heatLapTriangleMajor (V := V) alpha K (r, s)
        ∂(volume.restrict (Ioc (0 : Real) t))) =
        ∫ s : Real in 0..r,
          Module.finrank Real V * ((K : Real) * heatC2Holder (V := V) alpha) *
            holderHeatScale alpha (r - s) := by
    rw [intervalIntegral.integral_of_le hr.1.le]
    rw [← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ r := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hsr0
    by_cases hs : s ∈ Ioc (0 : Real) t
    · by_cases hsr : s < r
      · have hsrMem : s ∈ Ioc (0 : Real) r := ⟨hs.1, hsr.le⟩
        simp [Set.indicator_of_mem hs, Set.indicator_of_mem hsrMem,
          heatLapTriangleMajor, hsr]
      · have hsrMem : s ∉ Ioc (0 : Real) r := fun h =>
          hsr (lt_of_le_of_ne h.2 hsr0)
        simp [Set.indicator, hs, hsrMem, heatLapTriangleMajor, hsr]
    · have hsrMem : s ∉ Ioc (0 : Real) r := by
        intro h
        exact hs ⟨h.1, h.2.trans hr.2⟩
      simp [Set.indicator, hs, hsrMem]
  rw [hsection, intervalIntegral.integral_const_mul,
    timeHolderHeatScale_int halpha]

omit [Nontrivial V] in
private theorem heatLapTriangleMajor_integrable
    {alpha K : NNReal} (halpha : 0 < alpha)
    {t : Real} (ht : 0 < t) :
    Integrable (heatLapTriangleMajor (V := V) alpha K)
      ((volume.restrict (Ioc (0 : Real) t)).prod
        (volume.restrict (Ioc (0 : Real) t))) := by
  let μ : Measure Real := volume.restrict (Ioc (0 : Real) t)
  let A : Real :=
    Module.finrank Real V * ((K : Real) * heatC2Holder (V := V) alpha)
  have hmeas : AEStronglyMeasurable
      (heatLapTriangleMajor (V := V) alpha K) (μ.prod μ) := by
    simpa only [μ] using
      heatLapTriangleMajor_aestronglyMeasurable (V := V) (alpha := alpha)
        (K := K) (t := t)
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      hmeas.prodMk_left] with r hr hrmeas
    have hraw : IntervalIntegrable
        (fun s : Real => A * holderHeatScale alpha (r - s)) volume 0 r :=
      (holderHeatScale_intble halpha).const_mul A
    have hOn : IntegrableOn
        (fun s : Real => A * holderHeatScale alpha (r - s))
        (Ioo (0 : Real) r) volume := by
      have hIoc : IntegrableOn
          (fun s : Real => A * holderHeatScale alpha (r - s))
          (Ioc (0 : Real) r) volume := by
        simpa only [intervalIntegrable_iff, uIoc_of_le hr.1.le] using hraw
      exact hIoc.mono_set Ioo_subset_Ioc_self
    have hglobal := hOn.integrable_indicator measurableSet_Ioo
    refine (hglobal.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hsr : s < r
    · have hmem : s ∈ Ioo (0 : Real) r := ⟨hs.1, hsr⟩
      simp [heatLapTriangleMajor, A, hsr, Set.indicator_of_mem hmem]
    · have hmem : s ∉ Ioo (0 : Real) r := fun h => hsr h.2
      simp [heatLapTriangleMajor, A, hsr, hmem]
  · have hrpowInt : IntervalIntegrable
        (fun r : Real => r ^ ((alpha : Real) / 2)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by
        have halphaReal : 0 < (alpha : Real) := by exact_mod_cast halpha
        linarith)
    have houter : Integrable
        (fun r : Real => A * ((2 / (alpha : Real)) *
          r ^ ((alpha : Real) / 2))) μ := by
      have hraw := hrpowInt.const_mul (A * (2 / (alpha : Real)))
      have hIoc : IntegrableOn
          (fun r : Real => A * ((2 / (alpha : Real)) *
            r ^ ((alpha : Real) / 2))) (Ioc (0 : Real) t) volume := by
        simpa only [intervalIntegrable_iff, uIoc_of_le ht.le,
          mul_assoc] using hraw
      change IntegrableOn
        (fun r : Real => A * ((2 / (alpha : Real)) *
          r ^ ((alpha : Real) / 2))) (Ioc (0 : Real) t) volume
      exact hIoc
    refine houter.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    calc
      A * ((2 / (alpha : Real)) * r ^ ((alpha : Real) / 2)) =
          ∫ s : Real, heatLapTriangleMajor (V := V) alpha K (r, s) ∂μ := by
        symm
        simpa only [μ, A] using
          integral_heatLapTriangleMajor_right (V := V) halpha hr
      _ = ∫ s : Real, ‖heatLapTriangleMajor (V := V) alpha K (r, s)‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards with s
        rw [Real.norm_eq_abs,
          abs_of_nonneg (heatLapTriangleMajor_nonneg (V := V) (r, s))]

private theorem heatLapTriangle_integrable_of_aestronglyMeasurable
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (x : V)
    (hmeas : AEStronglyMeasurable (heatLapTriangle f x)
      ((volume.restrict (Ioc (0 : Real) t)).prod
        (volume.restrict (Ioc (0 : Real) t)))) :
    Integrable (heatLapTriangle f x)
      ((volume.restrict (Ioc (0 : Real) t)).prod
        (volume.restrict (Ioc (0 : Real) t))) := by
  apply (heatLapTriangleMajor_integrable (V := V) (K := K) halpha0 ht).mono' hmeas
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  by_cases hsr : z.2 < z.1
  · have hraw := heatLapSup_norm_le_of_holder halpha0 halpha1
      (sub_pos.mpr hsr) (hf z.2 ⟨hz.2.1.le, hz.2.2⟩) x
    simpa only [heatLapTriangle, heatLapTriangleMajor, ite_eq_left hsr] using
      hraw.trans_eq (by ring)
  · simp [heatLapTriangle, heatLapTriangleMajor, hsr]

omit [Nontrivial V] [CompleteSpace F] in
private theorem integral_heatLapTriangle_right
    {t r : Real} (hr : r ∈ Ioc (0 : Real) t)
    (f : Real → BoundedContinuousFunction V F) (x : V) :
    (∫ s : Real, heatLapTriangle f x (r, s)
      ∂(volume.restrict (Ioc (0 : Real) t))) = heatLapPotential r f x := by
  unfold heatLapPotential
  rw [intervalIntegral.integral_of_le hr.1.le]
  rw [← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ r := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hne
  by_cases hs : s ∈ Ioc (0 : Real) t
  · by_cases hsr : s < r
    · have hsrMem : s ∈ Ioc (0 : Real) r := ⟨hs.1, hsr.le⟩
      simp [Set.indicator_of_mem hs, Set.indicator_of_mem hsrMem,
        heatLapTriangle, hsr]
    · have hsrMem : s ∉ Ioc (0 : Real) r := fun h =>
        hsr (lt_of_le_of_ne h.2 hne)
      simp [Set.indicator, hs, hsrMem, heatLapTriangle, hsr]
  · have hsrMem : s ∉ Ioc (0 : Real) r := by
      intro h
      exact hs ⟨h.1, h.2.trans hr.2⟩
    simp [Set.indicator, hs, hsrMem]

private theorem integral_heatLapTriangle_left
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t s : Real} (hs : s ∈ Ioo (0 : Real) t)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ r ∈ Icc (0 : Real) t, HolderWith K alpha (f r)) (x : V) :
    (∫ r : Real, heatLapTriangle f x (r, s)
      ∂(volume.restrict (Ioc (0 : Real) t))) =
      heatSup (t - s) (f s) x - f s x := by
  have hst : s ≤ t := hs.2.le
  have hsection :
      (∫ r : Real, heatLapTriangle f x (r, s)
        ∂(volume.restrict (Ioc (0 : Real) t))) =
        ∫ r : Real in s..t, heatLapSup (r - s) (f s) x := by
    rw [intervalIntegral.integral_of_le hst]
    rw [← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Ioc (0 : Real) t
    · by_cases hsr : s < r
      · have hrt : r ∈ Ioc s t := ⟨hsr, hr.2⟩
        simp [Set.indicator_of_mem hr, Set.indicator_of_mem hrt,
          heatLapTriangle, hsr]
      · have hrt : r ∉ Ioc s t := fun h => hsr h.1
        simp [Set.indicator, hr, hrt, heatLapTriangle, hsr]
    · have hrt : r ∉ Ioc s t := by
        intro h
        exact hr ⟨hs.1.trans h.1, h.2⟩
      simp [Set.indicator, hr, hrt]
  rw [hsection]
  change (∫ r : Real in s..t,
    (fun q : Real => heatLapSup q (f s) x) (r - s)) = _
  rw [intervalIntegral.integral_comp_sub_right
    (fun q : Real => heatLapSup q (f s) x) s]
  simp only [sub_self]
  exact heatSup_primitive_of_holder halpha0 halpha1 (sub_pos.mpr hs.2)
    (f s) (hf s ⟨hs.1.le, hs.2.le⟩) x

theorem heatDuhamel_eq_integral_add_heatLapPotential
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t : Real} (ht : 0 < t)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ s ∈ Icc (0 : Real) t, HolderWith K alpha (f s))
    (x : V)
    (hftime : IntervalIntegrable (fun s : Real => f s x) volume 0 t)
    (htriangle : Integrable (heatLapTriangle f x)
      ((volume.restrict (Ioc (0 : Real) t)).prod
        (volume.restrict (Ioc (0 : Real) t)))) :
    heatDuhamel t f x =
      ∫ r : Real in 0..t, f r x + heatLapPotential r f x := by
  let μ : Measure Real := volume.restrict (Ioc (0 : Real) t)
  have hlapMu : Integrable (fun r : Real => heatLapPotential r f x) μ := by
    refine htriangle.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact integral_heatLapTriangle_right hr f x
  have hdiffMu : Integrable
      (fun s : Real => heatSup (t - s) (f s) x - f s x) μ := by
    refine htriangle.integral_prod_right.congr ?_
    have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
      simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (s := Ioc (0 : Real) t) hne] with s hs hst
    exact integral_heatLapTriangle_left halpha0 halpha1
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩ f hf x
  have hlapInt : IntervalIntegrable
      (fun r : Real => heatLapPotential r f x) volume 0 t := by
    rw [intervalIntegrable_iff, uIoc_of_le ht.le]
    exact hlapMu
  have hdiffInt : IntervalIntegrable
      (fun s : Real => heatSup (t - s) (f s) x - f s x) volume 0 t := by
    rw [intervalIntegrable_iff, uIoc_of_le ht.le]
    exact hdiffMu
  have hlapEqMu :
      (∫ r : Real, heatLapPotential r f x ∂μ) =
        ∫ s : Real, heatSup (t - s) (f s) x - f s x ∂μ := by
    calc
      (∫ r : Real, heatLapPotential r f x ∂μ) =
          ∫ r : Real, (∫ s : Real, heatLapTriangle f x (r, s) ∂μ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact (integral_heatLapTriangle_right hr f x).symm
      _ = ∫ s : Real, (∫ r : Real, heatLapTriangle f x (r, s) ∂μ) ∂μ := by
        exact integral_integral_swap htriangle
      _ = ∫ s : Real, heatSup (t - s) (f s) x - f s x ∂μ := by
        apply integral_congr_ae
        have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
          simp [ae_iff, measure_singleton]
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (s := Ioc (0 : Real) t) hne] with s hs hst
        exact integral_heatLapTriangle_left halpha0 halpha1
          ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩ f hf x
  have hlapEq :
      (∫ r : Real in 0..t, heatLapPotential r f x) =
        ∫ s : Real in 0..t, heatSup (t - s) (f s) x - f s x := by
    rw [intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_of_le ht.le]
    exact hlapEqMu
  have hheatInt : IntervalIntegrable
      (fun s : Real => heatSup (t - s) (f s) x) volume 0 t := by
    have hadd := hdiffInt.add hftime
    have heq : (fun s : Real =>
        (heatSup (t - s) (f s) x - f s x) + f s x) =
        fun s : Real => heatSup (t - s) (f s) x := by
      funext s
      abel
    rw [heq] at hadd
    exact hadd
  unfold heatDuhamel
  calc
    (∫ s : Real in 0..t, heatSup (t - s) (f s) x) =
        (∫ s : Real in 0..t, f s x) +
          ∫ s : Real in 0..t, heatSup (t - s) (f s) x - f s x := by
      rw [intervalIntegral.integral_sub hheatInt hftime]
      abel
    _ = (∫ s : Real in 0..t, f s x) +
        ∫ r : Real in 0..t, heatLapPotential r f x := by rw [hlapEq]
    _ = ∫ r : Real in 0..t, f r x + heatLapPotential r f x :=
      (intervalIntegral.integral_add hftime hlapInt).symm

theorem heatDuhamelTimeDerivative_continuousAt
    {alpha K Csource : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S t : Real} (ht : t ∈ Ioo (0 : Real) S)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ r ∈ Icc (0 : Real) S, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (hmeas2 : ∀ q ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupHessian (q - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) q)))
    (x : V) :
    ContinuousAt
      (fun q : Real => heatDuhamelTimeDerivativeField (fun r z => f r z)
        (parabolicPoint q x)) t := by
  let Q : Set (ParabolicPoint V) :=
    parabolicCylinder (Ioc (0 : Real) S) Set.univ
  have hcand := heatDuhamelTimeDerivativeField_holderWith_restrict_of_holder
    halpha0 halpha1 (fun r z => f r z) hf hsource
      (fun q hq z i => heatD2Convolution_time_aestronglyMeasurable hq.1 f
        (hmeas2 q hq) ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i) z)
  have hcandCont : Continuous
      (Q.domRestrict (heatDuhamelTimeDerivativeField (fun r z => f r z))) :=
    hcand.continuous halpha0
  let phi : Ioc (0 : Real) S → Q := fun q =>
    ⟨parabolicPoint q.1 x, ⟨q.2, Set.mem_univ x⟩⟩
  have hphi : Continuous phi := by
    unfold phi parabolicPoint
    fun_prop
  have hcomp : Continuous (fun q : Ioc (0 : Real) S =>
      heatDuhamelTimeDerivativeField (fun r z => f r z)
        (parabolicPoint q.1 x)) := by
    exact (hcandCont.comp hphi).congr fun _ => rfl
  have hOn : ContinuousOn
      (fun q : Real => heatDuhamelTimeDerivativeField (fun r z => f r z)
        (parabolicPoint q x)) (Ioc (0 : Real) S) :=
    continuousOn_iff_continuous_domRestrict.mpr hcomp
  exact (hOn t ⟨ht.1, ht.2.le⟩).continuousAt (Ioc_mem_nhds ht.1 ht.2)

theorem heatDuhamel_time_of_integrable_triangle
    {alpha K Csource : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S t : Real} (ht : t ∈ Ioo (0 : Real) S)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ r ∈ Icc (0 : Real) S, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (hmeas2 : ∀ q ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupHessian (q - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) q)))
    (hftime : ∀ q ∈ Ioc (0 : Real) S, ∀ z : V,
      IntervalIntegrable (fun s : Real => f s z) volume 0 q)
    (htriangle : ∀ q ∈ Ioc (0 : Real) S, ∀ z : V,
      Integrable (heatLapTriangle f z)
        ((volume.restrict (Ioc (0 : Real) q)).prod
          (volume.restrict (Ioc (0 : Real) q))))
    (x : V) :
    HasDerivAt (fun q : Real => heatDuhamel q f x)
      (heatDuhamelTimeDerivativeField (fun r z => f r z)
        (parabolicPoint t x)) t := by
  let g : Real → F := fun q =>
    heatDuhamelTimeDerivativeField (fun r z => f r z) (parabolicPoint q x)
  have hg : ContinuousAt g t := by
    simpa only [g] using heatDuhamelTimeDerivative_continuousAt
      halpha0 halpha1 ht f hf hsource hmeas2 x
  have heq : ∀ q ∈ Ioc (0 : Real) S,
      heatDuhamel q f x = ∫ r : Real in 0..q, g r := by
    intro q hq
    have hfq : ∀ r ∈ Icc (0 : Real) q, HolderWith K alpha (f r) := by
      intro r hr
      exact hf r ⟨hr.1, hr.2.trans hq.2⟩
    rw [heatDuhamel_eq_integral_add_heatLapPotential halpha0 halpha1.le hq.1
      f hfq x (hftime q hq x) (htriangle q hq x)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with r
    intro hr
    rw [uIoc_of_le hq.1.le] at hr
    have hrpos : 0 < r := hr.1
    have hrS : r ∈ Ioc (0 : Real) S := ⟨hrpos, hr.2.trans hq.2⟩
    rw [heatLapPotential_eq_heatLapDuhamel halpha0 halpha1.le hrpos f
      (fun s hs => hf s ⟨hs.1, hs.2.trans hrS.2⟩) (hmeas2 r hrS) x]
    rfl
  have hgInt : IntervalIntegrable g volume 0 t := by
    let μ : Measure Real := volume.restrict (Ioc (0 : Real) t)
    have htS : t ∈ Ioc (0 : Real) S := ⟨ht.1, ht.2.le⟩
    have hlapMu : Integrable (fun r : Real => heatLapPotential r f x) μ := by
      refine (htriangle t htS x).integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact integral_heatLapTriangle_right hr f x
    have hlapInt : IntervalIntegrable
        (fun r : Real => heatLapPotential r f x) volume 0 t := by
      rw [intervalIntegrable_iff, uIoc_of_le ht.1.le]
      exact hlapMu
    have hsumInt := (hftime t htS x).add hlapInt
    refine hsumInt.congr ?_
    intro r hr
    rw [uIoc_of_le ht.1.le] at hr
    have hrS : r ∈ Ioc (0 : Real) S := ⟨hr.1, hr.2.trans ht.2.le⟩
    change f r x + heatLapPotential r f x = f r x + heatLapDuhamel r (fun s z => f s z) x
    rw [heatLapPotential_eq_heatLapDuhamel halpha0 halpha1.le hr.1 f
      (fun s hs => hf s ⟨hs.1, hs.2.trans hrS.2⟩) (hmeas2 r hrS) x]
  have hgMeas : StronglyMeasurableAtFilter g (nhds t) volume := by
    apply ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun q hq => ?_) t ht
    simpa only [g] using heatDuhamelTimeDerivative_continuousAt
      halpha0 halpha1 hq f hf hsource hmeas2 x
  have hprim : HasDerivAt (fun q : Real => ∫ r : Real in 0..q, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hgInt hgMeas hg
  apply hprim.congr_of_eventuallyEq
  filter_upwards [Ioc_mem_nhds ht.1 ht.2] with q hq
  exact heq q hq

theorem heatDuhamel_time_of_intervalIntegrable
    {alpha K Csource : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S t : Real} (ht : t ∈ Ioo (0 : Real) S)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ r ∈ Icc (0 : Real) S, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (hmeas2 : ∀ q ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupHessian (q - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) q)))
    (hftime : ∀ q ∈ Ioc (0 : Real) S, ∀ z : V,
      IntervalIntegrable (fun s : Real => f s z) volume 0 q)
    (x : V) :
    HasDerivAt (fun q : Real => heatDuhamel q f x)
      (heatDuhamelTimeDerivativeField (fun r z => f r z)
        (parabolicPoint t x)) t := by
  apply heatDuhamel_time_of_integrable_triangle halpha0 halpha1 ht f hf hsource
    hmeas2 hftime
  · intro q hq z
    exact heatLapTriangle_integrable_of_aestronglyMeasurable
      halpha0 halpha1.le hq.1 f
        (fun s hs => hf s ⟨hs.1, hs.2.trans hq.2⟩) z
        (heatLapTriangle_aestronglyMeasurable_of_holder
          halpha0 hq.2 f hsource z)

omit [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedSpace Real F] [CompleteSpace F] in
private theorem heatSource_intervalIntegrable_of_holder
    {alpha Csource : NNReal} (halpha0 : 0 < alpha)
    {S t : Real} (ht : t ∈ Ioc (0 : Real) S)
    (f : Real → BoundedContinuousFunction V F)
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (x : V) : IntervalIntegrable (fun r : Real => f r x) volume 0 t := by
  let Q : Set (ParabolicPoint V) :=
    parabolicCylinder (Ioc (0 : Real) S) Set.univ
  let phi : Ioc (0 : Real) S → Q := fun q =>
    ⟨parabolicPoint q.1 x, ⟨q.2, Set.mem_univ x⟩⟩
  have hphi : Continuous phi := by
    unfold phi parabolicPoint
    fun_prop
  have hcomp : Continuous (fun q : Ioc (0 : Real) S => f q.1 x) := by
    exact ((hsource.continuous halpha0).comp hphi).congr fun _ => rfl
  have hOn : ContinuousOn (fun r : Real => f r x) (Ioc (0 : Real) S) :=
    continuousOn_iff_continuous_domRestrict.mpr hcomp
  have hmeas : AEStronglyMeasurable (fun r : Real => f r x)
      (volume.restrict (Ioc (0 : Real) t)) :=
    (hOn.mono fun r (hr : r ∈ Ioc (0 : Real) t) => ⟨hr.1, hr.2.trans ht.2⟩).aestronglyMeasurable
      measurableSet_Ioc
  have hint : IntegrableOn (fun r : Real => f r x) (Ioc (0 : Real) t) volume := by
    apply IntegrableOn.of_bound measure_Ioc_lt_top hmeas
      (‖f t x‖ + (Csource : Real) * t ^ ((alpha : Real) / 2))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hdist := parabolicHolder_time_dist_le hsource
      (t := r) (s := t) (x := x)
      ⟨⟨hr.1, hr.2.trans ht.2⟩, Set.mem_univ x⟩
      ⟨ht, Set.mem_univ x⟩
    have habs : |r - t| ≤ t := by
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith [hr.1]
    have hpow : |r - t| ^ ((alpha : Real) / 2) ≤
        t ^ ((alpha : Real) / 2) :=
      Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)
    calc
      ‖f r x‖ ≤ ‖f t x‖ + ‖f r x - f t x‖ :=
        norm_le_norm_add_norm_sub' _ _
      _ = ‖f t x‖ + dist (f r x) (f t x) := by rw [dist_eq_norm]
      _ ≤ ‖f t x‖ + (Csource : Real) *
          |r - t| ^ ((alpha : Real) / 2) := by
        simpa only [parabolicPoint_time, parabolicPoint_space] using
          add_le_add (le_refl ‖f t x‖) hdist
      _ ≤ ‖f t x‖ + (Csource : Real) *
          t ^ ((alpha : Real) / 2) := by
        exact add_le_add (le_refl ‖f t x‖)
          (mul_le_mul_of_nonneg_left hpow (NNReal.coe_nonneg Csource))
  simpa only [intervalIntegrable_iff, uIoc_of_le ht.1.le] using hint

theorem heatDuhamel_time
    {alpha K Csource : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S t : Real} (ht : t ∈ Ioo (0 : Real) S)
    (f : Real → BoundedContinuousFunction V F)
    (hf : ∀ r ∈ Icc (0 : Real) S, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (hmeas2 : ∀ q ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupHessian (q - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) q)))
    (x : V) :
    HasDerivAt (fun q : Real => heatDuhamel q f x)
      (heatDuhamelTimeDerivativeField (fun r z => f r z)
        (parabolicPoint t x)) t := by
  apply heatDuhamel_time_of_intervalIntegrable halpha0 halpha1 ht f hf hsource
    hmeas2
  intro q hq z
  exact heatSource_intervalIntegrable_of_holder halpha0 hq f hsource z

theorem eParabolicC2HolderGaugeOn_heatDuhamel_le_of_lower_jets
    {alpha K B Csource C0 C1 : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S T : Real} (hT : 0 ≤ T) (hTS : T < S)
    (f : Real → BoundedContinuousFunction V F)
    (hzero : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 0 (fun t x => heatDuhamel t f x) p‖ ≤ C0)
    (hone : ∀ p ∈ parabolicCylinder (Ioc (0 : Real) T) Set.univ,
      ‖parabolicSpatialJet 1 (fun t x => heatDuhamel t f x) p‖ ≤ C1)
    (hbound : ∀ r ∈ Icc (0 : Real) S, ‖f r‖ ≤ B)
    (hf : ∀ r ∈ Icc (0 : Real) S, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (hmeas0 : ∀ t ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSup (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : ∀ t ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupGradient (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ t ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupHessian (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ)
      (fun t x => heatDuhamel t f x) ≤
      heatPotentialC2HolderGaugeConst (V := V)
        alpha K B Csource C0 C1 T := by
  apply eParabolicC2HolderGaugeOn_heatDuhamel_le_of_lower_jets_of_time_realization
    halpha0 halpha1 hT f hzero hone
  · intro r hr
    exact hbound r ⟨hr.1, hr.2.trans hTS.le⟩
  · intro r hr
    exact hf r ⟨hr.1, hr.2.trans hTS.le⟩
  · apply HolderWith.restrict_iff.mpr
    exact (HolderWith.restrict_iff.mp hsource).mono fun p hp =>
      ⟨⟨hp.1.1, hp.1.2.trans hTS.le⟩, hp.2⟩
  · intro p hp
    exact heatDuhamel_time halpha0 halpha1
      ⟨hp.1.1, lt_of_le_of_lt hp.1.2 hTS⟩ f hf hsource
        hmeas2 p.space
  · intro t ht z
    exact hmeas0 t ⟨ht.1, ht.2.trans hTS.le⟩ z
  · intro t ht z
    exact hmeas1 t ⟨ht.1, ht.2.trans hTS.le⟩ z
  · intro t ht z
    exact hmeas2 t ⟨ht.1, ht.2.trans hTS.le⟩ z

end DifferentialGeometry.Analysis.Parabolic.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/TimeRealization.lean ======
