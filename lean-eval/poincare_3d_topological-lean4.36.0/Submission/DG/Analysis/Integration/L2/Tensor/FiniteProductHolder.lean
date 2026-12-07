-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Holder/Weighted.lean, DifferentialGeometry/Analysis/Integration/L2/Tensor/FiniteProductHolder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Inner
import Submission.DG.Analysis.Integration.L2.SmoothSections.Integrability
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Holder/Weighted.lean ======
section



noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators MeasureTheory

namespace DifferentialGeometry.Integral

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

theorem holder_integral_prod_rpow_le_prod_integral_rpow
    (t : Finset ι) (f : ι → α → ℝ) (θ : ι → ℝ)
    (hf_int : ∀ i ∈ t, Integrable (f i) μ)
    (hf_nn : ∀ i ∈ t, 0 ≤ᵐ[μ] f i)
    (hθ : ∀ i ∈ t, 0 ≤ θ i) (hθ1 : ∑ i ∈ t, θ i = 1) :
    ∫ x, ∏ i ∈ t, f i x ^ θ i ∂μ ≤ ∏ i ∈ t, (∫ x, f i x ∂μ) ^ θ i := by
  classical
  have hae : ∀ᵐ x ∂μ, ∀ i ∈ t, 0 ≤ f i x :=
    (Filter.eventually_all_finset t).mpr fun i hi => hf_nn i hi
  have hmeas : ∀ i ∈ t, AEMeasurable (f i) μ := fun i hi => (hf_int i hi).aemeasurable
  have hF_meas : AEMeasurable (fun x => ∏ i ∈ t, f i x ^ θ i) μ :=
    Finset.aemeasurable_fun_prod t fun i hi => (hmeas i hi).pow_const (θ i)
  have hF_nn : 0 ≤ᵐ[μ] fun x => ∏ i ∈ t, f i x ^ θ i := by
    filter_upwards [hae] with x hx
    exact Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hx i hi) (θ i)
  rw [integral_eq_lintegral_of_nonneg_ae hF_nn hF_meas.aestronglyMeasurable]
  have hoR : ∀ i ∈ t, AEMeasurable (fun x => ENNReal.ofReal (f i x)) μ :=
    fun i hi => ENNReal.measurable_ofReal.comp_aemeasurable (hmeas i hi)
  have hlin := ENNReal.lintegral_prod_norm_pow_le t hoR hθ1 hθ
  have hcongr : (∫⁻ x, ENNReal.ofReal (∏ i ∈ t, f i x ^ θ i) ∂μ) =
      ∫⁻ x, ∏ i ∈ t, ENNReal.ofReal (f i x) ^ θ i ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [ENNReal.ofReal_prod_of_nonneg fun i hi => Real.rpow_nonneg (hx i hi) (θ i)]
    exact Finset.prod_congr rfl fun i hi =>
      (ENNReal.ofReal_rpow_of_nonneg (hx i hi) (hθ i hi)).symm
  have hfin : ∀ i ∈ t, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ≠ ⊤ :=
    fun i hi => (Integrable.lintegral_lt_top (hf_int i hi)).ne
  have hRfin : (∏ i ∈ t, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ^ θ i) ≠ ⊤ :=
    (ENNReal.prod_lt_top fun i hi =>
      ENNReal.rpow_lt_top_of_nonneg (hθ i hi) (hfin i hi)).ne
  calc
    (∫⁻ x, ENNReal.ofReal (∏ i ∈ t, f i x ^ θ i) ∂μ).toReal ≤
        (∏ i ∈ t, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ^ θ i).toReal := by
      refine ENNReal.toReal_mono hRfin ?_
      rw [hcongr]
      exact hlin
    _ = ∏ i ∈ t, (∫ x, f i x ∂μ) ^ θ i := by
      rw [ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← ENNReal.toReal_rpow,
        integral_eq_lintegral_of_nonneg_ae (hf_nn i hi)
          (hf_int i hi).aestronglyMeasurable]

theorem holder_integral_mul_rpow_le
    {f g : α → ℝ} {theta : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g)
    (htheta : 0 ≤ theta) (htheta_one : theta ≤ 1) :
    ∫ x, f x ^ theta * g x ^ (1 - theta) ∂μ ≤
      (∫ x, f x ∂μ) ^ theta * (∫ x, g x ∂μ) ^ (1 - theta) := by
  let F : Fin 2 → α → ℝ := ![f, g]
  let Theta : Fin 2 → ℝ := ![theta, 1 - theta]
  have h := holder_integral_prod_rpow_le_prod_integral_rpow
    (Finset.univ : Finset (Fin 2)) F Theta
    (by
      intro i _
      fin_cases i
      · simpa [F] using hf
      · simpa [F] using hg)
    (by
      intro i _
      fin_cases i
      · simpa [F] using hf_nn
      · simpa [F] using hg_nn)
    (by
      intro i _
      fin_cases i
      · simpa [Theta] using htheta
      · simpa [Theta] using sub_nonneg.mpr htheta_one)
    (by simp [Theta, Fin.sum_univ_two])
  simpa [F, Theta, Fin.prod_univ_two] using h

theorem integral_rpow_le_interpolation
    {f : α → ℝ} {p q theta : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hfp : Integrable (fun x => f x ^ p) μ)
    (hfq : Integrable (fun x => f x ^ q) μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f)
    (htheta : 0 ≤ theta) (htheta_one : theta ≤ 1) :
    (∫ x, f x ^ (theta * p + (1 - theta) * q) ∂μ) ≤
      (∫ x, f x ^ p ∂μ) ^ theta *
        (∫ x, f x ^ q ∂μ) ^ (1 - theta) := by
  have h := holder_integral_mul_rpow_le hfp hfq
    (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx p)
    (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx q)
    htheta htheta_one
  have hpoint : ∀ᵐ x ∂μ,
      (f x ^ p) ^ theta * (f x ^ q) ^ (1 - theta) =
        f x ^ (theta * p + (1 - theta) * q) := by
    filter_upwards [hf_nonneg] with x hx
    by_cases hzero : f x = 0
    · have hexponent : 0 < theta * p + (1 - theta) * q := by
        nlinarith [mul_nonneg htheta hp.le,
          mul_nonneg (sub_nonneg.mpr htheta_one) hq.le]
      by_cases htheta_zero : theta = 0
      · simp [hzero, htheta_zero, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
      by_cases htheta_one_eq : theta = 1
      · simp [hzero, htheta_one_eq, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
      have htheta_pos : 0 < theta := lt_of_le_of_ne htheta (Ne.symm htheta_zero)
      have hone_sub_pos : 0 < 1 - theta := sub_pos.mpr
        (lt_of_le_of_ne htheta_one htheta_one_eq)
      simp [hzero, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne',
        Real.zero_rpow hexponent.ne', Real.zero_rpow htheta_pos.ne',
        Real.zero_rpow hone_sub_pos.ne']
    · have hpos : 0 < f x := lt_of_le_of_ne hx (Ne.symm hzero)
      rw [← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le,
        ← Real.rpow_add hpos]
      congr 1
      ring
  rw [integral_congr_ae hpoint] at h
  exact h

theorem integral_rpow_root_le_interpolation
    {f : α → ℝ} {p q r theta : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (htheta : 0 ≤ theta) (htheta_one : theta ≤ 1)
    (hq_eq : q = theta * p + (1 - theta) * r)
    (hfp : Integrable (fun x => f x ^ p) μ)
    (hfr : Integrable (fun x => f x ^ r) μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) :
    (∫ x, f x ^ q ∂μ) ^ (1 / q) ≤
      ((∫ x, f x ^ p ∂μ) ^ (1 / p)) ^ (theta * p / q) *
        ((∫ x, f x ^ r ∂μ) ^ (1 / r)) ^ ((1 - theta) * r / q) := by
  have hmoment := integral_rpow_le_interpolation hp hr hfp hfr hf_nonneg
    htheta htheta_one
  rw [← hq_eq] at hmoment
  have hpint : 0 ≤ ∫ x, f x ^ p ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx p)
  have hqint : 0 ≤ ∫ x, f x ^ q ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx q)
  have hrint : 0 ≤ ∫ x, f x ^ r ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx r)
  have hroot := Real.rpow_le_rpow hqint hmoment (div_nonneg zero_le_one hq.le)
  calc
    (∫ x, f x ^ q ∂μ) ^ (1 / q) ≤
        ((∫ x, f x ^ p ∂μ) ^ theta *
          (∫ x, f x ^ r ∂μ) ^ (1 - theta)) ^ (1 / q) := hroot
    _ = ((∫ x, f x ^ p ∂μ) ^ (1 / p)) ^ (theta * p / q) *
        ((∫ x, f x ^ r ∂μ) ^ (1 / r)) ^ ((1 - theta) * r / q) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hpint theta)
        (Real.rpow_nonneg hrint (1 - theta))]
      rw [← Real.rpow_mul hpint, ← Real.rpow_mul hrint]
      rw [← Real.rpow_mul hpint, ← Real.rpow_mul hrint]
      congr 1
      · field_simp [hp.ne', hq.ne']
      · field_simp [hq.ne', hr.ne']

theorem integrable_rpow_of_integrable_rpow
    [IsFiniteMeasure μ] {f : α → ℝ} {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q)
    (hf : AEMeasurable f μ) (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hfq : Integrable (fun x => f x ^ q) μ) :
    Integrable (fun x => f x ^ p) μ := by
  apply (hfq.add (integrable_const (1 : ℝ))).mono'
    (hf.pow_const p).aestronglyMeasurable
  filter_upwards [hf_nonneg] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx p)]
  by_cases hfx : f x ≤ 1
  · exact (Real.rpow_le_one hx hfx hp).trans (le_add_of_nonneg_left (Real.rpow_nonneg hx q))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hfx) hpq).trans
      (le_add_of_nonneg_right zero_le_one)

theorem integral_rpow_le_integral_rpow_mul_measure
    [IsFiniteMeasure μ] {f : α → ℝ} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hfq : Integrable (fun x => f x ^ q) μ) :
    (∫ x, f x ^ p ∂μ) ≤
      (∫ x, f x ^ q ∂μ) ^ (p / q) *
        μ.real Set.univ ^ (1 - p / q) := by
  have htheta : 0 ≤ p / q := div_nonneg hp hq.le
  have htheta_one : p / q ≤ 1 := (div_le_one hq).2 hpq
  have hone : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const _
  have h := holder_integral_mul_rpow_le
    (f := fun x => f x ^ q) (g := fun _ : α => (1 : ℝ))
    hfq hone
    (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx q)
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    htheta htheta_one
  have hpoint : ∀ᵐ x ∂μ,
      (f x ^ q) ^ (p / q) * (1 : ℝ) ^ (1 - p / q) = f x ^ p := by
    filter_upwards [hf_nonneg] with x hx
    rw [Real.one_rpow, mul_one, ← Real.rpow_mul hx]
    congr 2
    field_simp [hq.ne']
  rw [integral_congr_ae hpoint] at h
  simpa only [integral_const, smul_eq_mul, mul_one] using h

theorem integral_rpow_root_mono_of_measure_le_one
    [IsFiniteMeasure μ] {f : α → ℝ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q)
    (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hfq : Integrable (fun x => f x ^ q) μ)
    (hmass : μ.real Set.univ ≤ 1) :
    (∫ x, f x ^ p ∂μ) ^ (1 / p) ≤
      (∫ x, f x ^ q ∂μ) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hratio_le : p / q ≤ 1 := (div_le_one hq).2 hpq
  have hmass_power : μ.real Set.univ ^ (1 - p / q) ≤ 1 := by
    exact Real.rpow_le_one ENNReal.toReal_nonneg hmass
      (sub_nonneg.mpr hratio_le)
  have hq_integral : 0 ≤ ∫ x, f x ^ q ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx q)
  have hp_integral : 0 ≤ ∫ x, f x ^ p ∂μ :=
    integral_nonneg_of_ae (hf_nonneg.mono fun x hx => Real.rpow_nonneg hx p)
  have hholder := integral_rpow_le_integral_rpow_mul_measure
    hp.le hq hpq hf_nonneg hfq
  have hmoment : (∫ x, f x ^ p ∂μ) ≤
      (∫ x, f x ^ q ∂μ) ^ (p / q) := by
    calc
      (∫ x, f x ^ p ∂μ) ≤
          (∫ x, f x ^ q ∂μ) ^ (p / q) *
            μ.real Set.univ ^ (1 - p / q) := hholder
      _ ≤ (∫ x, f x ^ q ∂μ) ^ (p / q) * 1 :=
        mul_le_mul_of_nonneg_left hmass_power
          (Real.rpow_nonneg hq_integral (p / q))
      _ = (∫ x, f x ^ q ∂μ) ^ (p / q) := mul_one _
  have hroot := Real.rpow_le_rpow hp_integral hmoment
    (div_nonneg zero_le_one hp.le)
  calc
    (∫ x, f x ^ p ∂μ) ^ (1 / p) ≤
        ((∫ x, f x ^ q ∂μ) ^ (p / q)) ^ (1 / p) := hroot
    _ = (∫ x, f x ^ q ∂μ) ^ (1 / q) := by
      rw [← Real.rpow_mul hq_integral]
      congr 1
      field_simp [hp.ne', hq.ne']

private theorem critical_sobolev_rpow_factorization
    {d a : ℝ} (hd : 2 < d) :
    (a ^ 2) ^ (2 / d) *
        (|a| ^ (2 * d / (d - 2))) ^ (1 - 2 / d) =
      |a| ^ (2 + 4 / d) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have hdpos : 0 < d := by linarith
  have hd0 : d ≠ 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by linarith
  have htwo_div : 0 ≤ (2 : ℝ) / d := div_nonneg (by norm_num) hdpos.le
  have htheta : 0 ≤ 1 - (2 : ℝ) / d :=
    sub_nonneg.mpr ((div_le_one hdpos).2 (by linarith))
  have hcritical : 0 ≤ (2 : ℝ) * d / (d - 2) :=
    div_nonneg (mul_nonneg (by norm_num) hdpos.le) (by linarith)
  rw [show a ^ 2 = |a| ^ 2 by exact (sq_abs a).symm]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul ha, ← Real.rpow_mul ha]
  norm_num
  rw [← Real.rpow_add_of_nonneg ha (mul_nonneg (by norm_num) htwo_div)
    (mul_nonneg hcritical htheta)]
  congr 1
  field_simp
  ring

theorem critical_sobolev_interpolation
    {u : α → ℝ} {d : ℝ} (hd : 2 < d)
    (hu_meas : AEStronglyMeasurable u μ)
    (h2 : Integrable (fun x => u x ^ 2) μ)
    (hq : Integrable (fun x => |u x| ^ (2 * d / (d - 2))) μ) :
    ∫ x, |u x| ^ (2 + 4 / d) ∂μ ≤
      (∫ x, u x ^ 2 ∂μ) ^ (2 / d) *
        lpNorm u (ENNReal.ofReal (2 * d / (d - 2))) μ ^ 2 := by
  have hdpos : 0 < d := by linarith
  have hd2pos : 0 < d - 2 := by linarith
  have htheta : 0 ≤ (2 : ℝ) / d := div_nonneg (by norm_num) hdpos.le
  have htheta_one : (2 : ℝ) / d ≤ 1 := (div_le_one hdpos).2 (by linarith)
  have hholder := holder_integral_mul_rpow_le
    h2 hq (ae_of_all μ fun x => sq_nonneg (u x))
    (ae_of_all μ fun x => Real.rpow_nonneg (abs_nonneg _) _)
    htheta htheta_one
  have hlhs :
      (∫ x, (u x ^ 2) ^ (2 / d) *
          (|u x| ^ (2 * d / (d - 2))) ^ (1 - 2 / d) ∂μ) =
        ∫ x, |u x| ^ (2 + 4 / d) ∂μ := by
    exact integral_congr_ae
      (ae_of_all μ fun x => critical_sobolev_rpow_factorization hd)
  rw [hlhs] at hholder
  have hqpos : 0 < 2 * d / (d - 2) :=
    div_pos (mul_pos (by norm_num) hdpos) hd2pos
  have hlp := lpNorm_eq_integral_norm_rpow_toReal
    (p := ENNReal.ofReal (2 * d / (d - 2)))
    (ENNReal.ofReal_ne_zero_iff.mpr hqpos)
    ENNReal.ofReal_ne_top hu_meas
  rw [ENNReal.toReal_ofReal hqpos.le] at hlp
  have habs : (fun x => ‖u x‖ ^ (2 * d / (d - 2))) =
      (fun x => |u x| ^ (2 * d / (d - 2))) := by
    funext x
    rw [Real.norm_eq_abs]
  rw [habs] at hlp
  have hA : 0 ≤ ∫ x, |u x| ^ (2 * d / (d - 2)) ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have hnorm : lpNorm u (ENNReal.ofReal (2 * d / (d - 2))) μ ^ 2 =
      (∫ x, |u x| ^ (2 * d / (d - 2)) ∂μ) ^ (1 - 2 / d) := by
    rw [hlp]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hA]
    congr 1
    norm_num
    field_simp
  rw [← hnorm] at hholder
  exact hholder

end DifferentialGeometry.Integral

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Holder/Weighted.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/L2/Tensor/FiniteProductHolder.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

noncomputable section

open Manifold MeasureTheory Set Filter Bundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Integral
section ScalarHolder

variable {α ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}

private theorem holder_integral_prod_rpow_le_prod_integral_rpow_local
    (t : Finset ι) (f : ι → α → ℝ) (θ : ι → ℝ)
    (hf_int : ∀ i ∈ t, MeasureTheory.Integrable (f i) μ)
    (hf_nn : ∀ i ∈ t, 0 ≤ᵐ[μ] f i)
    (hθ : ∀ i ∈ t, 0 ≤ θ i) (hθ1 : ∑ i ∈ t, θ i = 1) :
    ∫ x, ∏ i ∈ t, f i x ^ θ i ∂μ ≤ ∏ i ∈ t, (∫ x, f i x ∂μ) ^ θ i := by
  classical
  have hae : ∀ᵐ x ∂μ, ∀ i ∈ t, 0 ≤ f i x :=
    (Filter.eventually_all_finset t).mpr fun i hi => hf_nn i hi
  have hmeas : ∀ i ∈ t, AEMeasurable (f i) μ := fun i hi => (hf_int i hi).aemeasurable
  have hF_meas : AEMeasurable (fun x => ∏ i ∈ t, f i x ^ θ i) μ :=
    Finset.aemeasurable_fun_prod t fun i hi => (hmeas i hi).pow_const (θ i)
  have hF_nn : 0 ≤ᵐ[μ] fun x => ∏ i ∈ t, f i x ^ θ i := by
    filter_upwards [hae] with x hx
    exact Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hx i hi) (θ i)
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hF_nn hF_meas.aestronglyMeasurable]
  have hoR : ∀ i ∈ t, AEMeasurable (fun x => ENNReal.ofReal (f i x)) μ :=
    fun i hi => ENNReal.measurable_ofReal.comp_aemeasurable (hmeas i hi)
  have hlin := ENNReal.lintegral_prod_norm_pow_le t hoR hθ1 hθ
  have hcongr : (∫⁻ x, ENNReal.ofReal (∏ i ∈ t, f i x ^ θ i) ∂μ) =
      ∫⁻ x, ∏ i ∈ t, ENNReal.ofReal (f i x) ^ θ i ∂μ := by
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [ENNReal.ofReal_prod_of_nonneg fun i hi => Real.rpow_nonneg (hx i hi) (θ i)]
    exact Finset.prod_congr rfl fun i hi =>
      (ENNReal.ofReal_rpow_of_nonneg (hx i hi) (hθ i hi)).symm
  have hfin : ∀ i ∈ t, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ≠ ⊤ :=
    fun i hi => (hf_int i hi).lintegral_lt_top.ne
  have hRfin : (∏ i ∈ t, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ^ θ i) ≠ ⊤ :=
    (ENNReal.prod_lt_top fun i hi =>
      ENNReal.rpow_lt_top_of_nonneg (hθ i hi) (hfin i hi)).ne
  calc (∫⁻ x, ENNReal.ofReal (∏ i ∈ t, f i x ^ θ i) ∂μ).toReal
      ≤ (∏ i ∈ t, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ^ θ i).toReal := by
        refine ENNReal.toReal_mono hRfin ?_
        rw [hcongr]
        exact hlin
    _ = ∏ i ∈ t, (∫ x, f i x ∂μ) ^ θ i := by
        rw [ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [← ENNReal.toReal_rpow,
          MeasureTheory.integral_eq_lintegral_of_nonneg_ae (hf_nn i hi)
            (hf_int i hi).aestronglyMeasurable]

theorem lyapunov_pow_le (F : α → ℝ) (hF_nn : ∀ᵐ x ∂μ, 0 ≤ F x)
    {a b c lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hc : c = lam * a + (1 - lam) * b)
    (hFa : MeasureTheory.Integrable (fun x => F x ^ a) μ)
    (hFb : MeasureTheory.Integrable (fun x => F x ^ b) μ) :
    ∫ x, F x ^ c ∂μ ≤
      (∫ x, F x ^ a ∂μ) ^ lam * (∫ x, F x ^ b ∂μ) ^ (1 - lam) := by
  classical
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hlam0 with h | h
    · rw [hc, ← h]; simpa using hb
    · rcases eq_or_lt_of_le hlam1 with h' | h'
      · rw [hc, h']; simpa using ha
      · have h1 : 0 < lam * a := mul_pos h ha
        have h2 : 0 < (1 - lam) * b := mul_pos (by linarith) hb
        rw [hc]; linarith
  set f : Fin 2 → α → ℝ := ![fun x => F x ^ a, fun x => F x ^ b] with hf
  set θ : Fin 2 → ℝ := ![lam, 1 - lam] with hθ
  have hθ1 : ∑ i ∈ (Finset.univ : Finset (Fin 2)), θ i = 1 := by
    rw [Fin.sum_univ_two, hθ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hθ_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ θ i := by
    intro i _
    fin_cases i
    · simpa [hθ] using hlam0
    · simpa [hθ] using (by linarith : (0 : ℝ) ≤ 1 - lam)
  have hf_int : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      MeasureTheory.Integrable (f i) μ := by
    intro i _
    fin_cases i
    · simpa [hf] using hFa
    · simpa [hf] using hFb
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (0 : α → ℝ) ≤ᵐ[μ] f i := by
    intro i _
    fin_cases i
    · filter_upwards [hF_nn] with x hx
      simpa [hf] using Real.rpow_nonneg hx a
    · filter_upwards [hF_nn] with x hx
      simpa [hf] using Real.rpow_nonneg hx b
  have key := holder_integral_prod_rpow_le_prod_integral_rpow
    (Finset.univ : Finset (Fin 2)) f θ hf_int hf_nn hθ_nn hθ1
  have hpt : ∀ᵐ x ∂μ,
      F x ^ c = ∏ i ∈ (Finset.univ : Finset (Fin 2)), f i x ^ θ i := by
    filter_upwards [hF_nn] with x hx
    rw [Fin.prod_univ_two, hf, hθ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.rpow_mul hx, ← Real.rpow_mul hx,
      ← Real.rpow_add' hx (by
        rw [show a * lam + b * (1 - lam) = c by rw [hc]; ring]
        exact ne_of_gt hc_pos), hc]
    ring_nf
  rw [MeasureTheory.integral_congr_ae hpt]
  refine key.trans (le_of_eq ?_)
  rw [Fin.prod_univ_two, hf, hθ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

end ScalarHolder

namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem holder_integral_prod_riemannianFiberNormSq_le
    (g : SmoothRiemannianMetric I M) {ι : Type*} (t : Finset ι)
    (r s : ι → ℕ) (S : ∀ m, SmoothCcTensor g (r m) (s m)) (θ : ι → ℝ)
    (hθ : ∀ m ∈ t, 0 < θ m) (hθ1 : ∑ m ∈ t, θ m = 1) :
    (∫ x, ∏ m ∈ t,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      ∏ m ∈ t,
        (∫ x, riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
            ^ (1 / θ m)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ θ m := by
  classical
  set μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hcont : ∀ m : ι, Continuous (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) := by
    intro m
    have hc := Integral.L2.SmoothCcTensor.continuous_inner_self (I := I) (M := M) (S m)
    refine hc.congr fun x => ?_
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g (r m) (s m) x
        ((S m).toSection x),
      ← Integral.L2.SmoothCcTensor.toFun_apply (I := I) (M := M) (S m) x]
  have hnn : ∀ (m : ι) (x : M), 0 ≤
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) :=
    fun m x => riemannianFiberNormSq_nonneg (I := I) (M := M) g (r m) (s m) x _
  have hF_cont : ∀ m ∈ t, Continuous (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
        ^ (1 / θ m)) :=
    fun m hm => (hcont m).rpow_const fun _ => Or.inr (one_div_nonneg.mpr (hθ m hm).le)
  have hF_int : ∀ m ∈ t, MeasureTheory.Integrable (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
        ^ (1 / θ m)) μ :=
    fun m hm => ((hF_cont m hm).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (p := 1)).integrable le_rfl
  have hF_nn : ∀ m ∈ t, (0 : M → ℝ) ≤ᵐ[μ] fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
        ^ (1 / θ m) :=
    fun m _ => Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hnn m x) _
  have hpt : ∀ x : M, (∏ m ∈ t,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) =
      ∏ m ∈ t,
        (riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
          ^ (1 / θ m)) ^ θ m := by
    intro x
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [← Real.rpow_mul (hnn m x), one_div_mul_cancel (hθ m hm).ne', Real.rpow_one]
  calc (∫ x, ∏ m ∈ t,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ∂μ)
      = ∫ x, ∏ m ∈ t,
          (riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
            ^ (1 / θ m)) ^ θ m ∂μ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ ≤ ∏ m ∈ t,
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
              ^ (1 / θ m) ∂μ) ^ θ m :=
        holder_integral_prod_rpow_le_prod_integral_rpow t
          (fun m x =>
            riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
              ^ (1 / θ m))
          θ hF_int hF_nn (fun m hm => (hθ m hm).le) hθ1

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem holder_integral_prod_riemannianFiberNormSq_le_of_sup_bound
    (g : SmoothRiemannianMetric I M) {ι : Type*} [DecidableEq ι]
    (t t₀ : Finset ι) (ht₀ : t₀ ⊆ t)
    (r s : ι → ℕ) (S : ∀ m, SmoothCcTensor g (r m) (s m))
    (Λ : ι → ℝ) (hΛ_nn : ∀ m ∈ t₀, 0 ≤ Λ m)
    (hΛ : ∀ m ∈ t₀, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ≤ Λ m)
    (θ : ι → ℝ) (hθ : ∀ m ∈ t \ t₀, 0 < θ m) (hθ1 : ∑ m ∈ t \ t₀, θ m = 1) :
    (∫ x, ∏ m ∈ t,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      (∏ m ∈ t₀, Λ m) *
        ∏ m ∈ t \ t₀,
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
              ^ (1 / θ m)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ θ m := by
  classical
  set μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hcont : ∀ m : ι, Continuous (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) := by
    intro m
    have hc := Integral.L2.SmoothCcTensor.continuous_inner_self (I := I) (M := M) (S m)
    refine hc.congr fun x => ?_
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g (r m) (s m) x
        ((S m).toSection x),
      ← Integral.L2.SmoothCcTensor.toFun_apply (I := I) (M := M) (S m) x]
  have hnn : ∀ (m : ι) (x : M), 0 ≤
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) :=
    fun m x => riemannianFiberNormSq_nonneg (I := I) (M := M) g (r m) (s m) x _
  have hmaj_cont : Continuous (fun x : M => (∏ m ∈ t₀, Λ m) * ∏ m ∈ t \ t₀,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) :=
    continuous_const.mul (continuous_finsetProd _ fun m _ => hcont m)
  have hmaj_int : MeasureTheory.Integrable (fun x : M => (∏ m ∈ t₀, Λ m) * ∏ m ∈ t \ t₀,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) μ :=
    (hmaj_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (p := 1)).integrable le_rfl
  have hptw : ∀ x : M, (∏ m ∈ t,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) ≤
      (∏ m ∈ t₀, Λ m) * ∏ m ∈ t \ t₀,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) := by
    intro x
    rw [← Finset.prod_sdiff ht₀ (f := fun m =>
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)),
      mul_comm (∏ m ∈ t₀, Λ m)]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun m _ => hnn m x)
    exact Finset.prod_le_prod₀ (fun m _ => hnn m x) fun m hm => hΛ m hm x
  have h1 : (∫ x, ∏ m ∈ t,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ∂μ) ≤
      ∫ x, (∏ m ∈ t₀, Λ m) * ∏ m ∈ t \ t₀,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ∂μ :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun m _ => hnn m x)
      hmaj_int (Filter.Eventually.of_forall hptw)
  refine h1.trans ?_
  rw [MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (holder_integral_prod_riemannianFiberNormSq_le (I := I) (M := M) g (t \ t₀) r s S θ hθ hθ1)
    (Finset.prod_nonneg hΛ_nn)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem holder_integral_prod_riemannianFiberNormSq_natWeight_le_of_sup_bound
    (g : SmoothRiemannianMetric I M) {ι : Type*} (t : Finset ι)
    (r s : ι → ℕ) (S : ∀ m, SmoothCcTensor g (r m) (s m))
    (e : ι → ℕ) (k : ℕ) (hk : 0 < k) (he : ∑ m ∈ t, e m = k)
    (Λ : ι → ℝ) (hΛ_nn : ∀ m ∈ t, e m = 0 → 0 ≤ Λ m)
    (hΛ : ∀ m ∈ t, e m = 0 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ≤ Λ m) :
    (∫ x, ∏ m ∈ t,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      (∏ m ∈ t.filter (fun m => e m = 0), Λ m) *
        ∏ m ∈ t.filter (fun m => 0 < e m),
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
              ^ ((k : ℝ) / (e m : ℝ))
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ ((e m : ℝ) / (k : ℝ)) := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set t₀ : Finset ι := t.filter (fun m => e m = 0) with ht₀_def
  have ht₀ : t₀ ⊆ t := Finset.filter_subset _ t
  have hsdiff : t \ t₀ = t.filter (fun m => 0 < e m) := by
    rw [ht₀_def, ← Finset.filter_not]
    exact Finset.filter_congr fun m _ => by simp [Nat.pos_iff_ne_zero]
  have hθ : ∀ m ∈ t \ t₀, 0 < (e m : ℝ) / (k : ℝ) := by
    intro m hm
    rw [hsdiff, Finset.mem_filter] at hm
    exact div_pos (Nat.cast_pos.mpr hm.2) hkR
  have hθ1 : ∑ m ∈ t \ t₀, (e m : ℝ) / (k : ℝ) = 1 := by
    rw [← Finset.sum_div]
    have hsum : ∑ m ∈ t \ t₀, (e m : ℝ) = ∑ m ∈ t, (e m : ℝ) := by
      refine Finset.sum_subset (Finset.sdiff_subset) fun m hm hnot => ?_
      have : m ∈ t₀ := by
        by_contra h0
        exact hnot (Finset.mem_sdiff.mpr ⟨hm, h0⟩)
      rw [ht₀_def, Finset.mem_filter] at this
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) this.2
    rw [hsum, ← Nat.cast_sum, he, div_self hkR.ne']
  have hΛ_nn' : ∀ m ∈ t₀, 0 ≤ Λ m := by
    intro m hm
    rw [ht₀_def, Finset.mem_filter] at hm
    exact hΛ_nn m hm.1 hm.2
  have hΛ' : ∀ m ∈ t₀, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ≤ Λ m := by
    intro m hm
    rw [ht₀_def, Finset.mem_filter] at hm
    exact hΛ m hm.1 hm.2
  have hmain := holder_integral_prod_riemannianFiberNormSq_le_of_sup_bound (I := I) (M := M)
    g t t₀ ht₀ r s S Λ hΛ_nn' hΛ' (fun m => (e m : ℝ) / (k : ℝ)) hθ hθ1
  refine hmain.trans (le_of_eq ?_)
  rw [hsdiff]
  refine congrArg _ (Finset.prod_congr rfl fun m hm => ?_)
  rw [one_div_div]

end Connection

namespace L2

alias holder_integral_prod_riemannianFiberNormSq_le :=
  Connection.holder_integral_prod_riemannianFiberNormSq_le
alias holder_integral_prod_riemannianFiberNormSq_le_of_sup_bound :=
  Connection.holder_integral_prod_riemannianFiberNormSq_le_of_sup_bound
alias holder_integral_prod_riemannianFiberNormSq_natWeight_le_of_sup_bound :=
  Connection.holder_integral_prod_riemannianFiberNormSq_natWeight_le_of_sup_bound

end L2
end Integral
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/L2/Tensor/FiniteProductHolder.lean ======
