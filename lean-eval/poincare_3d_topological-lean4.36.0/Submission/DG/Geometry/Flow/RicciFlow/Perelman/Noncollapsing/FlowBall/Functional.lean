-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/EntropyMix.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/PositiveApproximation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/FlowBall/Functional.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Estimate
import Submission.DG.Analysis.Integration.L2.Basic
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Cutoff.Functional
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Scale.Collapse
import Submission.DG.Geometry.Comparison.Volume.SmallBall

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/EntropyMix.lean ======
section


namespace DifferentialGeometry.Analysis.Integration

theorem negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_add, Real.negMulLog_zero, zero_add]
    exact le_rfl
  rcases hb.eq_or_lt with rfl | hb
  · simp only [add_zero, Real.negMulLog_zero, add_zero]
    exact le_rfl
  have hla : Real.log a ≤ Real.log (a + b) :=
    Real.log_le_log ha (le_add_of_nonneg_right hb.le)
  have hlb : Real.log b ≤ Real.log (a + b) :=
    Real.log_le_log hb (le_add_of_nonneg_left ha.le)
  have hama : a * Real.log a ≤ a * Real.log (a + b) :=
    mul_le_mul_of_nonneg_left hla ha.le
  have hbmb : b * Real.log b ≤ b * Real.log (a + b) :=
    mul_le_mul_of_nonneg_left hlb hb.le
  rw [Real.negMulLog, Real.negMulLog, Real.negMulLog]
  nlinarith

end DifferentialGeometry.Analysis.Integration
end
-- ====== end DifferentialGeometry/Analysis/Integration/EntropyMix.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/PositiveApproximation.lean ======
section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

private theorem grad_sqrt_mix
    (g : SmoothRiemannianMetric I M) {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (x : M) :
    gradientFun (I := I) g
        (fun y : M => Real.sqrt (a * v y ^ 2 + b)) x =
      (a * v x / Real.sqrt (a * v x ^ 2 + b)) •
        gradientFun (I := I) g v x := by
  let q : M → ℝ := fun y => a * v y ^ 2 + b
  let w : M → ℝ := fun y => Real.sqrt (q y)
  have hqpos (y : M) : 0 < q y := by
    dsimp only [q]
    exact lt_of_lt_of_le hb (le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg _)))
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q := by
    dsimp only [q]
    have ha_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => a) :=
      contMDiff_const
    have hb_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => b) :=
      contMDiff_const
    exact ((ha_smooth.mul (hv.mul hv)).add hb_smooth).congr fun y => by
      change a * v y ^ 2 + b = a * (v y * v y) + b
      rw [pow_two]
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w := by
    intro y
    have hsqrt : ContDiffAt ℝ ∞ Real.sqrt (q y) :=
      Real.contDiffAt_sqrt (hqpos y).ne'
    exact hsqrt.contMDiffAt.comp y (hq y)
  have hwpos (y : M) : 0 < w y := Real.sqrt_pos.2 (hqpos y)
  have hsq : (fun y : M => w y * w y) = q := by
    funext y
    exact Real.mul_self_sqrt (hqpos y).le
  have hgradq : gradientFun (I := I) g q x =
      (2 * a * v x) • gradientFun (I := I) g v x := by
    have hvd : MDifferentiableAt I 𝓘(ℝ, ℝ) v x :=
      hv.mdifferentiableAt (by norm_num)
    have hvsq : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y : M => v y * v y) x :=
      hvd.mul hvd
    have hscale := gradientFun_const_smul (I := I) g a hvsq
    have hadd :
        gradientFun (I := I) g
            (fun y : M => (a • (fun z : M => v z * v z)) y + b) x =
          gradientFun (I := I) g (a • (fun y : M => v y * v y)) x +
            gradientFun (I := I) g (fun _ : M => b) x :=
      gradientFun_add (I := I) g (hvsq.const_smul a)
        (mdifferentiableAt_const (c := b))
    rw [gradientFun_const] at hadd
    simp only [add_zero] at hadd
    rw [show q = fun y : M => a * (v y * v y) + b by
      funext y
      simp only [q, pow_two]]
    rw [show (fun y : M => a * (v y * v y) + b) =
        fun y : M => (a • (fun z : M => v z * v z)) y + b by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]]
    rw [hadd, hscale, gradientFun_mul_self (I := I) g hvd]
    simp only [smul_smul]
    congr 1
    ring
  have hcancel :
      (2 * w x) • gradientFun (I := I) g w x =
        (2 * a * v x) • gradientFun (I := I) g v x := by
    calc
      (2 * w x) • gradientFun (I := I) g w x =
          gradientFun (I := I) g (fun y : M => w y * w y) x :=
        (gradientFun_mul_self (I := I) g
          (hw.mdifferentiableAt (by norm_num))).symm
      _ = gradientFun (I := I) g q x := by rw [hsq]
      _ = (2 * a * v x) • gradientFun (I := I) g v x := hgradq
  change gradientFun (I := I) g w x =
    (a * v x / w x) • gradientFun (I := I) g v x
  apply smul_right_injective (TangentSpace I x)
    (show (2 * w x : ℝ) ≠ 0 from
      mul_ne_zero (by norm_num) (hwpos x).ne')
  calc
    (2 * w x) • gradientFun (I := I) g w x =
        (2 * a * v x) • gradientFun (I := I) g v x := hcancel
    _ = (2 * w x) •
        ((a * v x / w x) • gradientFun (I := I) g v x) := by
      rw [smul_smul]
      congr 1
      field_simp [(hwpos x).ne']

private theorem energy_mix_le
    (g : SmoothRiemannianMetric I M) {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) {a b : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 < b) (x : M) :
    g.inner x
        (gradientFun (I := I) g
          (fun y : M => Real.sqrt (a * v y ^ 2 + b)) x)
        (gradientFun (I := I) g
          (fun y : M => Real.sqrt (a * v y ^ 2 + b)) x) ≤
      g.inner x (gradientFun (I := I) g v x)
        (gradientFun (I := I) g v x) := by
  let w : ℝ := Real.sqrt (a * v x ^ 2 + b)
  have hwpos : 0 < w := Real.sqrt_pos.2 <|
    lt_of_lt_of_le hb (le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg _)))
  have hw_sq : w ^ 2 = a * v x ^ 2 + b := by
    exact Real.sq_sqrt <|
      (lt_of_lt_of_le hb
        (le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg _)))).le
  have hcoef : (a * v x / w) ^ 2 ≤ a := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hwpos)).2
    nlinarith [mul_nonneg ha hb.le]
  rw [grad_sqrt_mix (I := I) g hv ha hb x]
  rw [(g.inner x).map_smul, smul_apply,
    smul_eq_mul,
    (g.inner x (gradientFun (I := I) g v x)).map_smul, smul_eq_mul]
  rw [← mul_assoc, ← pow_two]
  exact mul_le_of_le_one_left
    (metric_inner_self_nonneg (I := I) (M := M) g x _) <|
      hcoef.trans ha1

variable [T2Space M] [CompactSpace M]
variable [Nonempty M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_pos_wform
    (g : SmoothRiemannianMetric I M) {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v)
    (hmass : (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1)
    (hvgradi : Integrable (fun x => g.inner x
      (gradientFun (I := I) g v x) (gradientFun (I := I) g v x))
      (riemannianVolumeMeasure I M g))
    {R : M → ℝ} (hR : Continuous R) {tau C δ : ℝ}
    (htau : 0 ≤ tau) (hδ : 0 < δ) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ w ∧
      (∀ x : M, 0 < w x) ∧
      (∫ x, w x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 ∧
      (∫ x, 4 * tau * g.inner x
            (gradientFun (I := I) g w x) (gradientFun (I := I) g w x) +
          tau * R x * w x ^ 2 - w x ^ 2 * Real.log (w x ^ 2) + C * w x ^ 2
        ∂(riemannianVolumeMeasure I M g)) ≤
        (∫ x, 4 * tau * g.inner x
              (gradientFun (I := I) g v x) (gradientFun (I := I) g v x) +
            tau * R x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2
          ∂(riemannianVolumeMeasure I M g)) + δ := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let : μ.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hμpos : 0 < μ Set.univ :=
    isOpen_univ.measure_pos μ Set.univ_nonempty
  let : NeZero μ := ⟨by
    intro hμ
    have hz : μ Set.univ = 0 := by
      rw [hμ, Measure.coe_zero, Pi.zero_apply]
    exact (ne_of_gt hμpos) hz⟩
  let V : ℝ := μ.real Set.univ
  have hVpos : 0 < V := by
    simpa only [V] using (measureReal_univ_pos (μ := μ))
  let p : M → ℝ := fun x => v x ^ 2
  let energy : M → ℝ := fun x => g.inner x
    (gradientFun (I := I) g v x) (gradientFun (I := I) g v x)
  let S : ℝ := ∫ x, R x * p x ∂μ
  let H₀ : ℝ := ∫ x, Real.negMulLog (p x) ∂μ
  let R₀ : ℝ := ∫ x, R x ∂μ
  have hpcont : Continuous p := by
    exact (hv.mul hv).continuous.congr fun x => by
      change v x * v x = v x ^ 2
      rw [pow_two]
  have hpint : Integrable p μ :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g hpcont
  have hRpint : Integrable (fun x => R x * p x) μ :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g (hR.mul hpcont)
  have hRent : Integrable R μ :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g hR
  have hHcont : Continuous (fun x => Real.negMulLog (p x)) :=
    Real.continuous_negMulLog.comp hpcont
  have hHint : Integrable (fun x => Real.negMulLog (p x)) μ :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g hHcont
  let err : ℝ → ℝ := fun e =>
    tau * e * |R₀ / V - S| + Real.negMulLog (1 - e) +
      V * Real.negMulLog (e / V) + e * |H₀|
  have herrcont : Continuous err := by
    dsimp only [err]
    fun_prop
  have herr0 : err 0 = 0 := by
    simp only [err, mul_zero, zero_mul, sub_zero, Real.negMulLog_one,
      Real.negMulLog_zero, add_zero, zero_div]
  let eSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heSeq : Tendsto eSeq atTop (𝓝 0) := by
    simpa only [eSeq] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have herrt : Tendsto (fun n => err (eSeq n)) atTop (𝓝 0) := by
    rw [← herr0]
    exact herrcont.continuousAt.tendsto.comp heSeq
  have hevent : ∀ᶠ n in atTop, err (eSeq n) < δ :=
    herrt.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, hn1, hnerr⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and hevent).exists
  let e : ℝ := eSeq n
  have hepos : 0 < e := by
    dsimp only [e, eSeq]
    positivity
  have helt : e < 1 := by
    dsimp only [e, eSeq]
    apply (div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    exact_mod_cast Nat.lt_succ_of_le hn1
  let a : ℝ := 1 - e
  let b : ℝ := e / V
  have ha : 0 ≤ a := sub_nonneg.2 helt.le
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith
  have hb : 0 < b := div_pos hepos hVpos
  let q : M → ℝ := fun x => a * v x ^ 2 + b
  let w : M → ℝ := fun x => Real.sqrt (q x)
  have hqpos (x : M) : 0 < q x := by
    dsimp only [q]
    exact lt_of_lt_of_le hb (le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg _)))
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q := by
    dsimp only [q]
    have ha_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => a) := contMDiff_const
    have hb_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => b) := contMDiff_const
    exact ((ha_smooth.mul (hv.mul hv)).add hb_smooth).congr fun x => by
      change a * v x ^ 2 + b = a * (v x * v x) + b
      rw [pow_two]
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w := by
    intro x
    exact (Real.contDiffAt_sqrt (hqpos x).ne').contMDiffAt.comp x (hq x)
  have hwpos (x : M) : 0 < w x := Real.sqrt_pos.2 (hqpos x)
  have hw_sq (x : M) : w x ^ 2 = q x := by
    exact Real.sq_sqrt (hqpos x).le
  have hmassw : (∫ x, w x ^ 2 ∂μ) = 1 := by
    calc
      (∫ x, w x ^ 2 ∂μ) = ∫ x, q x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact hw_sq x
      _ = ∫ x, a * p x + b ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rfl
      _ = a * (∫ x, p x ∂μ) + ∫ _ : M, b ∂μ := by
        rw [integral_add (hpint.const_mul a) (integrable_const b), integral_const_mul]
      _ = 1 := by
        rw [show (∫ x, p x ∂μ) = 1 by simpa only [p, μ] using hmass,
          integral_const]
        simp only [smul_eq_mul]
        dsimp only [a, b]
        field_simp [hVpos.ne']
        ring
  have hqmass : (∫ x, q x ∂μ) = 1 := by
    calc
      (∫ x, q x ∂μ) = ∫ x, w x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact (hw_sq x).symm
      _ = 1 := hmassw
  let energyW : M → ℝ := fun x => g.inner x
    (gradientFun (I := I) g w x) (gradientFun (I := I) g w x)
  let coef : M → ℝ := fun x => (a * v x / w x) ^ 2
  have hcoefcont : Continuous coef := by
    dsimp only [coef]
    exact ((continuous_const.mul hv.continuous).div hw.continuous
      (fun x => (hwpos x).ne')).pow 2
  have henergy_eq (x : M) : energyW x = coef x * energy x := by
    have hgrad := grad_sqrt_mix (I := I) g hv ha hb x
    change gradientFun (I := I) g w x =
      (a * v x / w x) • gradientFun (I := I) g v x at hgrad
    dsimp only [energyW, coef, energy]
    rw [hgrad, (g.inner x).map_smul, smul_apply,
      smul_eq_mul, (g.inner x (gradientFun (I := I) g v x)).map_smul,
      smul_eq_mul]
    ring
  have henergyW_aesm : AEStronglyMeasurable energyW μ :=
    (hcoefcont.aestronglyMeasurable.mul hvgradi.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun x => (henergy_eq x).symm)
  have henergyW_nonneg : ∀ᵐ x ∂μ, 0 ≤ energyW x :=
    Filter.Eventually.of_forall fun x =>
      metric_inner_self_nonneg (I := I) (M := M) g x _
  have henergyW_le : ∀ᵐ x ∂μ, energyW x ≤ energy x :=
    Filter.Eventually.of_forall fun x =>
      energy_mix_le (I := I) g hv ha ha1 hb x
  have henergyWint : Integrable energyW μ :=
    Integrable.mono_nonneg hvgradi henergyW_aesm henergyW_nonneg henergyW_le
  have henergy_int_le : (∫ x, energyW x ∂μ) ≤ ∫ x, energy x ∂μ :=
    integral_mono henergyWint hvgradi (fun x => energy_mix_le (I := I) g hv ha ha1 hb x)
  have hqcont : Continuous q := hq.continuous
  have hqint : Integrable q μ :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g hqcont
  have hRqint : Integrable (fun x => R x * q x) μ :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g (hR.mul hqcont)
  have hHqint : Integrable (fun x => Real.negMulLog (q x)) μ :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g
      (Real.continuous_negMulLog.comp hqcont)
  have hscalar : (∫ x, R x * q x ∂μ) = a * S + b * R₀ := by
    calc
      (∫ x, R x * q x ∂μ) = ∫ x, a * (R x * p x) + b * R x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp only [q, p]
        ring
      _ = a * (∫ x, R x * p x ∂μ) + b * (∫ x, R x ∂μ) := by
        rw [integral_add (hRpint.const_mul a) (hRent.const_mul b),
          integral_const_mul, integral_const_mul]
      _ = a * S + b * R₀ := by rfl
  have hent_point (x : M) :
      Real.negMulLog (q x) ≤
        p x * Real.negMulLog a + a * Real.negMulLog (p x) +
          Real.negMulLog b := by
    calc
      Real.negMulLog (q x) = Real.negMulLog (a * p x + b) := by rfl
      _ ≤ Real.negMulLog (a * p x) + Real.negMulLog b :=
        negMulLog_add_le (mul_nonneg ha (sq_nonneg _)) hb.le
      _ = p x * Real.negMulLog a + a * Real.negMulLog (p x) +
          Real.negMulLog b := by
        rw [Real.negMulLog_mul]
  have hent_rhs_int : Integrable (fun x =>
      p x * Real.negMulLog a + a * Real.negMulLog (p x) +
        Real.negMulLog b) μ :=
    ((hpint.mul_const _).add (hHint.const_mul a)).add (integrable_const _)
  have hentropy : (∫ x, Real.negMulLog (q x) ∂μ) ≤
      a * H₀ + Real.negMulLog a + V * Real.negMulLog b := by
    calc
      (∫ x, Real.negMulLog (q x) ∂μ) ≤
          ∫ x, p x * Real.negMulLog a + a * Real.negMulLog (p x) +
            Real.negMulLog b ∂μ :=
        integral_mono hHqint hent_rhs_int hent_point
      _ = a * H₀ + Real.negMulLog a + V * Real.negMulLog b := by
        calc
          (∫ x, p x * Real.negMulLog a + a * Real.negMulLog (p x) +
              Real.negMulLog b ∂μ) =
              (∫ x, p x * Real.negMulLog a +
                a * Real.negMulLog (p x) ∂μ) +
                ∫ _ : M, Real.negMulLog b ∂μ := by
            simpa only [Pi.add_apply] using
              integral_add ((hpint.mul_const _).add (hHint.const_mul a))
                (integrable_const (Real.negMulLog b))
          _ = ((∫ x, p x * Real.negMulLog a ∂μ) +
                ∫ x, a * Real.negMulLog (p x) ∂μ) +
                ∫ _ : M, Real.negMulLog b ∂μ := by
            rw [show (∫ x, p x * Real.negMulLog a +
                a * Real.negMulLog (p x) ∂μ) =
                (∫ x, p x * Real.negMulLog a ∂μ) +
                  ∫ x, a * Real.negMulLog (p x) ∂μ by
              simpa only [Pi.add_apply] using
                integral_add (hpint.mul_const _) (hHint.const_mul a)]
          _ = a * H₀ + Real.negMulLog a + V * Real.negMulLog b := by
            rw [integral_mul_const, integral_const_mul, integral_const]
            simp only [smul_eq_mul]
            rw [show (∫ x, p x ∂μ) = 1 by simpa only [p, μ] using hmass]
            dsimp only [H₀, V]
            ring
  have hdir : 4 * tau * (∫ x, energyW x ∂μ) ≤
      4 * tau * (∫ x, energy x ∂μ) :=
    mul_le_mul_of_nonneg_left henergy_int_le (mul_nonneg (by norm_num) htau)
  have hA : e * (R₀ / V - S) ≤ e * |R₀ / V - S| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hepos.le
  have hscerr : tau * (a * S + b * R₀) ≤
      tau * S + tau * e * |R₀ / V - S| := by
    have hcore : a * S + b * R₀ = S + e * (R₀ / V - S) := by
      dsimp only [a, b]
      field_simp [hVpos.ne']
      ring
    rw [hcore]
    nlinarith [mul_le_mul_of_nonneg_left hA htau]
  have hHabs : -e * H₀ ≤ e * |H₀| := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs H₀) hepos.le]
  have hHcond : a * H₀ + Real.negMulLog a + V * Real.negMulLog b ≤
      H₀ + Real.negMulLog a + V * Real.negMulLog b + e * |H₀| := by
    dsimp only [a]
    nlinarith
  have hFw :
      (∫ x, 4 * tau * energyW x + tau * R x * w x ^ 2 -
          w x ^ 2 * Real.log (w x ^ 2) + C * w x ^ 2 ∂μ) =
        4 * tau * (∫ x, energyW x ∂μ) +
          tau * (∫ x, R x * q x ∂μ) +
          (∫ x, Real.negMulLog (q x) ∂μ) + C := by
    have hdirint : Integrable (fun x => (4 * tau) * energyW x) μ :=
      henergyWint.const_mul (4 * tau)
    have hscint : Integrable (fun x => tau * (R x * q x)) μ :=
      hRqint.const_mul tau
    have hnormint : Integrable (fun x => C * q x) μ :=
      hqint.const_mul C
    calc
      (∫ x, 4 * tau * energyW x + tau * R x * w x ^ 2 -
          w x ^ 2 * Real.log (w x ^ 2) + C * w x ^ 2 ∂μ) =
          ∫ x, (4 * tau) * energyW x + tau * (R x * q x) +
            Real.negMulLog (q x) + C * q x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hw_sq x]
        simp only [Real.negMulLog]
        ring
      _ = 4 * tau * (∫ x, energyW x ∂μ) +
          tau * (∫ x, R x * q x ∂μ) +
          (∫ x, Real.negMulLog (q x) ∂μ) + C := by
        calc
          (∫ x, (4 * tau) * energyW x + tau * (R x * q x) +
              Real.negMulLog (q x) + C * q x ∂μ) =
              (∫ x, (4 * tau) * energyW x + tau * (R x * q x) +
                Real.negMulLog (q x) ∂μ) + ∫ x, C * q x ∂μ := by
            simpa only [Pi.add_apply] using
              integral_add ((hdirint.add hscint).add hHqint) hnormint
          _ = ((∫ x, (4 * tau) * energyW x + tau * (R x * q x) ∂μ) +
                ∫ x, Real.negMulLog (q x) ∂μ) + ∫ x, C * q x ∂μ := by
            rw [show (∫ x, (4 * tau) * energyW x + tau * (R x * q x) +
                Real.negMulLog (q x) ∂μ) =
                (∫ x, (4 * tau) * energyW x + tau * (R x * q x) ∂μ) +
                  ∫ x, Real.negMulLog (q x) ∂μ by
              simpa only [Pi.add_apply] using
                integral_add (hdirint.add hscint) hHqint]
          _ = (((∫ x, (4 * tau) * energyW x ∂μ) +
                ∫ x, tau * (R x * q x) ∂μ) +
                ∫ x, Real.negMulLog (q x) ∂μ) + ∫ x, C * q x ∂μ := by
            rw [show (∫ x, (4 * tau) * energyW x + tau * (R x * q x) ∂μ) =
                (∫ x, (4 * tau) * energyW x ∂μ) +
                  ∫ x, tau * (R x * q x) ∂μ by
              simpa only [Pi.add_apply] using integral_add hdirint hscint]
          _ = 4 * tau * (∫ x, energyW x ∂μ) +
              tau * (∫ x, R x * q x ∂μ) +
              (∫ x, Real.negMulLog (q x) ∂μ) + C := by
            rw [integral_const_mul, integral_const_mul, integral_const_mul, hqmass]
            ring
  have hFv :
      (∫ x, 4 * tau * energy x + tau * R x * v x ^ 2 -
          v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2 ∂μ) =
        4 * tau * (∫ x, energy x ∂μ) + tau * S + H₀ + C := by
    have hdirint : Integrable (fun x => (4 * tau) * energy x) μ :=
      hvgradi.const_mul (4 * tau)
    have hscint : Integrable (fun x => tau * (R x * p x)) μ :=
      hRpint.const_mul tau
    have hnormint : Integrable (fun x => C * p x) μ := hpint.const_mul C
    calc
      (∫ x, 4 * tau * energy x + tau * R x * v x ^ 2 -
          v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2 ∂μ) =
          ∫ x, (4 * tau) * energy x + tau * (R x * p x) +
            Real.negMulLog (p x) + C * p x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [p, Real.negMulLog]
        ring
      _ = 4 * tau * (∫ x, energy x ∂μ) + tau * S + H₀ + C := by
        calc
          (∫ x, (4 * tau) * energy x + tau * (R x * p x) +
              Real.negMulLog (p x) + C * p x ∂μ) =
              (∫ x, (4 * tau) * energy x + tau * (R x * p x) +
                Real.negMulLog (p x) ∂μ) + ∫ x, C * p x ∂μ := by
            simpa only [Pi.add_apply] using
              integral_add ((hdirint.add hscint).add hHint) hnormint
          _ = ((∫ x, (4 * tau) * energy x + tau * (R x * p x) ∂μ) +
                ∫ x, Real.negMulLog (p x) ∂μ) + ∫ x, C * p x ∂μ := by
            rw [show (∫ x, (4 * tau) * energy x + tau * (R x * p x) +
                Real.negMulLog (p x) ∂μ) =
                (∫ x, (4 * tau) * energy x + tau * (R x * p x) ∂μ) +
                  ∫ x, Real.negMulLog (p x) ∂μ by
              simpa only [Pi.add_apply] using
                integral_add (hdirint.add hscint) hHint]
          _ = (((∫ x, (4 * tau) * energy x ∂μ) +
                ∫ x, tau * (R x * p x) ∂μ) +
                ∫ x, Real.negMulLog (p x) ∂μ) + ∫ x, C * p x ∂μ := by
            rw [show (∫ x, (4 * tau) * energy x + tau * (R x * p x) ∂μ) =
                (∫ x, (4 * tau) * energy x ∂μ) +
                  ∫ x, tau * (R x * p x) ∂μ by
              simpa only [Pi.add_apply] using integral_add hdirint hscint]
          _ = 4 * tau * (∫ x, energy x ∂μ) + tau * S + H₀ + C := by
            rw [integral_const_mul, integral_const_mul, integral_const_mul]
            rw [show (∫ x, p x ∂μ) = 1 by simpa only [p, μ] using hmass]
            dsimp only [S, H₀]
            ring
  refine ⟨w, hw, hwpos, ?_, ?_⟩
  · simpa only [μ] using hmassw
  · simpa only [μ, energyW, energy] using (show
      (∫ x, 4 * tau * energyW x + tau * R x * w x ^ 2 -
          w x ^ 2 * Real.log (w x ^ 2) + C * w x ^ 2 ∂μ) ≤
        (∫ x, 4 * tau * energy x + tau * R x * v x ^ 2 -
          v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2 ∂μ) + δ by
      rw [hFw, hFv, hscalar]
      have herr_lt :
          tau * e * |R₀ / V - S| + Real.negMulLog a +
              V * Real.negMulLog b + e * |H₀| < δ := by
        simpa only [e, a, b] using hnerr
      linarith)

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/PositiveApproximation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/FlowBall/Functional.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Perelman

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle MeasureTheory Set Function
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem cutoff_grad_le
    {r C : ℝ} {V H : ℝ≥0∞} (hr : 0 < r)
    (hHr : 0 < H.toReal)
    (hVH : V.toReal < C * H.toReal) :
    4 * r ^ 2 *
        ((ENNReal.ofReal (5 / r) * V ^ (1 / 2 : ℝ)).toReal /
          ((H ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 ≤ 400 * C := by
  have hrootV : (V ^ (1 / 2 : ℝ)).toReal = Real.sqrt V.toReal := by
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
  have hrootH : (H ^ (1 / 2 : ℝ)).toReal = Real.sqrt H.toReal := by
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
  have hsqrtH : 0 < Real.sqrt H.toReal := Real.sqrt_pos.2 hHr
  have hnum : (ENNReal.ofReal (5 / r) * V ^ (1 / 2 : ℝ)).toReal =
      (5 / r) * Real.sqrt V.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hrootV]
  have hden : (H ^ (1 / 2 : ℝ) / 2).toReal =
      Real.sqrt H.toReal / 2 := by
    rw [ENNReal.toReal_div, hrootH]
    norm_num
  have heq :
      4 * r ^ 2 * (((5 / r) * Real.sqrt V.toReal) /
          (Real.sqrt H.toReal / 2)) ^ 2 = 400 * (V.toReal / H.toReal) := by
    field_simp [hr.ne', hsqrtH.ne']
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt hHr.le]
    ring
  rw [hnum, hden, heq]
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hHr).2 hVH.le) (by norm_num)

private theorem scale_curv_eq (n : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * ((n : ℝ) ^ 2 * Real.sqrt (1 / r ^ 4)) = (n : ℝ) ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]
  rw [show 1 / (r ^ 2) ^ 2 = (1 / r ^ 2) ^ 2 by field_simp]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos (one_div_pos.mpr hr2)]
  field_simp

private theorem log_scale_eq (n : ℕ) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) :
    Real.log v +
        (Real.log (perelmanDensityPrefactor n (r ^ 2)) - (n : ℝ)) =
      Real.log (v / r ^ n) +
        (-(n : ℝ) / 2) * Real.log (4 * Real.pi) - (n : ℝ) := by
  rw [log_prefactor n (sq_pos_of_pos hr)]
  rw [Real.log_div hv.ne' (pow_ne_zero n hr.ne')]
  rw [Real.log_mul (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (pow_ne_zero 2 hr.ne')]
  rw [Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem flowball_wform
    {S : SolutionOn (I := I) (M := M) D}
    {time : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.FlowTime D}
    (B : FlowMetricBall S time) (hB : B.IsRmControlled) (C : ℝ) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧ support v ⊆ B.set ∧
      (∫ x, v x ^ 2
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time))) = 1 ∧
      Integrable (fun x => (S.base.metric time).inner x
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := I) (S.base.metric time) v x)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := I) (S.base.metric time) v x))
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time)) ∧
      (∫ x, 4 * B.radius ^ 2 *
            (S.base.metric time).inner x
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I) (S.base.metric time) v x)
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I) (S.base.metric time) v x) +
          B.radius ^ 2 *
            DifferentialGeometry.Geometry.Curvature.metricScalarAt
              (I := I) (M := M) (S.base.metric time) x * v x ^ 2 -
          v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time))) ≤
        4 * B.radius ^ 2 *
            ((ENNReal.ofReal (5 / B.radius) * B.volume ^ (1 / 2 : ℝ)).toReal /
              (((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                  I M (S.base.metric time)
                  {x | DifferentialGeometry.riemannianEDistOf
                    (I := I) (S.base.metric time) B.center x <
                      ENNReal.ofReal (B.radius / 2)}) ^
                    (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
          B.radius ^ 2 *
            ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (1 / B.radius ^ 4)) +
          Real.log B.volume.toReal + C := by
  have htime : (time : ℝ) ∈
      Set.Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) := by
    constructor
    · linarith [sq_nonneg B.radius]
    · exact le_rfl
  let R : M → ℝ := fun x =>
    DifferentialGeometry.Geometry.Curvature.metricScalarAt
      (I := I) (M := M) (S.base.metric time) x
  have hRcont : Continuous R := by
    simpa only [R] using
      (DifferentialGeometry.Geometry.Curvature.metricScalar_smooth
        (I := I) (M := M) (S.base.metric time)).continuous
  have hR : ∀ x, x ∈ B.set →
      R x ≤ (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (1 / B.radius ^ 4) := by
    intro x hx
    have hs := scalar_le_of_rm (I := I) (M := M) B hB htime hx
    simpa only [R, show Module.finrank ℝ (TangentSpace I x) =
      Module.finrank ℝ E from rfl] using hs
  have hw := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.exists_cutoff_wform
    (I := I) (M := M) (S.base.metric time) B.center B.radius_pos
    (R := R) hRcont (tau := B.radius ^ 2)
    (K := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (1 / B.radius ^ 4))
    (C := C) (sq_nonneg B.radius)
    (fun x hx => hR x hx)
  simpa only [R, FlowMetricBall.set, FlowMetricBall.setAt,
    FlowMetricBall.volume,
    DifferentialGeometry.Integral.Measure.volumeMeasureOn_eq_metric,
    SolutionOn.family_metric] using hw

theorem flowball_w_upper
    {S : SolutionOn (I := I) (M := M) D}
    {time : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.FlowTime D}
    (B : FlowMetricBall S time) (hB : B.IsRmControlled)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ w ∧ (∀ x : M, 0 < w x) ∧
      (∫ x, w x ^ 2
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time))) = 1 ∧
      wFunctional
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            I M (S.base.metric time))
          (Module.finrank ℝ E) (B.radius ^ 2)
          (fun x => DifferentialGeometry.Geometry.Curvature.metricScalarAt
            (I := I) (M := M) (S.base.metric time) x)
          (fun x => (S.base.metric time).inner x
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential (Module.finrank ℝ E) (B.radius ^ 2)
                (fun y => w y * w y)) x)
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential (Module.finrank ℝ E) (B.radius ^ 2)
                (fun y => w y * w y)) x))
          (perelmanPotential (Module.finrank ℝ E) (B.radius ^ 2)
            (fun y => w y * w y)) ≤
        4 * B.radius ^ 2 *
            ((ENNReal.ofReal (5 / B.radius) * B.volume ^ (1 / 2 : ℝ)).toReal /
              (((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                  I M (S.base.metric time)
                  {x | DifferentialGeometry.riemannianEDistOf
                    (I := I) (S.base.metric time) B.center x <
                      ENNReal.ofReal (B.radius / 2)}) ^
                    (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
          B.radius ^ 2 *
            ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (1 / B.radius ^ 4)) +
          Real.log B.volume.toReal +
          (Real.log (perelmanDensityPrefactor
            (Module.finrank ℝ E) (B.radius ^ 2)) - (Module.finrank ℝ E : ℝ)) + δ := by
  let : Nonempty M := ⟨B.center⟩
  let g : SmoothRiemannianMetric I M := S.base.metric time
  let μ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g
  let n : ℕ := Module.finrank ℝ E
  let tau : ℝ := B.radius ^ 2
  let R : M → ℝ := fun x =>
    DifferentialGeometry.Geometry.Curvature.metricScalarAt
      (I := I) (M := M) g x
  let C₀ : ℝ := Real.log (perelmanDensityPrefactor n tau) - (n : ℝ)
  have htau : 0 < tau := by
    dsimp only [tau]
    exact sq_pos_of_pos B.radius_pos
  have hRcont : Continuous R := by
    simpa only [R] using
      (DifferentialGeometry.Geometry.Curvature.metricScalar_smooth
        (I := I) (M := M) g).continuous
  obtain ⟨v, hv, _hvsupp, hvmass, hvgradi, hvupper⟩ :=
    flowball_wform (I := I) (M := M) B hB C₀
  have hvgradi' : Integrable (fun x => g.inner x
      (gradientFun (I := I) g v x) (gradientFun (I := I) g v x)) μ := by
    simpa only [g, μ, gradient_eq_gradFun] using hvgradi
  have hvmass' : (∫ x, v x ^ 2 ∂μ) = 1 := by
    simpa only [g, μ] using hvmass
  obtain ⟨w, hw, hwpos, hwmass, hwapprox⟩ :=
    exists_pos_wform (I := I) (M := M) g hv hvmass' hvgradi'
      hRcont (tau := tau) (C := C₀) (δ := δ) htau.le hδ
  refine ⟨w, hw, hwpos, ?_, ?_⟩
  · simpa only [g, μ] using hwmass
  · have hvsquare :
        (∫ x, 4 * tau * g.inner x
              (gradientFun (I := I) g v x) (gradientFun (I := I) g v x) +
            tau * R x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2) + C₀ * v x ^ 2
          ∂μ) ≤
          4 * B.radius ^ 2 *
              ((ENNReal.ofReal (5 / B.radius) * B.volume ^ (1 / 2 : ℝ)).toReal /
                (((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                    I M (S.base.metric time)
                    {x | DifferentialGeometry.riemannianEDistOf
                      (I := I) (S.base.metric time) B.center x <
                        ENNReal.ofReal (B.radius / 2)}) ^
                      (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
            B.radius ^ 2 *
              ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (1 / B.radius ^ 4)) +
            Real.log B.volume.toReal + C₀ := by
      simpa only [g, μ, tau, R, gradient_eq_gradFun] using hvupper
    rw [w_square_form μ g n htau R hw hwpos]
    calc
      (∫ x, 4 * tau * g.inner x
            (gradientFun (I := I) g w x) (gradientFun (I := I) g w x) +
          tau * R x * (w x * w x) - (w x * w x) * Real.log (w x * w x) +
          (Real.log (perelmanDensityPrefactor n tau) - (n : ℝ)) * (w x * w x) ∂μ) ≤
          (∫ x, 4 * tau * g.inner x
                (gradientFun (I := I) g v x) (gradientFun (I := I) g v x) +
              tau * R x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2) + C₀ * v x ^ 2
            ∂μ) + δ := by
        simpa only [pow_two, C₀] using hwapprox
      _ ≤ (4 * B.radius ^ 2 *
              ((ENNReal.ofReal (5 / B.radius) * B.volume ^ (1 / 2 : ℝ)).toReal /
                (((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                    I M (S.base.metric time)
                    {x | DifferentialGeometry.riemannianEDistOf
                      (I := I) (S.base.metric time) B.center x <
                        ENNReal.ofReal (B.radius / 2)}) ^
                      (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
            B.radius ^ 2 *
              ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (1 / B.radius ^ 4)) +
            Real.log B.volume.toReal + C₀) + δ :=
        by linarith
      _ = _ := by rfl

def collapseWConst (n : ℕ) : ℝ :=
  400 * (2 : ℝ) ^ (n + 1) + (n : ℝ) ^ 2 +
    (-(n : ℝ) / 2) * Real.log (4 * Real.pi) - (n : ℝ)

theorem exists_sel_w_bound
    [CompleteSpace E] [T2Space (TangentBundle I M)] [T3Space M]
    [ConnectedSpace M]
    {S : SolutionOn (I := I) (M := M) D}
    {time : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.FlowTime D}
    (B : FlowMetricBall S time) (hB : B.IsRmControlled)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B' : FlowMetricBall S time) (w : M → ℝ),
      B'.Nested B ∧ B'.radius ≤ B.radius ∧ B'.IsRmControlled ∧
      B'.volume.toReal / B'.radius ^ Module.finrank ℝ E ≤
        B.volume.toReal / B.radius ^ Module.finrank ℝ E ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ w ∧ (∀ x : M, 0 < w x) ∧
      (∫ x, w x ^ 2
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time))) = 1 ∧
      wFunctional
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            I M (S.base.metric time))
          (Module.finrank ℝ E) (B'.radius ^ 2)
          (fun x => DifferentialGeometry.Geometry.Curvature.metricScalarAt
            (I := I) (M := M) (S.base.metric time) x)
          (fun x => (S.base.metric time).inner x
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential (Module.finrank ℝ E) (B'.radius ^ 2)
                (fun y => w y * w y)) x)
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential (Module.finrank ℝ E) (B'.radius ^ 2)
                (fun y => w y * w y)) x))
          (perelmanPotential (Module.finrank ℝ E) (B'.radius ^ 2)
            (fun y => w y * w y)) ≤
        collapseWConst (Module.finrank ℝ E) +
          Real.log (B.volume.toReal / B.radius ^ Module.finrank ℝ E) + δ := by
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨B', hnest, hrle, hB', hnorm, hdouble⟩ :=
    FlowMetricBall.exists_coll_scale (I := I) (M := M) (S := S) (time := time) B hB
  obtain ⟨w, hw, hwpos, hwmass, hwupper⟩ :=
    flowball_w_upper (I := I) (M := M) B' hB' hδ
  let H : ℝ≥0∞ :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      I M (S.base.metric time)
      {x : M | DifferentialGeometry.riemannianEDistOf
        (I := I) (S.base.metric time) B'.center x < ENNReal.ofReal (B'.radius / 2)}
  have hHr : 0 < H.toReal := by
    simpa only [H] using edist_vol_pos (I := I) (M := M)
      (S.base.metric time) B'.center (half_pos B'.radius_pos)
  have hgrad :
      4 * B'.radius ^ 2 *
          ((ENNReal.ofReal (5 / B'.radius) * B'.volume ^ (1 / 2 : ℝ)).toReal /
            ((H ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 ≤
        400 * (2 : ℝ) ^ (n + 1) := by
    exact cutoff_grad_le B'.radius_pos hHr (by
      simpa only [n, H,
        DifferentialGeometry.Integral.Measure.volumeMeasureOn_eq_metric,
        SolutionOn.family_metric] using hdouble)
  have hcurv := scale_curv_eq n B'.radius_pos
  have hB'vol : 0 < B'.volume.toReal := by
    simpa only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
      DifferentialGeometry.Integral.Measure.volumeMeasureOn_eq_metric,
      SolutionOn.family_metric] using
        edist_vol_pos (I := I) (M := M) (S.base.metric time) B'.center B'.radius_pos
  have hBvol : 0 < B.volume.toReal := by
    simpa only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
      DifferentialGeometry.Integral.Measure.volumeMeasureOn_eq_metric,
      SolutionOn.family_metric] using
        edist_vol_pos (I := I) (M := M) (S.base.metric time) B.center B.radius_pos
  have hnorm' : 0 < B'.volume.toReal / B'.radius ^ n :=
    div_pos hB'vol (pow_pos B'.radius_pos n)
  have hlog : Real.log (B'.volume.toReal / B'.radius ^ n) ≤
      Real.log (B.volume.toReal / B.radius ^ n) := by
    exact Real.log_le_log hnorm' (by simpa only [n] using hnorm)
  have hscale := log_scale_eq n B'.radius_pos hB'vol
  refine ⟨B', w, hnest, hrle, hB', hnorm, hw, hwpos, hwmass, ?_⟩
  calc
    wFunctional
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            I M (S.base.metric time)) n (B'.radius ^ 2)
          (fun x => DifferentialGeometry.Geometry.Curvature.metricScalarAt
            (I := I) (M := M) (S.base.metric time) x)
          (fun x => (S.base.metric time).inner x
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential n (B'.radius ^ 2) (fun y => w y * w y)) x)
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential n (B'.radius ^ 2) (fun y => w y * w y)) x))
          (perelmanPotential n (B'.radius ^ 2) (fun y => w y * w y))
        ≤ 4 * B'.radius ^ 2 *
              ((ENNReal.ofReal (5 / B'.radius) * B'.volume ^ (1 / 2 : ℝ)).toReal /
                ((H ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
            B'.radius ^ 2 * ((n : ℝ) ^ 2 * Real.sqrt (1 / B'.radius ^ 4)) +
            Real.log B'.volume.toReal +
            (Real.log (perelmanDensityPrefactor n (B'.radius ^ 2)) - (n : ℝ)) + δ := by
          simpa only [n, H] using hwupper
    _ ≤ 400 * (2 : ℝ) ^ (n + 1) + (n : ℝ) ^ 2 +
          Real.log (B'.volume.toReal / B'.radius ^ n) +
          (-(n : ℝ) / 2) * Real.log (4 * Real.pi) - (n : ℝ) + δ := by
        rw [hcurv]
        calc
          4 * B'.radius ^ 2 *
                ((ENNReal.ofReal (5 / B'.radius) * B'.volume ^ (1 / 2 : ℝ)).toReal /
                  ((H ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
              (n : ℝ) ^ 2 + Real.log B'.volume.toReal +
              (Real.log (perelmanDensityPrefactor n (B'.radius ^ 2)) - (n : ℝ)) + δ =
            4 * B'.radius ^ 2 *
                ((ENNReal.ofReal (5 / B'.radius) * B'.volume ^ (1 / 2 : ℝ)).toReal /
                  ((H ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
              (n : ℝ) ^ 2 +
              (Real.log (B'.volume.toReal / B'.radius ^ n) +
                (-(n : ℝ) / 2) * Real.log (4 * Real.pi) - (n : ℝ)) + δ := by
                  linarith
          _ ≤ 400 * (2 : ℝ) ^ (n + 1) + (n : ℝ) ^ 2 +
                Real.log (B'.volume.toReal / B'.radius ^ n) +
                (-(n : ℝ) / 2) * Real.log (4 * Real.pi) - (n : ℝ) + δ := by
                  linarith
    _ ≤ collapseWConst n +
          Real.log (B.volume.toReal / B.radius ^ n) + δ := by
        unfold collapseWConst
        linarith
    _ = collapseWConst (Module.finrank ℝ E) +
          Real.log (B.volume.toReal / B.radius ^ Module.finrank ℝ E) + δ := rfl

end

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/FlowBall/Functional.lean ======
