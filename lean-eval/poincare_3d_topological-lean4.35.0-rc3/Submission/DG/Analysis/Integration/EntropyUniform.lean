-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/EntropyLp.lean, DifferentialGeometry/Analysis/Integration/EntropyUniform.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/EntropyLp.lean ======
section


set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Integration


theorem abs_mul_log_le_one_add_rpow_div {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    |x * Real.log x| ≤ 1 + x ^ (1 + δ) / δ := by
  have hpow : 0 ≤ x ^ (1 + δ) / δ :=
    div_nonneg (Real.rpow_nonneg hx _) hδ.le
  by_cases hx1 : x ≤ 1
  · rcases eq_or_lt_of_le hx with hx0 | hx0
    · simpa only [← hx0, zero_mul, abs_zero] using add_nonneg zero_le_one hpow
    · have hsmall : |x * Real.log x| < 1 := by
        simpa only [mul_comm] using Real.abs_log_mul_self_lt x hx0 hx1
      linarith
  · have hxpos : 0 < x := lt_trans zero_lt_one (lt_of_not_ge hx1)
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (le_of_not_ge hx1)
    rw [abs_of_nonneg (mul_nonneg hx hlog)]
    have hlarge := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx hδ) hx
    have hidentity : x * (x ^ δ / δ) = x ^ (1 + δ) / δ := by
      rw [Real.rpow_add hxpos, Real.rpow_one]
      ring
    rw [hidentity] at hlarge
    linarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}


theorem integrable_mul_log_of_memLp [IsFiniteMeasure μ]
    {f : α → ℝ} {q : ℝ} (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (hf0 : 0 ≤ᵐ[μ] f) :
    Integrable (fun x => f x * Real.log (f x)) μ := by
  have hq0 : 0 ≤ q := le_trans zero_le_one hq.le
  have hmoment : Integrable (fun x => ‖f x‖ ^ q) μ := by
    simpa only [ENNReal.toReal_ofReal hq0] using hf.integrable_norm_rpow'
  have hbound : Integrable (fun x => 1 + ‖f x‖ ^ q / (q - 1)) μ :=
    (integrable_const (1 : ℝ)).add (hmoment.div_const (q - 1))
  refine hbound.mono'
    (Real.continuous_mul_log.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  filter_upwards [hf0] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, show 1 + (q - 1) = q by ring]
    using abs_mul_log_le_one_add_rpow_div hx (sub_pos.mpr hq)


theorem integrable_sq_mul_log_sq_of_memLp [IsFiniteMeasure μ]
    {u : α → ℝ} {q : ℝ} (hq : 2 < q)
    (hu : MemLp u (ENNReal.ofReal q) μ) :
    Integrable (fun x => u x ^ 2 * Real.log (u x ^ 2)) μ := by
  have hsq : MemLp (fun x => u x ^ 2) (ENNReal.ofReal (q / 2)) μ := by
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
      sq_abs] using hu.norm_rpow_div 2
  exact integrable_mul_log_of_memLp (by linarith : 1 < q / 2) hsq
    (Eventually.of_forall fun x => sq_nonneg (u x))


theorem abs_sq_mul_log_sq_le {q : ℝ} (hq : 2 < q) (u : ℝ) :
    |u ^ 2 * Real.log (u ^ 2)| ≤ 1 + ‖u‖ ^ q / (q / 2 - 1) := by
  have hb := abs_mul_log_le_one_add_rpow_div (sq_nonneg u)
    (by linarith : 0 < q / 2 - 1)
  have heq : (u ^ 2) ^ (1 + (q / 2 - 1)) = ‖u‖ ^ q := by
    rw [show 1 + (q / 2 - 1) = q / 2 by ring,
      show u ^ 2 = ‖u‖ ^ (2 : ℝ) by simp [Real.norm_eq_abs],
      ← Real.rpow_mul (norm_nonneg u), show (2 : ℝ) * (q / 2) = q by ring]
  simpa only [heq] using hb


theorem tendsto_integral_sq_mul_log_sq_of_dominated [IsFiniteMeasure μ]
    {q : ℝ} (hq : 2 < q) {u : ℕ → α → ℝ} {v b : α → ℝ}
    (hb : MemLp b (ENNReal.ofReal q) μ)
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ x, u n x ^ 2 * Real.log (u n x ^ 2) ∂μ) atTop
      (𝓝 (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ)) := by
  have hq0 : 0 ≤ q := by linarith
  have hmoment : Integrable (fun x => ‖b x‖ ^ q) μ := by
    simpa only [ENNReal.toReal_ofReal hq0] using hb.integrable_norm_rpow'
  refine tendsto_integral_of_dominated_convergence
    (fun x => 1 + ‖b x‖ ^ q / (q / 2 - 1))
    (fun n => Real.continuous_mul_log.comp_aestronglyMeasurable ((hu n).pow 2))
    ((integrable_const (1 : ℝ)).add (hmoment.div_const _)) ?_ ?_
  · intro n
    filter_upwards [hbound n] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_sq_mul_log_sq_le hq (u n x)).trans ?_
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ q / 2 - 1)
    exact Real.rpow_le_rpow (norm_nonneg _) (hx.trans (le_abs_self (b x))) hq0
  · filter_upwards [hlim] with x hx
    exact Real.continuous_mul_log.continuousAt.tendsto.comp (hx.pow 2)

end DifferentialGeometry.Analysis.Integration
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/EntropyLp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/EntropyUniform.lean ======
section


set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Integration

variable {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}


theorem unifIntegrable_one_of_eLpNorm_bdd {f : ι → α → ℝ} {p : ℝ}
    (hp : 1 < p) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ i, eLpNorm (f i) (ENNReal.ofReal p) μ ≤ C) :
    UnifIntegrable f 1 μ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have ha : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).2 hp)
  apply tendsto_nhds_bot_mono (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC ha)
  filter_upwards with d
  simp only [iSup_le_iff]
  intro i s hμs
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  calc
    eLpNorm (f i) 1 (μ.restrict s) ≤ eLpNorm (f i) (ENNReal.ofReal p) (μ.restrict s) *
        μ s ^ (1 - 1 / p) := by
      simpa only [ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal hp0.le,
        Measure.restrict_apply MeasurableSet.univ, univ_inter] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpE (hf i).restrict
    _ ≤ C * μ s ^ (1 - 1 / p) :=
      mul_le_mul_left ((eLpNorm_restrict_le _ _ _ _).trans (hbound i)) _
    _ ≤ C * d ^ (1 - 1 / p) :=
      mul_le_mul_right (ENNReal.rpow_le_rpow hμs ha.le) C


theorem tendsto_integral_sq_mul_log_sq_of_eLpNorm_bdd [IsFiniteMeasure μ]
    {q : ℝ} (hq : 2 < q) {f : ℕ → α → ℝ} {u : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hu : MemLp u (ENNReal.ofReal q) μ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal q) μ ≤ C)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => ∫ x, f n x ^ 2 * Real.log (f n x ^ 2) ∂μ) atTop
      (𝓝 (∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂μ)) := by
  let a : ℝ := (q + 2) / 2
  have ha2 : 2 < a := by dsimp only [a]; linarith
  have haq : a < q := by dsimp only [a]; linarith
  have ha0 : 0 < a := by linarith
  let p : ℝ := q / a
  have hp : 1 < p := (one_lt_div ha0).2 haq
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpa : ENNReal.ofReal p * ENNReal.ofReal a = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul hp0.le]
    congr 1
    exact div_mul_cancel₀ q ha0.ne'
  let D : ℝ := (a / 2 - 1)⁻¹
  have hD : 0 < D := inv_pos.mpr (by linarith)
  let F (n : ℕ) (x : α) : ℝ := f n x ^ 2 * Real.log (f n x ^ 2)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    Real.continuous_mul_log.comp_aestronglyMeasurable ((hf n).pow 2)
  let B : ℝ≥0∞ := eLpNorm (fun _ : α => (1 : ℝ)) (ENNReal.ofReal p) μ + ENNReal.ofReal D * C ^ a
  have hB : B ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨(memLp_const (1 : ℝ)).eLpNorm_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg ha0.le hC)⟩
  have hFbound (n : ℕ) : eLpNorm (F n) (ENNReal.ofReal p) μ ≤ B := by
    have hdom : eLpNorm (F n) (ENNReal.ofReal p) μ ≤
        eLpNorm (fun x => 1 + D * ‖f n x‖ ^ a) (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono_ae (hF n)
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + D * ‖f n x‖ ^ a)]
      simpa only [F, D, div_eq_mul_inv, mul_comm] using abs_sq_mul_log_sq_le ha2 (f n x)
    have hmul : eLpNorm (fun x => D * ‖f n x‖ ^ a) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal D * C ^ a := by
      calc
        _ ≤ ‖D‖ₑ * eLpNorm (fun x => ‖f n x‖ ^ a) (ENNReal.ofReal p) μ := by
          change eLpNorm (D • fun x => ‖f n x‖ ^ a) (ENNReal.ofReal p) μ ≤ _
          exact eLpNorm_const_smul_le
        _ = ENNReal.ofReal D * eLpNorm (f n) (ENNReal.ofReal q) μ ^ a := by
          rw [Real.enorm_eq_ofReal hD.le, eLpNorm_norm_rpow _ (hf n) ha0, hpa]
        _ ≤ ENNReal.ofReal D * C ^ a := by gcongr; exact hbound n
    apply hdom.trans
    calc
      _ ≤ eLpNorm (fun _ : α => (1 : ℝ)) (ENNReal.ofReal p) μ +
          eLpNorm (fun x => D * ‖f n x‖ ^ a) (ENNReal.ofReal p) μ :=
        eLpNorm_add_le
          (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)
      _ ≤ B := add_le_add_right hmul _
  have hui : UnifIntegrable F 1 μ := unifIntegrable_one_of_eLpNorm_bdd hp hF hB hFbound
  have huF : Integrable (fun x => u x ^ 2 * Real.log (u x ^ 2)) μ :=
    integrable_sq_mul_log_sq_of_memLp hq hu
  have hFlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop
      (𝓝 (u x ^ 2 * Real.log (u x ^ 2))) := by
    filter_upwards [hpoint] with x hx
    exact Real.continuous_mul_log.continuousAt.tendsto.comp (hx.pow 2)
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl (by norm_num)
    hF (memLp_one_iff_integrable.mpr huF) hui hFlim
  apply tendsto_integral_of_L1' _ _ hL1
  apply Eventually.of_forall
  intro n
  exact (show MemLp (F n) (ENNReal.ofReal p) μ from
    (hFbound n).trans_lt hB.lt_top).integrable
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)

end DifferentialGeometry.Analysis.Integration
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/EntropyUniform.lean ======
