-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Lp/Steklov.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Steklov.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Submission.DG.Analysis.Integration.Lp.Bilinear
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Basic
import Submission.DG.Analysis.Parabolic.TimeSobolev.TimeH1Multiplication

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/Steklov.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def steklovAverage (h : ℝ) (f : ℝ → X) (t : ℝ) : X :=
  h⁻¹ • ∫ s in t..t + h, f s

theorem steklovAverage_congr_ae
    {f g : ℝ → X} (hfg : f =ᵐ[volume] g) (h t : ℝ) :
    steklovAverage h f t = steklovAverage h g t := by
  unfold steklovAverage
  congr 1
  exact intervalIntegral.integral_congr_ae (hfg.mono fun _ hx _ => hx)

theorem steklovAverage_comp_continuousLinearMap {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace X] [CompleteSpace Y]
    (L : X →L[ℝ] Y) {f : ℝ → X} {h t : ℝ}
    (hf : IntervalIntegrable f volume t (t + h)) :
    steklovAverage h (fun s => L (f s)) t = L (steklovAverage h f t) := by
  simp only [steklovAverage, map_smul, L.intervalIntegral_comp_comm hf]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace MeasureTheory.Lp

variable {X : Type*} [NormedAddCommGroup X]

def translate (r : ℝ) (u : Lp X 2 (volume : Measure ℝ)) : Lp X 2 (volume : Measure ℝ) :=
  compMeasurePreserving (fun t => t + r) (measurePreserving_add_right volume r) u

theorem coeFn_translate (r : ℝ) (u : Lp X 2 (volume : Measure ℝ)) :
    translate r u =ᵐ[volume] (fun t => u (t + r)) :=
  coeFn_compMeasurePreserving u (measurePreserving_add_right volume r)

@[simp] theorem norm_translate (r : ℝ) (u : Lp X 2 (volume : Measure ℝ)) :
    ‖translate r u‖ = ‖u‖ := norm_compMeasurePreserving u _

@[simp] theorem translate_zero (u : Lp X 2 (volume : Measure ℝ)) : translate 0 u = u := by
  simp only [translate, add_zero]
  exact compMeasurePreserving_id_apply u

theorem continuous_translate (u : Lp X 2 (volume : Measure ℝ)) : Continuous (fun r : ℝ => translate r u) := by
  let g : C(ℝ, C(ℝ, ℝ)) := (ContinuousMap.mk (fun p : ℝ × ℝ => p.2 + p.1)
    (continuous_snd.add continuous_fst)).curry
  exact continuous_const.compMeasurePreservingLp g.continuous
    (fun r => measurePreserving_add_right volume r) (by norm_num)

variable [NormedSpace ℝ X]

def steklovAverage (h : ℝ) (u : Lp X 2 (volume : Measure ℝ)) : Lp X 2 (volume : Measure ℝ) :=
  h⁻¹ • ∫ r in (0 : ℝ)..h, translate r u

theorem norm_steklovAverage_le (h : ℝ) (u : Lp X 2 (volume : Measure ℝ)) :
    ‖steklovAverage h u‖ ≤ ‖u‖ := by
  by_cases hh : h = 0
  · simp [steklovAverage, hh]
  have hhabs : |h| ≠ 0 := abs_ne_zero.mpr hh
  calc
    ‖steklovAverage h u‖ = |h|⁻¹ * ‖∫ r in (0 : ℝ)..h, translate r u‖ := by
      rw [steklovAverage, norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |h|⁻¹ * (‖u‖ * |h|) := by
      gcongr
      simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
        (fun r _ => (norm_translate r u).le)
    _ = ‖u‖ := by field_simp

variable [CompleteSpace X]

theorem tendsto_steklovAverage (u : Lp X 2 (volume : Measure ℝ)) :
    Tendsto (fun h => steklovAverage h u) (𝓝[≠] 0) (𝓝 u) := by
  have hc := continuous_translate u
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 0) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [translate_zero, steklovAverage, zero_add, intervalIntegral.integral_same,
    sub_zero] using hd.tendsto_slope_zero

end MeasureTheory.Lp

namespace MeasureTheory.Lp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def setIntegralContinuousLinearMap (S : Set ℝ) (hS : MeasurableSet S)
    (hvol : volume S ≠ ∞) : Lp X 2 (volume : Measure ℝ) →L[ℝ] X :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume 2 2 (indicatorConstLp 2 hS hvol (1 : ℝ))

private theorem setIntegralContinuousLinearMap_apply (S : Set ℝ) (hS : MeasurableSet S)
    (hvol : volume S ≠ ∞) (u : Lp X 2 (volume : Measure ℝ)) :
    setIntegralContinuousLinearMap S hS hvol u = ∫ t in S, u t := by
  rw [setIntegralContinuousLinearMap, ContinuousLinearMap.lpPairing_eq_integral]
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hvol) (c := (1 : ℝ))] with t ht
  rw [ContinuousLinearMap.lsmul_apply, ht]
  by_cases htS : t ∈ S
  · simp only [indicator_of_mem htS, one_smul]
  · simp only [indicator_of_notMem htS, zero_smul]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem setIntegral_norm_le_mul_norm (S : Set ℝ) (hS : MeasurableSet S)
    (hvol : volume S ≠ ∞) (u : Lp X 2 (volume : Measure ℝ)) :
    (∫ t in S, ‖u t‖) ≤ ‖setIntegralContinuousLinearMap (X := ℝ) S hS hvol‖ * ‖u‖ := by
  let v : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp u).norm.toLp (fun t => ‖u t‖)
  have hnorm : ‖v‖ = ‖u‖ := by
    rw [show v = (Lp.memLp u).norm.toLp (fun t => ‖u t‖) from rfl, Lp.norm_toLp,
      eLpNorm_norm _ (Lp.memLp u).aestronglyMeasurable]
    rfl
  have heq : (∫ t in S, ‖u t‖) = setIntegralContinuousLinearMap S hS hvol v := by
    rw [setIntegralContinuousLinearMap_apply]
    exact integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp (Lp.memLp u).norm).symm)
  rw [heq]
  calc
    _ ≤ ‖setIntegralContinuousLinearMap S hS hvol v‖ := le_abs_self _
    _ ≤ ‖setIntegralContinuousLinearMap S hS hvol‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hnorm]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem integrable_translate_prod (u : Lp X 2 (volume : Measure ℝ))
    (a b : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hvol : volume S < ∞) :
    Integrable (fun q : ℝ × ℝ => u (q.2 + q.1))
      ((volume.restrict (Ioc a b)).prod (volume.restrict S)) := by
  let : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hvol⟩
  have hmeas : StronglyMeasurable (fun q : ℝ × ℝ => u (q.2 + q.1)) :=
    (Lp.stronglyMeasurable u).comp_measurable (measurable_snd.add measurable_fst)
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun r =>
      (((Lp.memLp u).comp_measurePreserving (measurePreserving_add_right volume r)).restrict S).integrable (by norm_num)
  · apply Integrable.mono' (integrable_const (‖setIntegralContinuousLinearMap (X := ℝ) S hS hvol.ne‖ * ‖u‖))
      hmeas.norm.aestronglyMeasurable.integral_prod_right'
    refine Eventually.of_forall fun r => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg (u (t + r)))]
    have heq : (∫ t in S, ‖u (t + r)‖) = ∫ t in S, ‖translate r u t‖ :=
      integral_congr_ae (ae_restrict_of_ae ((coeFn_translate r u).fun_comp norm).symm)
    rw [heq]
    exact (setIntegral_norm_le_mul_norm S hS hvol.ne (translate r u)).trans_eq
      (by rw [norm_translate])

private theorem coeFn_setIntegral_translate (u : Lp X 2 (volume : Measure ℝ))
    (a b : ℝ) :
    ((∫ r in Ioc a b, translate r u : Lp X 2 volume) : ℝ → X) =ᵐ[volume]
      fun t => ∫ r in Ioc a b, u (t + r) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro S hS hvol
    let : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hvol⟩
    exact ((Lp.memLp _).restrict S).integrable (by norm_num)
  · intro S hS hvol
    exact (integrable_translate_prod u a b hS hvol).integral_prod_right
  · intro S hS hvol
    have htranslate : IntegrableOn (fun r => translate r u) (Ioc a b) :=
      (continuous_translate u).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← setIntegralContinuousLinearMap_apply S hS hvol.ne]
    rw [← ContinuousLinearMap.integral_comp_comm _ htranslate]
    calc
      _ = ∫ r in Ioc a b, ∫ t in S, u (t + r) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun r => ?_
        dsimp only
        rw [setIntegralContinuousLinearMap_apply]
        exact integral_congr_ae (ae_restrict_of_ae (coeFn_translate r u))
      _ = _ := integral_integral_swap (integrable_translate_prod u a b hS hvol)

private theorem coeFn_intervalIntegral_translate (u : Lp X 2 (volume : Measure ℝ))
    (a b : ℝ) :
    ((∫ r in a..b, translate r u : Lp X 2 volume) : ℝ → X) =ᵐ[volume]
      fun t => ∫ r in a..b, u (t + r) := by
  simp only [intervalIntegral]
  exact (coeFn_sub _ _).trans
    ((coeFn_setIntegral_translate u a b).sub (coeFn_setIntegral_translate u b a))

theorem coeFn_steklovAverage (h : ℝ) (u : Lp X 2 (volume : Measure ℝ)) :
    steklovAverage h u =ᵐ[volume]
      fun t => DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage h u t := by
  rw [steklovAverage]
  filter_upwards [coeFn_smul (h⁻¹) (∫ r in (0 : ℝ)..h, translate r u),
    coeFn_intervalIntegral_translate u 0 h] with t hsmul hint
  rw [hsmul, Pi.smul_apply, hint]
  congr 1
  simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := h) (⇑u) t

end MeasureTheory.Lp

open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem integral_mul_bilinear_sub_translate
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B)
    {f : ℝ → X} (hf : MemLp f 2 volume)
    {ζ : ℝ → ℝ} (hζ : MemLp ζ ∞ volume) (s : ℝ) :
    2 * (∫ t, ζ t * B (f t) (f (t + s) - f t)) =
      (∫ t, (ζ (t - s) - ζ t) * B (f t) (f t)) -
        ∫ t, ζ t * B (f (t + s) - f t) (f (t + s) - f t) := by
  have hfshift : MemLp (fun t => f (t + s)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume s)
  have hζshift : MemLp (fun t => ζ (t - s)) ∞ volume := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      hζ.comp_measurePreserving (measurePreserving_add_right volume (-s))
  have hint {u v : ℝ → X} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
      Integrable (fun t => B (u t) (v t)) volume :=
    MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable (fun _ : ℝ => B)
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl) hu hv
  have hζsq : Integrable (fun t => ζ t * B (f t) (f t)) volume :=
    (hint hf hf).mul_of_top_right hζ
  have hζsqs : Integrable (fun t => ζ t * B (f (t + s)) (f (t + s))) volume :=
    (hint hfshift hfshift).mul_of_top_right hζ
  have hζsqd : Integrable (fun t => ζ t * B (f (t + s) - f t) (f (t + s) - f t)) volume :=
    (hint (hfshift.sub hf) (hfshift.sub hf)).mul_of_top_right hζ
  have hζshsq : Integrable (fun t => ζ (t - s) * B (f t) (f t)) volume :=
    (hint hf hf).mul_of_top_right hζshift
  have hζsub : Integrable (fun t => ζ t * B (f (t + s)) (f (t + s)) - ζ t * B (f t) (f t))
      volume := hζsqs.sub hζsq
  have hsymm (x y : X) : B y x = B x y := by
    exact congrArg (fun L : X →L[ℝ] X →L[ℝ] ℝ => L x y) hB
  have hnorm : ∀ t, 2 * (ζ t * B (f t) (f (t + s) - f t)) =
      ζ t * B (f (t + s)) (f (t + s)) - ζ t * B (f t) (f t) -
        ζ t * B (f (t + s) - f t) (f (t + s) - f t) := by
    intro t
    simp only [map_sub, sub_apply]
    rw [hsymm (f t) (f (t + s))]
    ring
  have htranslate : (∫ t, ζ t * B (f (t + s)) (f (t + s))) =
      ∫ t, ζ (t - s) * B (f t) (f t) := by
    conv_lhs =>
      rw [← integral_add_right_eq_self (fun t => ζ t * B (f (t + s)) (f (t + s))) (-s)]
    simp only [neg_add_cancel_right, sub_eq_add_neg]
  rw [← integral_const_mul]
  calc
    _ = ∫ t, ζ t * B (f (t + s)) (f (t + s)) - ζ t * B (f t) (f t) -
        ζ t * B (f (t + s) - f t) (f (t + s) - f t) :=
      integral_congr_ae (Eventually.of_forall hnorm)
    _ = (∫ t, ζ t * B (f (t + s)) (f (t + s))) - (∫ t, ζ t * B (f t) (f t)) -
        ∫ t, ζ t * B (f (t + s) - f t) (f (t + s) - f t) := by
      rw [integral_sub hζsub hζsqd, integral_sub hζsqs hζsq]
    _ = _ := by
      rw [htranslate, ← integral_sub hζshsq hζsq]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      ring

theorem integral_mul_bilinear_sub_translate_le
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    {f : ℝ → X} (hf : MemLp f 2 volume)
    {ζ : ℝ → ℝ} (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t, 0 ≤ ζ t) (s : ℝ) :
    (∫ t, ζ t * B (f t) (f (t + s) - f t)) ≤
      (1 / 2) * ∫ t, (ζ (t - s) - ζ t) * B (f t) (f t) := by
  have hid := integral_mul_bilinear_sub_translate B hB hf hζ s
  have hn : 0 ≤ ∫ t, ζ t * B (f (t + s) - f t) (f (t + s) - f t) := by
    apply integral_nonneg_of_ae
    filter_upwards [hζpos] with t ht
    exact mul_nonneg ht (hBpos _)
  linarith

theorem integral_mul_bilinear_diffQuot_le
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    {f : ℝ → X} (hf : MemLp f 2 volume)
    {ζ : ℝ → ℝ} (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) {s : ℝ} (hs : 0 < s) :
    (∫ t, ζ t * B (f t) (s⁻¹ • (f (t + s) - f t))) ≤
      ((K : ℝ) / 2) * ∫ t, B (f t) (f t) := by
  have hbase := integral_mul_bilinear_sub_translate_le B hB hBpos hf hζ hζpos s
  have hdiag : Integrable (fun t => B (f t) (f t)) volume :=
    MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable (fun _ : ℝ => B)
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl) hf hf
  have hζshift : MemLp (fun t => ζ (t - s)) ∞ volume := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      hζ.comp_measurePreserving (measurePreserving_add_right volume (-s))
  have hdiff : Integrable (fun t => (ζ (t - s) - ζ t) * B (f t) (f t)) volume :=
    hdiag.mul_of_top_right (hζshift.sub hζ)
  have hb : (∫ t, (ζ (t - s) - ζ t) * B (f t) (f t)) ≤
      (K : ℝ) * s * ∫ t, B (f t) (f t) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hdiff (hdiag.const_mul _)
    filter_upwards [] with t
    apply mul_le_mul_of_nonneg_right _ (hBpos _)
    have h := hζlip.dist_le_mul (t - s) t
    simp only [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hs] at h
    exact (le_abs_self _).trans h
  have hid : (∫ t, ζ t * B (f t) (s⁻¹ • (f (t + s) - f t))) =
      s⁻¹ * ∫ t, ζ t * B (f t) (f (t + s) - f t) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [map_smul, smul_eq_mul]
    ring
  rw [hid]
  have hbound : (∫ t, ζ t * B (f t) (f (t + s) - f t)) ≤
      s * (((K : ℝ) / 2) * ∫ t, B (f t) (f t)) := by nlinarith
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hs.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul])

theorem integral_mul_bilinear_diffQuot_ge
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBneg : ∀ x, B x x ≤ 0)
    {f : ℝ → X} (hf : MemLp f 2 volume)
    {ζ : ℝ → ℝ} (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) {s : ℝ} (hs : 0 < s) :
    ((K : ℝ) / 2) * (∫ t, B (f t) (f t)) ≤
      ∫ t, ζ t * B (f t) (s⁻¹ • (f (t + s) - f t)) := by
  have hsym : (-B).flip = -B := by
    ext x y
    have h := congrArg (fun L : X →L[ℝ] X →L[ℝ] ℝ => L x y) hB
    change -B y x = -B x y
    exact congrArg Neg.neg h
  have hpos : ∀ x, 0 ≤ (-B) x x := by
    intro x
    change 0 ≤ -B x x
    exact neg_nonneg.mpr (hBneg x)
  have h := integral_mul_bilinear_diffQuot_le (-B) hsym hpos hf hζ hζpos hζlip hs
  simp only [neg_apply, mul_neg, integral_neg] at h
  linarith

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem tendsto_integral_bilinear_steklovAverage
    (A : ℝ → X →L[ℝ] Y →L[ℝ] Z)
    (hA : ∀ x y, AEStronglyMeasurable (fun t => A t x y) volume)
    {C : ℝ} (hC : ∀ᵐ t ∂volume, ‖A t‖ ≤ C)
    (u : Lp X 2 (volume : Measure ℝ)) (v : Lp Y 2 (volume : Measure ℝ)) :
    Tendsto (fun h => ∫ t, A t (u t) (steklovAverage h v t))
      (𝓝[≠] 0) (𝓝 (∫ t, A t (u t) (v t))) := by
  have h := ((MeasureTheory.continuous_integral_bilinear_lp_right A hA hC u).tendsto v).comp
    (Lp.tendsto_steklovAverage v)
  apply h.congr'
  filter_upwards [] with h
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_steklovAverage h v] with t ht
  rw [ht]

variable [CompleteSpace X]

theorem integral_bilinear_le_of_cutoff_steklov_identity
    (A D : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ x y, AEStronglyMeasurable (fun t => A t x y) volume)
    (hD : ∀ x y, AEStronglyMeasurable (fun t => D t x y) volume)
    {CA CD : ℝ} (hCA : ∀ᵐ t ∂volume, ‖A t‖ ≤ CA)
    (hCD : ∀ᵐ t ∂volume, ‖D t‖ ≤ CD)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (hB : B.flip = B) (hBpos : ∀ x, 0 ≤ B x x)
    (u : Lp X 2 (volume : Measure ℝ))
    {ζ : ℝ → ℝ} (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ)
    (htest : ∀ s : ℝ, 0 < s →
      (∫ t, A t (u t) (steklovAverage s u t)) =
        (∫ t, D t (u t) (steklovAverage s u t)) +
          ∫ t, ζ t * B (u t) (s⁻¹ • (u (t + s) - u t))) :
    (∫ t, A t (u t) (u t)) ≤
      (∫ t, D t (u t) (u t)) + ((K : ℝ) / 2) * ∫ t, B (u t) (u t) := by
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have hleft : Tendsto (fun s => ∫ t, A t (u t) (steklovAverage s u t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t, A t (u t) (u t))) := (tendsto_integral_bilinear_steklovAverage A hA hCA u u).mono_left
    hfilter
  have hright := ((tendsto_integral_bilinear_steklovAverage D hD hCD u u).mono_left
    hfilter).add_const (((K : ℝ) / 2) * ∫ t, B (u t) (u t))
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [htest s hs]
  exact add_le_add_right
    (integral_mul_bilinear_diffQuot_le B hB hBpos (Lp.memLp u) hζ hζpos hζlip hs) _

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/Steklov.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Steklov.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exists_timeH1_steklovAverage
    {f : ℝ → X} (hf : MemLp f 2 volume) (h T : ℝ) :
    ∃ w : timeH1 X T,
      (∀ t ∈ Icc (0 : ℝ) T, w.toFun t = steklovAverage h f t) ∧
      w.deriv =ᵐ[timeMeasure T] (fun t => h⁻¹ • (f (t + h) - f t)) := by
  have hshift : MemLp (fun t => f (t + h)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume h)
  have hd : MemLp (fun t => h⁻¹ • (f (t + h) - f t)) 2 (timeMeasure T) :=
    ((hshift.sub hf).const_smul h⁻¹).restrict (Icc (0 : ℝ) T)
  let w : timeH1 X T := timeH1.mk (steklovAverage h f 0) (hd.toLp _)
  have hwderiv : w.deriv =ᵐ[timeMeasure T] (fun t => h⁻¹ • (f (t + h) - f t)) :=
    hd.coeFn_toLp
  refine ⟨w, ?_, hwderiv⟩
  intro t ht
  have hfint (a b : ℝ) : IntervalIntegrable f volume a b :=
    ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hsint (a b : ℝ) : IntervalIntegrable (fun s => f (s + h)) volume a b :=
    ((hshift.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hid : (∫ s in (0 : ℝ)..t, w.deriv s) =
      ∫ s in (0 : ℝ)..t, h⁻¹ • (f (s + h) - f s) := by
    apply intervalIntegral.integral_congr_ae
    apply ae_imp_of_ae_restrict
    exact hwderiv.filter_mono (ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)) le_rfl))
  rw [timeH1.toFun_apply, hid, intervalIntegral.integral_smul,
    intervalIntegral.integral_sub (hsint 0 t) (hfint 0 t),
    intervalIntegral.integral_comp_add_right]
  change steklovAverage h f 0 + h⁻¹ • ((∫ s in 0 + h..t + h, f s) -
    ∫ s in (0 : ℝ)..t, f s) = steklovAverage h f t
  unfold steklovAverage
  rw [zero_add, ← smul_add]
  congr 1
  rw [← add_sub_assoc, intervalIntegral.integral_add_adjacent_intervals
    (hfint 0 h) (hfint h (t + h))]
  exact intervalIntegral.integral_interval_sub_left (hfint 0 (t + h)) (hfint 0 t)

theorem exists_timeH1_steklovAverage_timeL2
    {T : ℝ} (u : timeL2 X T) (h : ℝ) :
    ∃ w : timeH1 X T,
      (∀ t ∈ Icc (0 : ℝ) T,
        w.toFun t = steklovAverage h ((Icc (0 : ℝ) T).indicator u) t) ∧
      w.deriv =ᵐ[timeMeasure T] (fun t => h⁻¹ •
        ((Icc (0 : ℝ) T).indicator u (t + h) - (Icc (0 : ℝ) T).indicator u t)) := by
  have hu : MemLp ((Icc (0 : ℝ) T).indicator (fun t => u t)) 2 volume :=
    (memLp_indicator_iff_restrict (f := fun t => u t) measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp u)
  exact exists_timeH1_steklovAverage hu h T

theorem steklovAverage_compLpL_timeL2 {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace X] [CompleteSpace Y]
    (L : X →L[ℝ] Y) {T : ℝ} (u : timeL2 X T) (h t : ℝ) :
    steklovAverage h ((Icc (0 : ℝ) T).indicator (L.compLpL 2 (timeMeasure T) u)) t =
      L (steklovAverage h ((Icc (0 : ℝ) T).indicator u) t) := by
  have hu : MemLp ((Icc (0 : ℝ) T).indicator (fun s => u s)) 2 volume :=
    (memLp_indicator_iff_restrict (f := fun s => u s) measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp u)
  have hL : ((Icc (0 : ℝ) T).indicator (L.compLpL 2 (timeMeasure T) u)) =ᵐ[volume]
      fun s => L ((Icc (0 : ℝ) T).indicator u s) := by
    have heq := L.coeFn_compLpL u
    change (L.compLpL 2 (timeMeasure T) u : ℝ → Y) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      (fun s => L (u s)) at heq
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at heq
    filter_upwards [heq] with s hs
    by_cases hsm : s ∈ Icc (0 : ℝ) T
    · simpa only [indicator_of_mem hsm] using hs hsm
    · simp only [indicator_of_notMem hsm, map_zero]
  rw [steklovAverage_congr_ae hL h t]
  exact steklovAverage_comp_continuousLinearMap L
    ((hu.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem steklovAverage_indicator_Icc_right_eq_zero
    (f : ℝ → X) (T : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    steklovAverage h ((Icc (0 : ℝ) T).indicator f) T = 0 := by
  unfold steklovAverage
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hh)]
  have hzero : (∫ s in Ioc T (T + h), (Icc (0 : ℝ) T).indicator f s) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs =>
      indicator_of_notMem (fun (hmem : s ∈ Icc (0 : ℝ) T) => (not_le.mpr hs.1) hmem.2) f
  rw [hzero, smul_zero]

theorem exists_timeH1_steklovAverage_timeL2_terminal_zero
    {T : ℝ} (hT : 0 ≤ T) (u : timeL2 X T) {h : ℝ} (hh : 0 ≤ h) :
    ∃ w : timeH1 X T,
      (∀ t ∈ Icc (0 : ℝ) T,
        w.toFun t = steklovAverage h ((Icc (0 : ℝ) T).indicator u) t) ∧
      w.deriv =ᵐ[timeMeasure T] (fun t => h⁻¹ •
        ((Icc (0 : ℝ) T).indicator u (t + h) - (Icc (0 : ℝ) T).indicator u t)) ∧
      w.toFun T = 0 := by
  obtain ⟨w, hw, hwd⟩ := exists_timeH1_steklovAverage_timeL2 u h
  exact ⟨w, hw, hwd, (hw T ⟨hT, le_rfl⟩).trans
    (steklovAverage_indicator_Icc_right_eq_zero u T hh)⟩

theorem ae_hasDerivWithinAt_steklovAverage [CompleteSpace X]
    {f : ℝ → X} (hf : MemLp f 2 volume) (h T : ℝ) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivWithinAt (steklovAverage h f) (h⁻¹ • (f (t + h) - f t)) (Icc (0 : ℝ) T) t := by
  obtain ⟨w, hw, hwd⟩ := exists_timeH1_steklovAverage hf h T
  filter_upwards [w.ae_hasDerivWithinAt_toFun, hwd, ae_restrict_mem measurableSet_Icc]
    with t ht hd htmem
  rw [hd] at ht
  exact ht.congr (fun s hs => (hw s hs).symm) (hw t htmem).symm

theorem ae_tendsto_steklovAverage [CompleteSpace X]
    {f : ℝ → X} (hf : LocallyIntegrable f volume) :
    ∀ᵐ t, Tendsto (fun h => steklovAverage h f t) (𝓝[≠] 0) (𝓝 (f t)) := by
  have hfint (a b : ℝ) : IntervalIntegrable f volume a b :=
    (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  filter_upwards [locallyIntegrable_ae_hasDerivAt_integral hf] with t ht
  have hlim := (ht 0).tendsto_slope_zero
  simpa only [intervalIntegral.integral_interval_sub_left
    (hfint 0 (t + _)) (hfint 0 t), steklovAverage] using hlim

theorem ae_tendsto_steklovAverage_timeL2 [CompleteSpace X]
    {T : ℝ} (u : timeL2 X T) :
    ∀ᵐ t ∂timeMeasure T,
      Tendsto (fun h => steklovAverage h ((Icc (0 : ℝ) T).indicator u) t)
        (𝓝[≠] 0) (𝓝 (u t)) := by
  have hu : MemLp ((Icc (0 : ℝ) T).indicator (fun t => u t)) 2 volume :=
    (memLp_indicator_iff_restrict (f := fun t => u t) measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp u)
  have hlim := ae_restrict_of_ae (s := Icc (0 : ℝ) T)
    (ae_tendsto_steklovAverage (hu.locallyIntegrable (by norm_num)))
  filter_upwards [hlim, ae_restrict_mem measurableSet_Icc] with t ht htmem
  simpa only [indicator_of_mem htmem] using ht

theorem exists_timeH1_cutoff_steklovAverage_timeL2 [CompleteSpace X]
    {T : ℝ}
    (hT : 0 ≤ T) (u : timeL2 X T) (h : ℝ) {ζ : ℝ → ℝ}
    (hζ : ContDiffOn ℝ 1 ζ (Icc (0 : ℝ) T)) (hζ0 : ζ 0 = 0) (hζT : ζ T = 0) :
    ∃ w : timeH1 X T,
      w.initial = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        w.toFun t = ζ t • steklovAverage h ((Icc (0 : ℝ) T).indicator u) t) ∧
      w.deriv =ᵐ[timeMeasure T] (fun t =>
        _root_.deriv ζ t • steklovAverage h ((Icc (0 : ℝ) T).indicator u) t +
          ζ t • (h⁻¹ • ((Icc (0 : ℝ) T).indicator u (t + h) -
            (Icc (0 : ℝ) T).indicator u t))) ∧
      w.toFun T = 0 := by
  obtain ⟨v, hv, hvd⟩ := exists_timeH1_steklovAverage_timeL2 u h
  let z := timeH1.ofContDiffOn hT ζ hζ
  have hz : ∀ t ∈ Icc (0 : ℝ) T, z.toFun t = ζ t := timeH1.toFun_ofContDiffOn hT ζ hζ
  have hzd : z.deriv =ᵐ[timeMeasure T] _root_.deriv ζ := timeH1.deriv_ofContDiffOn hT ζ hζ
  obtain ⟨w, hwi, hw, hwd⟩ := exists_timeH1_smul z v
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [hwi]
    change ζ 0 • v.initial = 0
    rw [hζ0, zero_smul]
  · intro t ht
    rw [hw t ht, hz t ht, hv t ht]
  · filter_upwards [hwd, hzd, hvd, ae_restrict_mem measurableSet_Icc] with t hwt hzt hvdt ht
    rw [hwt, hzt, hvdt, hz t ht, hv t ht]
  · rw [hw T ⟨hT, le_rfl⟩, hz T ⟨hT, le_rfl⟩, hζT, zero_smul]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] {T : ℝ}

def timeL2.zeroExtension (u : timeL2 X T) : Lp X 2 (volume : Measure ℝ) :=
  ((memLp_indicator_iff_restrict (f := fun t => u t) measurableSet_Icc.nullMeasurableSet).mpr
    (Lp.memLp u)).toLp _

theorem timeL2.coeFn_zeroExtension (u : timeL2 X T) :
    u.zeroExtension =ᵐ[volume] (Icc (0 : ℝ) T).indicator u := MemLp.coeFn_toLp _

@[simp] theorem timeL2.norm_zeroExtension (u : timeL2 X T) :
    ‖u.zeroExtension‖ = ‖u‖ := by
  rw [timeL2.zeroExtension, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
  rfl

variable [NormedSpace ℝ X]

@[simp] theorem timeL2.restrict_zeroExtension (u : timeL2 X T) :
    LpToLpRestrictCLM ℝ X ℝ volume 2 (Icc (0 : ℝ) T) u.zeroExtension = u := by
  apply Lp.ext
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Icc (0 : ℝ) T) u.zeroExtension,
    ae_restrict_of_ae u.coeFn_zeroExtension, ae_restrict_mem measurableSet_Icc] with t h₁ h₂ ht
  rw [h₁, h₂, indicator_of_mem ht]
  rfl

def timeL2.steklovAverage (h : ℝ) (u : timeL2 X T) : timeL2 X T :=
  LpToLpRestrictCLM ℝ X ℝ volume 2 (Icc (0 : ℝ) T) (Lp.steklovAverage h u.zeroExtension)

theorem timeL2.norm_steklovAverage_le (h : ℝ) (u : timeL2 X T) :
    ‖u.steklovAverage h‖ ≤ ‖u‖ := by
  calc
    ‖u.steklovAverage h‖ ≤ ‖Lp.steklovAverage h u.zeroExtension‖ :=
      norm_Lp_toLp_restrict_le _ _
    _ ≤ ‖u.zeroExtension‖ := Lp.norm_steklovAverage_le h _
    _ = ‖u‖ := u.norm_zeroExtension

variable [CompleteSpace X]

theorem timeL2.tendsto_steklovAverage (u : timeL2 X T) :
    Tendsto (fun h => u.steklovAverage h) (𝓝[≠] 0) (𝓝 u) := by
  have hc := (LpToLpRestrictCLM ℝ X ℝ volume 2 (Icc (0 : ℝ) T)).continuous.tendsto u.zeroExtension
  have h := hc.comp (Lp.tendsto_steklovAverage u.zeroExtension)
  rw [u.restrict_zeroExtension] at h
  exact h

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ}

theorem timeL2.coeFn_steklovAverage (h : ℝ) (u : timeL2 X T) :
    u.steklovAverage h =ᵐ[timeMeasure T]
      fun t => DifferentialGeometry.Analysis.Parabolic.TimeSobolev.steklovAverage h ((Icc (0 : ℝ) T).indicator u) t := by
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Icc (0 : ℝ) T)
    (Lp.steklovAverage h u.zeroExtension),
    ae_restrict_of_ae (Lp.coeFn_steklovAverage h u.zeroExtension)] with t hrestrict havg
  change (LpToLpRestrictCLM ℝ X ℝ volume 2 (Icc (0 : ℝ) T)
    (Lp.steklovAverage h u.zeroExtension)) t = _
  rw [hrestrict, havg]
  exact steklovAverage_congr_ae u.coeFn_zeroExtension h t

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {T h : ℝ}

theorem timeH1.toFunL2_eq_steklovAverage (u : timeL2 X T) (w : timeH1 X T)
    (hw : ∀ t ∈ Icc (0 : ℝ) T,
      w.toFun t = steklovAverage h ((Icc (0 : ℝ) T).indicator u) t) :
    w.toFunL2 = u.steklovAverage h := by
  apply Lp.ext
  filter_upwards [coeFn_ofContinuousOn w.continuousOn_toFun,
    timeL2.coeFn_steklovAverage h u, ae_restrict_mem measurableSet_Icc] with t hwt hut ht
  exact hwt.trans ((hw t ht).trans hut.symm)

theorem timeH1.norm_toFunL2_le_of_steklovAverage (u : timeL2 X T) (w : timeH1 X T)
    (hw : ∀ t ∈ Icc (0 : ℝ) T,
      w.toFun t = steklovAverage h ((Icc (0 : ℝ) T).indicator u) t) :
    ‖w.toFunL2‖ ≤ ‖u‖ := by
  rw [w.toFunL2_eq_steklovAverage u hw]
  exact u.norm_steklovAverage_le h

theorem tendsto_toFunL2_steklovAverage (u : timeL2 X T) (w : ℝ → timeH1 X T)
    (hw : ∀ h t, t ∈ Icc (0 : ℝ) T →
      (w h).toFun t = steklovAverage h ((Icc (0 : ℝ) T).indicator u) t) :
    Tendsto (fun h => (w h).toFunL2) (𝓝[≠] 0) (𝓝 u) := by
  have heq : (fun h => (w h).toFunL2) = (fun h => u.steklovAverage h) :=
    funext fun h => (w h).toFunL2_eq_steklovAverage u (hw h)
  rw [heq]
  exact u.tendsto_steklovAverage

theorem exists_timeH1_steklovAverage_timeL2_tendsto (u : timeL2 X T) :
    ∃ w : ℝ → timeH1 X T,
      (∀ h t, t ∈ Icc (0 : ℝ) T →
        (w h).toFun t = steklovAverage h ((Icc (0 : ℝ) T).indicator u) t) ∧
      (∀ h, (w h).deriv =ᵐ[timeMeasure T] (fun t => h⁻¹ •
        ((Icc (0 : ℝ) T).indicator u (t + h) - (Icc (0 : ℝ) T).indicator u t))) ∧
      (∀ h, ‖(w h).toFunL2‖ ≤ ‖u‖) ∧
      Tendsto (fun h => (w h).toFunL2) (𝓝[≠] 0) (𝓝 u) := by
  choose w hw hwd using exists_timeH1_steklovAverage_timeL2 u
  exact ⟨w, hw, hwd, fun h => (w h).norm_toFunL2_le_of_steklovAverage u (hw h),
    tendsto_toFunL2_steklovAverage u w hw⟩

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Steklov.lean ======
