-- Adapted from this LOT tree, o058/x0145 at b6e84b7, TimeDifferences.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LinearCylinder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Uniform bounds for time differences of cylinder fields -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Filter MeasureTheory intervalIntegral Real
open scoped Topology NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ X] in
theorem QuarterBound.mono {f : ℝ → X} {a b : ℝ} (hf : QuarterBound f a) (hab : a ≤ b) :
    QuarterBound f b :=
  ⟨hf.cont,fun t => (hf.size t).trans hab,fun s t ht => (hf.incr s t ht).trans
    (mul_le_mul_of_nonneg_right hab (by positivity))⟩

omit [NormedSpace ℝ X] in
theorem QuarterBound.shift {f : ℝ → X} {a : ℝ} (hf : QuarterBound f a) (h : ℝ) :
    QuarterBound (fun t => f (t+h)) a := by
  refine ⟨hf.cont.comp (continuous_id.add continuous_const),fun t => hf.size (t+h),?_⟩
  intro s t ht
  simpa only [add_sub_add_right_eq_sub] using hf.incr (s+h) (t+h) (by simpa only [add_sub_add_right_eq_sub] using ht)

omit [NormedSpace ℝ X] in
theorem QuarterBound.neg {f : ℝ → X} {a : ℝ} (hf : QuarterBound f a) :
    QuarterBound (fun t => -f t) a := by
  refine ⟨hf.cont.neg,fun t => by simpa only [norm_neg] using hf.size t,?_⟩
  intro s t ht
  rw [neg_sub_neg,norm_sub_rev]
  exact hf.incr s t ht

omit [NormedSpace ℝ X] in
theorem QuarterBound.add {f g : ℝ → X} {a b : ℝ} (hf : QuarterBound f a) (hg : QuarterBound g b) :
    QuarterBound (fun t => f t+g t) (a+b) := by
  refine ⟨hf.cont.add hg.cont,fun t => (norm_add_le _ _).trans (add_le_add (hf.size t) (hg.size t)),?_⟩
  intro s t ht
  rw [show f s + g s - (f t + g t) = f s-f t + (g s-g t) by abel,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.incr s t ht) (hg.incr s t ht))

theorem QuarterBound.map {f : ℝ → X} {a : ℝ} (hf : QuarterBound f a) (L : X →L[ℝ] Y) :
    QuarterBound (fun t => L (f t)) (‖L‖*a) := by
  refine ⟨L.continuous.comp hf.cont,fun t => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.size t) (norm_nonneg _)),?_⟩
  intro s t ht
  rw [← L.map_sub,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.incr s t ht) (norm_nonneg _))

theorem QuarterBound.apply {K : ℝ → X →L[ℝ] Y} {f : ℝ → X} {a b : ℝ}
    (hK : QuarterBound K a) (hf : QuarterBound f b) :
    QuarterBound (fun t => K t (f t)) (2*a*b) := by
  have ha := hK.nonneg
  have hb := hf.nonneg
  refine ⟨hK.cont.clm_apply hf.cont,fun t => ?_,?_⟩
  · have h := ((K t).le_opNorm _).trans (mul_le_mul (hK.size t) (hf.size t) (norm_nonneg _) ha)
    nlinarith only [h,mul_nonneg ha hb]
  intro s t ht
  have a' := ((K s-K t).le_opNorm (f s)).trans
    (mul_le_mul (hK.incr s t ht) (hf.size s) (norm_nonneg _) (by positivity))
  have b' := ((K t).le_opNorm (f s-f t)).trans (mul_le_mul (hK.size t)
    (hf.incr s t ht) (norm_nonneg _) ha)
  rw [show K s (f s)-K t (f t) = (K s-K t) (f s)+K t (f s-f t) by simp [sub_apply,map_sub]]
  exact (norm_add_le _ _).trans ((add_le_add a' b').trans_eq (by ring))

omit [NormedSpace ℝ X] in
theorem QuarterBound.of_lipschitz {f : ℝ → X} {a : ℝ} (hf : ∀ t, ‖f t‖ ≤ a)
    {k : ℝ≥0} (hl : LipschitzWith k f) : QuarterBound f (max a k) := by
  refine ⟨hl.continuous,fun t => (hf t).trans (le_max_left ..),?_⟩
  intro s t ht
  have h : ‖f s-f t‖ ≤ (k:ℝ)*|s-t| := by simpa only [dist_eq_norm,Real.norm_eq_abs] using hl.dist_le_mul s t
  apply h.trans (mul_le_mul (le_max_right ..) _ (abs_nonneg _) (le_max_of_le_right k.coe_nonneg))
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg (s-t)) ht
    (show (1/4:ℝ) ≤ 1 by norm_num) (by norm_num)

/-- The forward time difference, normalized by its step. -/
def difference (h : ℝ) (u : ℝ → X) (t : ℝ) : X := h⁻¹ • (u (t+h)-u t)

theorem difference_continuous {u : ℝ → X} (hu : Continuous u) (h : ℝ) : Continuous (difference h u) :=
  ((hu.comp (continuous_id.add continuous_const)).sub hu).const_smul _

theorem map_difference (J : X →L[ℝ] Y) (h : ℝ) (u : ℝ → X) (t : ℝ) :
    J (difference h u t) = difference h (fun s => J (u s)) t := by simp only [difference,map_smul,map_sub]

theorem difference_deriv {u v : ℝ → X} (hu : ∀ t, HasDerivAt u (v t) t) (h t : ℝ) :
    HasDerivAt (difference h u) (difference h v t) t := by
  have hs : HasDerivAt (fun s => u (s+h)) (v (t+h)) t := by
    simpa only [Function.comp_def,id_eq,one_smul] using (hu (t+h)).scomp t ((hasDerivAt_id t).add_const h)
  exact (hs.sub (hu t)).const_smul _

theorem difference_add (h : ℝ) (u v : ℝ → X) (t : ℝ) :
    difference h (fun s => u s+v s) t = difference h u t + difference h v t := by
  simp only [difference,smul_sub,smul_add]
  abel

theorem difference_neg (h : ℝ) (u : ℝ → X) (t : ℝ) :
    difference h (fun s => -u s) t = -difference h u t := by
  simp only [difference,smul_sub,neg_sub_neg,neg_sub]

theorem difference_average [CompleteSpace X] {u v : ℝ → X} (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : Continuous v) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    difference h u t = ∫ s in (0:ℝ)..1, v (t+s*h) := by
  have hc : Continuous (fun s : ℝ => v (t+s*h)) := hv.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hd (s : ℝ) : HasDerivAt (fun r => u (t+r*h)) (h • v (t+s*h)) s := by
    simpa only [Function.comp_def,id_eq,one_mul] using (hu (t+s*h)).scomp s (((hasDerivAt_id s).mul_const h).const_add t)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => hd s) ((hc.const_smul h).intervalIntegrable ..)
  simp only [one_mul,zero_mul,add_zero,intervalIntegral.integral_smul] at eq
  rw [difference,← eq,inv_smul_smul₀ hh]

theorem QuarterBound.of_derivative_difference [CompleteSpace X] {u v : ℝ → X} {a : ℝ} (hv : QuarterBound v a)
    (hu : ∀ t, HasDerivAt u (v t) t) {h : ℝ} (hh : h ≠ 0) : QuarterBound (difference h u) a := by
  have hc (t : ℝ) : Continuous (fun s : ℝ => v (t+s*h)) := hv.cont.comp (continuous_const.add (continuous_id.mul continuous_const))
  refine ⟨difference_continuous (continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt) h,fun t => ?_,?_⟩
  · rw [difference_average hu hv.cont hh]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (fun s _ => hv.size (t+s*h))
  intro s t ht
  rw [difference_average hu hv.cont hh,difference_average hu hv.cont hh,
    ← intervalIntegral.integral_sub ((hc s).intervalIntegrable ..) ((hc t).intervalIntegrable ..)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := a*|s-t|^(1/4:ℝ)) _).trans_eq (by simp)
  intro w _
  simpa only [add_sub_add_right_eq_sub] using hv.incr (s+w*h) (t+w*h) (by simpa only [add_sub_add_right_eq_sub] using ht)

theorem QuarterBound.difference_error [CompleteSpace X] {u v : ℝ → X} {a : ℝ} (hv : QuarterBound v a)
    (hu : ∀ t, HasDerivAt u (v t) t) {h : ℝ} (hh : h ≠ 0) (h1 : |h| ≤ 1) (t : ℝ) :
    ‖difference h u t-v t‖ ≤ a*|h|^(1/4:ℝ) := by
  have hc : Continuous (fun s : ℝ => v (t+s*h)) := hv.cont.comp (continuous_const.add (continuous_id.mul continuous_const))
  rw [difference_average hu hv.cont hh,show v t = ∫ _ in (0:ℝ)..1, v t by simp,
    ← intervalIntegral.integral_sub (hc.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := a*|h|^(1/4:ℝ)) _).trans_eq (by simp)
  intro s hs
  rw [uIoc_of_le zero_le_one] at hs
  have hst : |(t+s*h)-t| ≤ |h| := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2
  exact (hv.incr _ _ (hst.trans h1)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hst (by norm_num)) hv.nonneg)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
