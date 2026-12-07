import Mathlib

/-!
# A smooth reparametrization of `[0, T)` by `[0, ∞)`

`φ s = T (1 - e^{-s})` maps `[0, ∞)` into `[0, T)`, with smooth inverse
`ψ t = -log (1 - t / T)` on `(-∞, T)`.
-/

open Set
open scoped ContDiff

namespace Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

/-- The reparametrization `[0, ∞) → [0, T)`. -/
noncomputable def reparam (T s : ℝ) : ℝ := T * (1 - Real.exp (-s))

/-- Its inverse `[0, T) → [0, ∞)`. -/
noncomputable def unparam (T t : ℝ) : ℝ := -Real.log (1 - t / T)

lemma reparam_contDiff (T : ℝ) : ContDiff ℝ ∞ (reparam T) :=
  contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg))

lemma reparam_mem {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) : reparam T s ∈ Ico 0 T := by
  have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 < Real.exp (-s) := Real.exp_pos _
  constructor
  · exact mul_nonneg hT.le (by linarith)
  · unfold reparam; nlinarith

lemma unparam_contDiffOn {T : ℝ} (hT : 0 < T) : ContDiffOn ℝ ∞ (unparam T) (Iio T) := by
  apply ContDiffOn.neg
  apply ContDiffOn.log (contDiffOn_const.sub (contDiffOn_id.div_const T))
  intro t ht
  have : t / T < 1 := (div_lt_one hT).mpr ht
  simp only [id]
  linarith

lemma unparam_nonneg {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Ico 0 T) : 0 ≤ unparam T t := by
  have h1 : 0 ≤ t / T := div_nonneg ht.1 hT.le
  have h2 : t / T < 1 := (div_lt_one hT).mpr ht.2
  unfold unparam
  have := Real.log_nonpos (by linarith : 0 ≤ 1 - t / T) (by linarith)
  linarith

lemma reparam_unparam {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t < T) :
    reparam T (unparam T t) = t := by
  have h2 : t / T < 1 := (div_lt_one hT).mpr ht
  unfold reparam unparam
  rw [neg_neg, Real.exp_log (by linarith)]
  field_simp
  ring

end Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
