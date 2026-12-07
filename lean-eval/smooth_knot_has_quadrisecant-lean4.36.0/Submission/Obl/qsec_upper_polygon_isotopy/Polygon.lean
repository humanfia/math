import Submission.Obl.qsec_upper_polygon_isotopy.Estimates

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant

namespace Submission.Obl.qsec_upper_polygon_isotopy

noncomputable def polygon (r : ℝ → Space) (δ w t : ℝ) : Space :=
  if t ≤ δ then chord r 0 δ t else
  if t ≤ w - δ then r t else
  if t ≤ w then chord r (w - δ) w t else chord r w period t

noncomputable def residue (t : ℝ) : ℝ := t - (⌊t / period⌋ : ℝ) * period

lemma residue_mem (t : ℝ) : residue t ∈ Set.Ico 0 period :=
  ⟨Int.sub_floor_div_mul_nonneg t period_pos, Int.sub_floor_div_mul_lt t period_pos⟩

lemma residue_periodic : Function.Periodic residue period := by
  intro t
  simp only [residue, add_div, div_self period_pos.ne', Int.floor_add_one,
    Int.cast_add, Int.cast_one]
  ring

lemma residue_eq {t : ℝ} (ht : t ∈ Set.Ico 0 period) : residue t = t := by
  have hf : ⌊t / period⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg ht.1 period_pos.le, (div_lt_one period_pos).mpr ht.2⟩
  simp [residue, hf]

lemma residue_period : residue period = 0 := by simp [residue, period_pos.ne']

lemma polygon_first (r : ℝ → Space) {δ w t : ℝ} (ht : t ≤ δ) :
    polygon r δ w t = chord r 0 δ t := by simp [polygon, ht]

lemma polygon_middle (r : ℝ → Space) {δ w t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Icc δ (w - δ)) : polygon r δ w t = r t := by
  by_cases h : t ≤ δ
  · have he : t = δ := le_antisymm h ht.1
    rw [polygon_first r h, he, chord_right r hδ.ne]
  · simp [polygon, h, ht.2]

lemma polygon_last_short (r : ℝ → Space) {δ w t : ℝ} (_hδ : 0 < δ)
    (hw : 2 * δ < w) (ht : t ∈ Set.Icc (w - δ) w) :
    polygon r δ w t = chord r (w - δ) w t := by
  have h : ¬ t ≤ δ := by linarith [ht.1]
  by_cases h' : t ≤ w - δ
  · have he : t = w - δ := le_antisymm h' ht.1
    rw [polygon, ite_eq_right h, ite_eq_left h', he, chord_left]
  · simp [polygon, h, h', ht.2]

lemma polygon_closing (r : ℝ → Space) {δ w t : ℝ} (hδ : 0 < δ)
    (hw : 2 * δ < w) (ht : w ≤ t) :
    polygon r δ w t = chord r w period t := by
  have h : ¬ t ≤ δ := by linarith
  have h' : ¬ t ≤ w - δ := by linarith
  by_cases h'' : t ≤ w
  · have he : t = w := le_antisymm h'' ht
    rw [polygon, ite_eq_right h, ite_eq_right h', ite_eq_left h'', he]
    rw [chord_right r (by linarith), chord_left]
  · simp [polygon, h, h', h'']

lemma polygon_error_on_period {r : ℝ → Space} (hr : Differentiable ℝ r)
    {M δ w : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hw : w = period - 2 * δ)
    (hsmall : δ < period / 4)
    (hd : ∀ x y : ℝ, ‖deriv r y - deriv r x‖ ≤ M * |y - x|) :
    IncrementBound (fun t => polygon r δ w t - r t) (2 * M * δ) 0 period := by
  have hδw : 2 * δ < w := by rw [hw]; linarith
  have hwT : w < period := by rw [hw]; linarith
  have h₁ : IncrementBound (fun t => polygon r δ w t - r t) (2 * M * δ) 0 δ := by
    apply ((chord_error_bound hr hM hd hδ).weaken (by nlinarith)).congr
    intro t ht
    rw [polygon_first r ht.2]
  have h₂ : IncrementBound (fun t => polygon r δ w t - r t) (2 * M * δ) δ (w - δ) := by
    intro x hx y hy hxy
    dsimp only
    rw [polygon_middle r hδ hx, polygon_middle r hδ hy]
    simp only [sub_self, norm_zero]
    positivity
  have h₃ : IncrementBound (fun t => polygon r δ w t - r t) (2 * M * δ) (w - δ) w := by
    apply ((chord_error_bound hr hM hd (show w - δ < w by linarith)).weaken
      (by nlinarith)).congr
    intro t ht
    rw [polygon_last_short r hδ hδw ht]
  have h₄ : IncrementBound (fun t => polygon r δ w t - r t) (2 * M * δ) w period := by
    apply ((chord_error_bound hr hM hd hwT).weaken (by rw [hw]; nlinarith)).congr
    intro t ht
    rw [polygon_closing r hδ hδw ht.1]
  exact ((h₁.glue hδ.le (by linarith) h₂).glue (by linarith) (by linarith) h₃).glue
    (by linarith) hwT.le h₄

lemma polygon_periodic_error {r : ℝ → Space} (hr : Differentiable ℝ r)
    (hp : Function.Periodic r period)
    {M δ w : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hw : w = period - 2 * δ)
    (hsmall : δ < period / 4)
    (hd : ∀ x y : ℝ, ‖deriv r y - deriv r x‖ ≤ M * |y - x|) :
    let f := fun t => polygon r δ w (residue t)
    Function.Periodic f period ∧ Continuous f ∧
      ∀ x y : ℝ, ‖(f y - r y) - (f x - r x)‖ ≤ (2 * M * δ) * |y - x| := by
  let f := fun t => polygon r δ w (residue t)
  have hfp : Function.Periodic f period := by intro t; dsimp [f]; rw [residue_periodic t]
  have herror : Function.Periodic (fun t => f t - r t) period := by
    intro t; dsimp only; rw [hfp t, hp t]
  have hperiod : polygon r δ w period = polygon r δ w 0 := by
    rw [polygon_closing r hδ (by rw [hw]; linarith) (by rw [hw]; linarith),
      chord_right r (by rw [hw]; linarith), polygon_first r hδ.le, chord_left]
    simpa using hp 0
  have hon : IncrementBound (fun t => f t - r t) (2 * M * δ) 0 period := by
    apply (polygon_error_on_period hr hM hδ hw hsmall hd).congr
    intro t ht
    dsimp [f]
    rcases ht.2.lt_or_eq with htT | rfl
    · rw [residue_eq ⟨ht.1, htT⟩]
    · rw [residue_period, hperiod]
  have hb := periodic_increment_bound period_pos (by positivity) herror hon
  refine ⟨hfp, ?_, hb⟩
  have hc := (continuous_of_increment_bound (by positivity) hb).add hr.continuous
  convert hc using 1
  funext t
  exact (sub_add_cancel (f t) (r t)).symm

lemma polygon_shift_formula {r : ℝ → Space} (hp : Function.Periodic r period)
    (δ a b q : ℝ) :
    polygon (fun t => r (a + t)) δ (b - a) q =
      (if q ≤ δ then r a + (q / δ) • (r (a + δ) - r a) else
       if q ≤ b - a - δ then r (a + q) else
       if q ≤ b - a then r (b - δ) + ((q - (b - a - δ)) / δ) • (r b - r (b - δ)) else
       r b + ((q - (b - a)) / (period - (b - a))) • (r a - r b)) := by
  simp only [polygon, chord, add_zero, sub_zero,
    show a + (b - a - δ) = b - δ by ring,
    show a + (b - a) = b by ring,
    show b - a - (b - a - δ) = δ by ring, hp a]

end Submission.Obl.qsec_upper_polygon_isotopy
