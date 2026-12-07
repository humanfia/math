import Mathlib

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Set

/-- A primitive of the time-dependent coefficient gives the integrating factor
for a scalar differential inequality on the whole nonnegative time axis. -/
lemma growth_of_primitive {q q' a A : ℝ → ℝ}
    (hA : ∀ t ∈ Ici 0, HasDerivWithinAt A (a t) (Ici 0) t)
    (hA0 : A 0 = 0)
    (hq : ∀ t ∈ Ici 0, HasDerivWithinAt q (q' t) (Ici 0) t)
    (hle : ∀ t ∈ Ici 0, q' t ≤ a t * q t) :
    ∀ t ∈ Ici 0, q t ≤ Real.exp (A t) * q 0 := by
  let f := fun t => Real.exp (-A t) * q t
  have hf (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivWithinAt f (Real.exp (-A t) * (q' t - a t * q t)) (Ici 0) t := by
    convert ((hA t ht).neg.exp.mul (hq t ht)) using 1
    dsimp [f]
    ring
  have hmono : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hf t ht).continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hle t (interior_subset ht)))
  intro t ht
  have h := hmono (mem_Ici.mpr le_rfl) ht ht
  dsimp [f] at h
  rw [hA0, neg_zero, Real.exp_zero, one_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (A t)).le
  simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] using h'

/-- A bounded primitive of a coefficient bounding the absolute derivative gives
uniform comparison with the initial value. -/
lemma comparison_of_bounded_primitive {q q' a A : ℝ → ℝ} {K : ℝ}
    (hA : ∀ t ∈ Ici 0, HasDerivWithinAt A (a t) (Ici 0) t)
    (hA0 : A 0 = 0) (hbound : ∀ t ∈ Ici 0, A t ≤ K)
    (hq0 : 0 ≤ q 0)
    (hq : ∀ t ∈ Ici 0, HasDerivWithinAt q (q' t) (Ici 0) t)
    (hle : ∀ t ∈ Ici 0, |q' t| ≤ a t * q t) :
    ∀ t ∈ Ici 0, (Real.exp K)⁻¹ * q 0 ≤ q t ∧ q t ≤ Real.exp K * q 0 := by
  have upper := growth_of_primitive hA hA0 hq
    (fun t ht => (le_abs_self _).trans (hle t ht))
  have lower := growth_of_primitive (q := fun t => -q t) (q' := fun t => -q' t)
    (a := fun t => -a t) (A := fun t => -A t)
    (fun t ht => (hA t ht).neg) (by simp [hA0])
    (fun t ht => (hq t ht).neg) (fun t ht => by
      simpa only [neg_mul_neg] using (neg_le_abs _).trans (hle t ht))
  intro t ht
  constructor
  · have hl : Real.exp (-A t) * q 0 ≤ q t := by
      have h := lower t ht
      simpa only [mul_neg, neg_le_neg_iff] using h
    calc
      (Real.exp K)⁻¹ * q 0 = Real.exp (-K) * q 0 := by rw [Real.exp_neg]
      _ ≤ Real.exp (-A t) * q 0 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hbound t ht))) hq0
      _ ≤ q t := hl
  · exact (upper t ht).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hbound t ht)) hq0)

/-- Exponential decay of the relative rate gives a uniform comparison factor
`exp (K / μ)`, even on the infinite time interval. -/
lemma exponential_rate_comparison {q q' : ℝ → ℝ} {K μ : ℝ}
    (hK : 0 ≤ K) (hμ : 0 < μ) (hq0 : 0 ≤ q 0)
    (hq : ∀ t ∈ Ici 0, HasDerivWithinAt q (q' t) (Ici 0) t)
    (hle : ∀ t ∈ Ici 0, |q' t| ≤ K * Real.exp (-μ * t) * q t) :
    ∀ t ∈ Ici 0,
      (Real.exp (K / μ))⁻¹ * q 0 ≤ q t ∧ q t ≤ Real.exp (K / μ) * q 0 := by
  let A : ℝ → ℝ := fun t => K / μ * (1 - Real.exp (-μ * t))
  have hA : ∀ t ∈ Ici 0,
      HasDerivWithinAt A (K * Real.exp (-μ * t)) (Ici 0) t := by
    intro t ht
    have hd := (((hasDerivAt_id t).const_mul (-μ)).exp.const_sub 1).const_mul (K / μ)
    convert hd.hasDerivWithinAt using 1 <;> dsimp [A] <;> field_simp
  apply comparison_of_bounded_primitive hA (by simp [A]) ?_ hq0 hq hle
  intro t ht
  dsimp [A]
  exact mul_le_of_le_one_right (div_nonneg hK hμ.le)
    (sub_le_self _ (Real.exp_pos _).le)

lemma value_le_initial_of_exponential_derivative {f f' : ℝ → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ)
    (hf : ∀ t ≥ 1, HasDerivAt f (f' t) t)
    (hb : ∀ t ≥ 1, f' t ≤ B*Real.exp (-δ*t)) :
    ∀ t ≥ 1, f t ≤ f 1+B/δ := by
  let A : ℝ → ℝ := fun t => B/δ*(1-Real.exp (-δ*t))
  have hA (t : ℝ) : HasDerivAt A (B*Real.exp (-δ*t)) t := by
    have h := (((hasDerivAt_id t).const_mul (-δ)).exp.const_sub 1).const_mul (B/δ)
    convert h using 1 <;> dsimp [A] <;> field_simp
  have hmono : AntitoneOn (fun t => f t-A t) (Ici 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (fun t ht => ((hf t ht).sub (hA t)).continuousAt.continuousWithinAt)
      (fun t ht => ((hf t (interior_subset ht)).sub (hA t)).hasDerivWithinAt)
    intro t ht
    exact sub_nonpos.mpr (hb t (interior_subset ht))
  have hA₁ : 0 ≤ A 1 := by
    have he : Real.exp (-δ*1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (div_nonneg hB hδ.le) (sub_nonneg.mpr he)
  intro t ht
  have hh := hmono (mem_Ici.mpr le_rfl) ht ht
  have hAt : A t ≤ B/δ :=
    mul_le_of_le_one_right (div_nonneg hB hδ.le) (sub_le_self _ (Real.exp_pos _).le)
  linarith

/-- An exponentially decaying absolute time derivative has finite total variation. -/
lemma bounded_of_exponential_derivative {f f' : ℝ → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ)
    (hf : ∀ t ≥ 1, HasDerivAt f (f' t) t)
    (hb : ∀ t ≥ 1, |f' t| ≤ B*Real.exp (-δ*t)) :
    ∀ t ≥ 1, |f t| ≤ |f 1|+B/δ := by
  have hu := value_le_initial_of_exponential_derivative hB hδ hf
    (fun t ht => (le_abs_self _).trans (hb t ht))
  have hl := value_le_initial_of_exponential_derivative hB hδ
    (fun t ht => (hf t ht).neg) (fun t ht => (neg_le_abs _).trans (hb t ht))
  simp only [Pi.neg_apply] at hl
  intro t ht
  rw [abs_le]
  constructor <;> linarith [hu t ht,hl t ht,le_abs_self (f 1),neg_le_abs (f 1)]

lemma bounded_on_positive_of_exponential_derivative {f f' : ℝ → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ)
    (hf : ∀ t > 0, HasDerivAt f (f' t) t)
    (hb : ∀ t > 0, |f' t| ≤ B*Real.exp (-δ*t)) :
    ∀ t > 0, |f t| ≤ |f 1|+B/δ := by
  let A : ℝ → ℝ := fun t => B/δ*(1-Real.exp (-δ*t))
  have hA (t : ℝ) : HasDerivAt A (B*Real.exp (-δ*t)) t := by
    have h := (((hasDerivAt_id t).const_mul (-δ)).exp.const_sub 1).const_mul (B/δ)
    convert h using 1 <;> dsimp [A] <;> field_simp
  have hmono : AntitoneOn (fun t => f t-A t) (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun t ht => ((hf t ht).sub (hA t)).continuousAt.continuousWithinAt)
      (fun t ht => ((hf t (interior_subset ht)).sub (hA t)).hasDerivWithinAt)
    intro t ht
    exact sub_nonpos.mpr ((le_abs_self _).trans (hb t (interior_subset ht)))
  have hmono' : AntitoneOn (fun t => -f t-A t) (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun t ht => ((hf t ht).neg.sub (hA t)).continuousAt.continuousWithinAt)
      (fun t ht => ((hf t (interior_subset ht)).neg.sub (hA t)).hasDerivWithinAt)
    intro t ht
    exact sub_nonpos.mpr ((neg_le_abs _).trans (hb t (interior_subset ht)))
  have hAn (t : ℝ) (ht : 0 < t) : 0 ≤ A t := by
    have he : Real.exp (-δ*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_nonneg (div_nonneg hB hδ.le) (sub_nonneg.mpr he)
  have hAb (t : ℝ) : A t ≤ B/δ :=
    mul_le_of_le_one_right (div_nonneg hB hδ.le) (sub_le_self _ (Real.exp_pos _).le)
  intro t ht
  rw [abs_le]
  rcases le_total 1 t with h | h
  · have hu := hmono (by norm_num : (1 : ℝ) ∈ Ioi 0) ht h
    have hl := hmono' (by norm_num : (1 : ℝ) ∈ Ioi 0) ht h
    constructor <;> linarith [hAn 1 zero_lt_one,hAb t,le_abs_self (f 1),neg_le_abs (f 1)]
  · have hu := hmono ht (by norm_num : (1 : ℝ) ∈ Ioi 0) h
    have hl := hmono' ht (by norm_num : (1 : ℝ) ∈ Ioi 0) h
    constructor <;> linarith [hAn t ht,hAb 1,le_abs_self (f 1),neg_le_abs (f 1)]

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
