import ChallengeDeps
import Submission.Helpers
import Submission.Obl.cauchy_psd
import Submission.Obl.kernel_quadratic_integral
open Imo2021P2

namespace Submission

/-- The sign identity for one pair: if `u = e * |u|` and `v = f * |v|` with
`e, f ∈ {1, -1}`, then `√|u+v| - √|u-v| = e * f * (√(|u|+|v|) - √||u|-|v||)`. -/
lemma kernel_sign_identity (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (e f : ℝ)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) :
    Real.sqrt |e*A + f*B| - Real.sqrt |e*A - f*B|
      = e * f * (Real.sqrt (A + B) - Real.sqrt |A - B|) := by
  have hAB : |A + B| = A + B := abs_of_nonneg (add_nonneg hA hB)
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · simp only [one_mul]
    rw [hAB]
  · simp only [one_mul, neg_one_mul]
    rw [show A + -B = A - B by ring, show A - -B = A + B by ring, hAB]
    ring
  · simp only [one_mul, neg_one_mul]
    rw [show -A + B = -(A - B) by ring, show -A - B = -(A + B) by ring, abs_neg,
        abs_neg, hAB]
    ring
  · simp only [mul_neg, neg_mul, one_mul]
    rw [show -A + -B = -(A + B) by ring, show -A - -B = -(A - B) by ring, abs_neg,
        abs_neg, hAB]
    ring

/-- The sign identity in the form used in the glue. -/
lemma kernel_sign_identity' (u v : ℝ) (e f : ℝ) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hu : u = e * |u|) (hv : v = f * |v|) :
    Real.sqrt |u + v| - Real.sqrt |u - v|
      = e * f * (Real.sqrt (|u| + |v|) - Real.sqrt |(|u| - |v|)|) := by
  have h := kernel_sign_identity (|u|) (|v|) (abs_nonneg _) (abs_nonneg _) e f he hf
  rw [← hu, ← hv] at h
  exact h

theorem imo2021_p2 (n : ℕ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, √|x i - x j| ≤ ∑ i, ∑ j, √|x i + x j| := by
  -- magnitudes and signs of the `x i`
  set a : Fin n → ℝ := fun i => |x i| with ha
  set sg : Fin n → ℝ := fun i => if x i < 0 then (-1:ℝ) else 1 with hsg
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i => abs_nonneg (x i)
  have hsg_cases : ∀ i, sg i = 1 ∨ sg i = -1 := by
    intro i
    simp only [hsg]
    split_ifs with h
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx_eq : ∀ i, x i = sg i * |x i| := by
    intro i
    simp only [hsg]
    split_ifs with h
    · rw [neg_one_mul, abs_of_neg h]
      ring
    · rw [one_mul, abs_of_nonneg (not_lt.mp h)]
  -- Step 1: the pointwise sign reduction
  have hkey : ∀ i j, Real.sqrt |x i + x j| - Real.sqrt |x i - x j| =
      sg i * sg j * (Real.sqrt (a i + a j) - Real.sqrt |a i - a j|) := by
    intro i j
    have h := kernel_sign_identity' (x i) (x j) (sg i) (sg j) (hsg_cases i) (hsg_cases j)
      (hx_eq i) (hx_eq j)
    simpa only [ha] using h
  have hsum : ∑ i, ∑ j, (Real.sqrt |x i + x j| - Real.sqrt |x i - x j|)
      = ∑ i, ∑ j, sg i * sg j * (Real.sqrt (a i + a j) - Real.sqrt |a i - a j|) := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    exact hkey i j
  -- Step 2: the layer-cake identity for the quadratic form of the kernel
  have hchain : ∑ i, ∑ j, sg i * sg j * (Real.sqrt (a i + a j) - Real.sqrt |a i - a j|)
      = ∫ t : ℝ in Set.Ioi 0,
          ∑ i, ∑ j, if t < a i ∧ t < a j then sg i * sg j / Real.sqrt ((a i - t) + (a j - t)) else 0 :=
    kernel_quadratic_integral n a sg ha_nonneg
  -- Step 3: the integrand is pointwise nonnegative by the Cauchy-kernel PSD lemma
  have hint_nonneg : 0 ≤ ∫ t : ℝ in Set.Ioi 0,
      ∑ i, ∑ j, if t < a i ∧ t < a j then sg i * sg j / Real.sqrt ((a i - t) + (a j - t)) else 0 := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro t _
    have hfilter : ∑ i, ∑ j, (if t < a i ∧ t < a j then sg i * sg j / Real.sqrt ((a i - t) + (a j - t)) else 0)
        = ∑ i ∈ Finset.univ.filter (fun i => t < a i), ∑ j ∈ Finset.univ.filter (fun j => t < a j),
            sg i * sg j / Real.sqrt ((a i - t) + (a j - t)) := by
      have step1 : (∑ i, ∑ j, if t < a i ∧ t < a j then sg i * sg j / Real.sqrt ((a i - t) + (a j - t)) else 0)
          = ∑ i, if t < a i then (∑ j, if t < a j then sg i * sg j / Real.sqrt ((a i - t) + (a j - t)) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : t < a i
        · simp [hi]
        · simp [hi]
      rw [step1]
      simp only [← Finset.sum_filter]
    rw [hfilter]
    apply cauchy_psd n (Finset.univ.filter (fun i => t < a i)) (fun i => a i - t) sg
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    linarith
  -- Step 4: put the pieces together
  have hfinal : ∑ i, ∑ j, (Real.sqrt |x i + x j| - Real.sqrt |x i - x j|) ≥ 0 := by
    rw [hsum, hchain]
    exact hint_nonneg
  have hsplit : ∑ i, ∑ j, (Real.sqrt |x i + x j| - Real.sqrt |x i - x j|)
      = ∑ i, ∑ j, Real.sqrt |x i + x j| - ∑ i, ∑ j, Real.sqrt |x i - x j| := by
    simp only [Finset.sum_sub_distrib]
  rw [hsplit] at hfinal
  linarith

end Submission
