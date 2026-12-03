import Submission.Obl.iharm_barycentric_regular.Barycentric
open scoped BigOperators
/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 Supporting affine majorants and their equality cases for finite envelopes. -/

namespace Submission.Obl.iharm_barycentric_regular
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma weighted_eq_of_le_of_sum_eq {n : ℕ} (θ a : Fin n → ℝ) (b : ℝ)
    (hpos : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1)
    (hle : ∀ i, a i ≤ b) (heq : ∑ i, θ i * a i = b) : ∀ i, a i = b := by
  have hz : ∑ i, θ i * (b - a i) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, heq, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (hpos i).le (sub_nonneg.mpr (hle i)))).1 hz
  intro i
  have hi := hall i (Finset.mem_univ i)
  have hzero : b - a i = 0 := (mul_eq_zero.mp hi).resolve_left (hpos i).ne'
  linarith

lemma jensenBound_affine (p : E) (b : ℝ) : JensenBound 0 (fun y => inner ℝ p y + b) := by
  intro n θ y hpos hsum
  rw [weighted_affine_mean θ y p _ b hsum rfl]
  simp

lemma jensenBound_add_affine {κ : ℝ} {f : E → ℝ} (hf : JensenBound κ f)
    (p : E) (b : ℝ) : JensenBound κ (fun y => f y + inner ℝ p y + b) := by
  intro n θ y hpos hsum
  have h := hf n θ y hpos hsum
  have heq : (∑ i, θ i * (f (y i) + inner ℝ p (y i) + b)) =
      (∑ i, θ i * f (y i)) + inner ℝ p (∑ i, θ i • y i) + b := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      weighted_inner_mean θ y p _ rfl, ← Finset.sum_mul, hsum, one_mul]
  rw [heq]
  linarith

lemma barycentricEnvelope_affine {s : ℝ} (hs : 0 < s) (p x : E) (b : ℝ) :
    barycentricEnvelope s (fun y => inner ℝ p y + b) x = inner ℝ p x + b := by
  have h := barycentricEnvelope_sandwich hs (jensenBound_affine p b) x
  have hupper : barycentricEnvelope s (fun y => inner ℝ p y + b) x ≤ inner ℝ p x + b := by
    simpa using h.2
  exact le_antisymm hupper h.1

lemma barycentricValues_le_of_majorant {s : ℝ} (f : E → ℝ) (x p : E) (a : ℝ)
    (hf : ∀ y, f y - ‖y‖ ^ 2 / (2 * s) - inner ℝ p (y - x) ≤ a) :
    ∀ z ∈ barycentricValues s f x, z ≤ a + ‖x‖ ^ 2 / (2 * s) := by
  rintro z ⟨n, θ, y, hpos, hsum, hmean, rfl⟩
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hf (y i)) (hpos i).le)
  have hi : ∑ i, θ i * inner ℝ p (y i - x) = 0 := by
    simpa only [inner_zero_right] using
      weighted_inner_mean θ (fun i => y i - x) p 0
        (weighted_sum_sub_mean θ y x hsum hmean)
  simp_rw [mul_sub, ← mul_div_assoc] at h
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hi, sub_zero,
    ← Finset.sum_div, ← Finset.sum_mul, hsum, one_mul] at h
  rw [weighted_variance_eq_second_moment θ y x hsum hmean, sub_div]
  linarith

lemma barycentricEnvelope_le_of_majorant {s : ℝ} (f : E → ℝ) (x p : E) (a : ℝ)
    (hf : ∀ y, f y - ‖y‖ ^ 2 / (2 * s) - inner ℝ p (y - x) ≤ a) :
    barycentricEnvelope s f x ≤ a + ‖x‖ ^ 2 / (2 * s) := by
  exact csSup_le (barycentricValues_nonempty s f x)
    (barycentricValues_le_of_majorant f x p a hf)

/-- A positive attaining configuration is supported on the equality set of a majorant. -/
lemma attaining_points_saturate_majorant {s : ℝ} (f : E → ℝ) (x p : E) (a : ℝ)
    (hf : ∀ y, f y - ‖y‖ ^ 2 / (2 * s) - inner ℝ p (y - x) ≤ a)
    {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E)
    (hpos : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1)
    (hmean : ∑ i, θ i • y i = x)
    (heq : (∑ i, θ i * f (y i)) -
      (∑ i, θ i * ‖y i - x‖ ^ 2) / (2 * s) = a + ‖x‖ ^ 2 / (2 * s)) :
    ∀ i, f (y i) - ‖y i‖ ^ 2 / (2 * s) - inner ℝ p (y i - x) = a := by
  apply weighted_eq_of_le_of_sum_eq θ _ a hpos hsum (fun i => hf (y i))
  have hi : ∑ i, θ i * inner ℝ p (y i - x) = 0 := by
    simpa only [inner_zero_right] using
      weighted_inner_mean θ (fun i => y i - x) p 0
        (weighted_sum_sub_mean θ y x hsum hmean)
  simp_rw [mul_sub, ← mul_div_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hi, sub_zero, ← Finset.sum_div]
  rw [weighted_variance_eq_second_moment θ y x hsum hmean, sub_div] at heq
  linarith

/-- Completing the square identifies a supporting slope with a forward-envelope center. -/
lemma supporting_paraboloid_completion {s : ℝ} (hs : s ≠ 0) (f : E → ℝ) (y p : E) :
    f y - ‖y‖ ^ 2 / (2 * s) - inner ℝ p y =
      f y - ‖y + s • p‖ ^ 2 / (2 * s) + s * ‖p‖ ^ 2 / 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm y p,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

end Submission.Obl.iharm_barycentric_regular
