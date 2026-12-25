import Mathlib

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.

# Finite barycentric envelopes

The finite configuration formula of (5.1), its variance identity, and the
Jensen sandwich of (5.3). The spatial slice is kept separate from time.
-/

open scoped BigOperators

namespace Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Values admitted in the finite barycentric envelope. -/
def barycentricValues (s : ℝ) (f : E → ℝ) (x : E) : Set ℝ :=
  {a | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
    (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧ ∑ i, θ i • y i = x ∧
      a = (∑ i, θ i * f (y i)) - (∑ i, θ i * ‖y i - x‖ ^ 2) / (2 * s)}

/-- The barycentric envelope of one spatial slice. -/
noncomputable def barycentricEnvelope (s : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  sSup (barycentricValues s f x)

/-- The global finite-configuration Jensen bound (5.2). -/
def JensenBound (κ : ℝ) (f : E → ℝ) : Prop :=
  ∀ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
    (∀ i, 0 < θ i) → ∑ i, θ i = 1 →
      (∑ i, θ i * f (y i)) - f (∑ i, θ i • y i) ≤
        κ * Real.sqrt (∑ i, θ i * ‖y i - ∑ j, θ j • y j‖ ^ 2)

lemma self_mem_barycentricValues (s : ℝ) (f : E → ℝ) (x : E) :
    f x ∈ barycentricValues s f x := by
  refine ⟨1, (fun _ => 1), (fun _ => x), (fun _ => zero_lt_one), ?_, ?_, ?_⟩ <;>
    simp

lemma barycentricValues_nonempty (s : ℝ) (f : E → ℝ) (x : E) :
    (barycentricValues s f x).Nonempty :=
  ⟨f x, self_mem_barycentricValues s f x⟩

lemma weighted_variance_nonneg {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E)
    (x : E) (hθ : ∀ i, 0 ≤ θ i) : 0 ≤ ∑ i, θ i * ‖y i - x‖ ^ 2 := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hθ i) (sq_nonneg _)

lemma weighted_sum_sub_mean {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E)
    (x : E) (hθ : ∑ i, θ i = 1) (hy : ∑ i, θ i • y i = x) :
    ∑ i, θ i • (y i - x) = 0 := by
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, hy, ← Finset.sum_smul, hθ, one_smul, sub_self]

lemma weighted_inner_mean {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E)
    (p x : E) (hy : ∑ i, θ i • y i = x) :
    ∑ i, θ i * inner ℝ p (y i) = inner ℝ p x := by
  rw [← hy, inner_sum]
  simp only [real_inner_smul_right]

lemma weighted_affine_mean {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E)
    (p x : E) (b : ℝ) (hθ : ∑ i, θ i = 1) (hy : ∑ i, θ i • y i = x) :
    ∑ i, θ i * (inner ℝ p (y i) + b) = inner ℝ p x + b := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, weighted_inner_mean θ y p x hy, ← Finset.sum_mul,
    hθ, one_mul]

/-- The weighted squared-distance decomposition about the barycenter. -/
lemma weighted_variance_identity {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E)
    (x b : E) (hθ : ∑ i, θ i = 1) (hy : ∑ i, θ i • y i = x) :
    ∑ i, θ i * ‖y i - b‖ ^ 2 =
      (∑ i, θ i * ‖y i - x‖ ^ 2) + ‖x - b‖ ^ 2 := by
  have hinner : ∑ i, θ i * inner ℝ (y i - x) (x - b) = 0 := by
    have h := congrArg (fun z : E => inner ℝ z (x - b))
      (weighted_sum_sub_mean θ y x hθ hy)
    simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using h
  calc
    ∑ i, θ i * ‖y i - b‖ ^ 2 =
        ∑ i, θ i * (‖y i - x‖ ^ 2 +
          2 * inner ℝ (y i - x) (x - b) + ‖x - b‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show y i - b = (y i - x) + (x - b) by abel, norm_add_sq_real]
    _ = (∑ i, θ i * ‖y i - x‖ ^ 2) + ‖x - b‖ ^ 2 := by
      simp_rw [mul_add, mul_left_comm (θ _) 2]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hinner, mul_zero, add_zero, ← Finset.sum_mul, hθ, one_mul]

lemma weighted_variance_eq_second_moment {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E)
    (x : E) (hθ : ∑ i, θ i = 1) (hy : ∑ i, θ i • y i = x) :
    ∑ i, θ i * ‖y i - x‖ ^ 2 = (∑ i, θ i * ‖y i‖ ^ 2) - ‖x‖ ^ 2 := by
  have h := weighted_variance_identity θ y x 0 hθ hy
  simp only [sub_zero] at h
  linarith

/-- The scalar completion of the square behind the Jensen sandwich. -/
lemma jensen_penalty_le {κ r s : ℝ} (hs : 0 < s) :
    κ * r - r ^ 2 / (2 * s) ≤ κ ^ 2 * s / 2 := by
  have hsq := sq_nonneg (r - κ * s)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2)).2
  have heq : (κ * r - r ^ 2 / (2 * s)) * 2 =
      (2 * κ * r * s - r ^ 2) / s := by field_simp <;> ring
  rw [heq]
  apply (div_le_iff₀ hs).2
  nlinarith

lemma barycentricValues_le_of_jensen {κ s : ℝ} {f : E → ℝ}
    (hs : 0 < s) (hf : JensenBound κ f) (x : E) :
    ∀ a ∈ barycentricValues s f x, a ≤ f x + κ ^ 2 * s / 2 := by
  rintro a ⟨n, θ, y, hpos, hsum, hmean, rfl⟩
  have hv : 0 ≤ ∑ i, θ i * ‖y i - x‖ ^ 2 :=
    weighted_variance_nonneg θ y x (fun i => (hpos i).le)
  have hj := hf n θ y hpos hsum
  rw [hmean] at hj
  have hp := jensen_penalty_le (κ := κ)
    (r := Real.sqrt (∑ i, θ i * ‖y i - x‖ ^ 2)) hs
  rw [Real.sq_sqrt hv] at hp
  linarith

lemma barycentricValues_bddAbove_of_jensen {κ s : ℝ} {f : E → ℝ}
    (hs : 0 < s) (hf : JensenBound κ f) (x : E) :
    BddAbove (barycentricValues s f x) :=
  ⟨f x + κ ^ 2 * s / 2, barycentricValues_le_of_jensen hs hf x⟩

lemma le_barycentricEnvelope {s : ℝ} {f : E → ℝ} {x : E}
    (hbounded : BddAbove (barycentricValues s f x)) :
    f x ≤ barycentricEnvelope s f x := by
  exact le_csSup hbounded (self_mem_barycentricValues s f x)

lemma barycentricEnvelope_le_of_jensen {κ s : ℝ} {f : E → ℝ}
    (hs : 0 < s) (hf : JensenBound κ f) (x : E) :
    barycentricEnvelope s f x ≤ f x + κ ^ 2 * s / 2 := by
  exact csSup_le (barycentricValues_nonempty s f x)
    (barycentricValues_le_of_jensen hs hf x)

/-- Formula (5.3). -/
lemma barycentricEnvelope_sandwich {κ s : ℝ} {f : E → ℝ}
    (hs : 0 < s) (hf : JensenBound κ f) (x : E) :
    f x ≤ barycentricEnvelope s f x ∧
      barycentricEnvelope s f x ≤ f x + κ ^ 2 * s / 2 :=
  ⟨le_barycentricEnvelope (barycentricValues_bddAbove_of_jensen hs hf x),
    barycentricEnvelope_le_of_jensen hs hf x⟩

/-- Equality in the sandwich forces the variance and the Jensen defect. -/
lemma extremal_configuration {κ s : ℝ} {f : E → ℝ}
    (hs : 0 < s) (hf : JensenBound κ f) {n : ℕ}
    (θ : Fin n → ℝ) (y : Fin n → E) (x : E)
    (hpos : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1)
    (hmean : ∑ i, θ i • y i = x)
    (hext : (∑ i, θ i * f (y i)) -
      (∑ i, θ i * ‖y i - x‖ ^ 2) / (2 * s) = f x + κ ^ 2 * s / 2) :
    Real.sqrt (∑ i, θ i * ‖y i - x‖ ^ 2) = κ * s ∧
      (∑ i, θ i * f (y i)) - f x = κ ^ 2 * s := by
  let r := Real.sqrt (∑ i, θ i * ‖y i - x‖ ^ 2)
  have hv : 0 ≤ ∑ i, θ i * ‖y i - x‖ ^ 2 :=
    weighted_variance_nonneg θ y x (fun i => (hpos i).le)
  have hr : r ^ 2 = ∑ i, θ i * ‖y i - x‖ ^ 2 := Real.sq_sqrt hv
  have hj := hf n θ y hpos hsum
  rw [hmean] at hj
  change (∑ i, θ i * f (y i)) - f x ≤ κ * r at hj
  have hext' : ((∑ i, θ i * f (y i)) - f x) * (2 * s) =
      r ^ 2 + κ ^ 2 * s ^ 2 := by
    rw [hr]
    field_simp at hext
    nlinarith
  have hsq : (r - κ * s) ^ 2 = 0 := by
    have hm := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 2 * s)
    nlinarith [sq_nonneg (r - κ * s)]
  have hrκ : r = κ * s := by nlinarith
  constructor
  · exact hrκ
  · rw [hrκ] at hext'
    nlinarith

end Submission.Obl.iharm_barycentric_regular
