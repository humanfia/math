import Submission.Obl.Root.LipschitzSupport

/-! Centered second differences control supporting slopes without prior differentiability. -/

open Set
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.FiniteDifferenceSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A centered second-difference bound gives a quadratic upper tangent at every
supporting vector, without a differentiability assumption. -/
theorem upper_tangent_of_second_difference {f : E → ℝ} {L : ℝ}
    (hδ : ∀ x h, f (x+h)+f (x-h)-2*f x ≤ L*‖h‖^2)
    {x p : E} (hp : ∀ z, f x+inner ℝ p (z-x) ≤ f z) (h : E) :
    f (x+h) ≤ f x+inner ℝ p h+L*‖h‖^2 := by
  have hminus := hp (x-h)
  have he : (x-h)-x = -h := by abel
  rw [he, inner_neg_right] at hminus
  linarith [hδ x h]

/-- An upper quadratic tangent estimate gives a quantitative monotonicity
inequality between any two supporting vectors. -/
theorem supporting_vectors_cocoercive {f : E → ℝ} {L : ℝ} (hL : 0 < L)
    {x y p q : E}
    (hp : ∀ z, f x+inner ℝ p (z-x) ≤ f z)
    (hq : ∀ z, f y+inner ℝ q (z-y) ≤ f z)
    (hup : ∀ h, f (x+h) ≤ f x+inner ℝ p h+L*‖h‖^2)
    (huq : ∀ h, f (y+h) ≤ f y+inner ℝ q h+L*‖h‖^2) :
    ‖p-q‖^2 ≤ 2*L*inner ℝ (p-q) (x-y) := by
  let h : E := (2*L)⁻¹ • (q-p)
  have h1 := (hq (x+h)).trans (hup h)
  have h2 := (hp (y+(-h))).trans (huq (-h))
  have he1 : x+h-y = (x-y)+h := by abel
  have he2 : y+(-h)-x = -(x-y)-h := by abel
  rw [he1, inner_add_right] at h1
  rw [he2, inner_sub_right, inner_neg_right, inner_neg_right, norm_neg] at h2
  have hsum : 2*inner ℝ (q-p) h - 2*L*‖h‖^2 ≤ inner ℝ (q-p) (y-x) := by
    have hxy : y-x = -(x-y) := by abel
    rw [hxy, inner_neg_right, inner_sub_left, inner_sub_left]
    linarith
  have hopt : 2*inner ℝ (q-p) h - 2*L*‖h‖^2 = ‖q-p‖^2/(2*L) := by
    dsimp only [h]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr (mul_pos (by norm_num) hL)).le]
    field_simp
    ring
  rw [hopt, div_le_iff₀ (mul_pos (by norm_num) hL)] at hsum
  have he : inner ℝ (q-p) (y-x) = inner ℝ (p-q) (x-y) := by
    rw [← neg_sub p q, ← neg_sub x y, inner_neg_left, inner_neg_right, neg_neg]
  simpa only [norm_sub_rev q p, he, mul_comm] using hsum

/-- The supporting relation is Lipschitz under a global centered second-difference bound. -/
theorem supporting_vectors_lipschitz {f : E → ℝ} {L : ℝ} (hL : 0 < L)
    (hδ : ∀ x h, f (x+h)+f (x-h)-2*f x ≤ L*‖h‖^2)
    {x y p q : E}
    (hp : ∀ z, f x+inner ℝ p (z-x) ≤ f z)
    (hq : ∀ z, f y+inner ℝ q (z-y) ≤ f z) :
    ‖p-q‖ ≤ (2*L)*‖x-y‖ := by
  have hh := supporting_vectors_cocoercive hL hp hq
    (upper_tangent_of_second_difference hδ hp) (upper_tangent_of_second_difference hδ hq)
  have hb := real_inner_le_norm (p-q) (x-y)
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*L by positivity)
  by_cases hz : p=q
  · simp only [hz, sub_self, norm_zero]
    positivity
  have hn : 0 < ‖p-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  apply (mul_le_mul_iff_right₀ hn).mp
  nlinarith

/-- A finite continuous potential with a dense supporting relation and bounded
centered differences is C1 with a Lipschitz gradient. -/
theorem contDiff_of_second_difference [CompleteSpace E]
    {f : E → ℝ} (hf : Continuous f) {L : ℝ} (hL : 0 < L)
    (hδ : ∀ x h, f (x+h)+f (x-h)-2*f x ≤ L*‖h‖^2)
    {Γ : Set (E × E)} (hd : Dense (Prod.fst '' Γ))
    (hs : ∀ p ∈ Γ, ∀ z, f p.1+inner ℝ p.2 (z-p.1) ≤ f z) :
    ContDiff ℝ 1 f ∧ LipschitzWith (Real.toNNReal (2*L)) (gradient f) ∧
      ∀ p ∈ Γ, gradient f p.1 = p.2 := by
  apply Submission.Obl.Root.LipschitzSupport.contDiff_of_lipschitz_support hd ?_ hf hs
  intro p hp q hq
  simpa only [Real.coe_toNNReal (2*L) (by positivity)] using
    supporting_vectors_lipschitz hL hδ (hs p hp) (hs q hq)

end Submission.Obl.Root.FiniteDifferenceSupport
