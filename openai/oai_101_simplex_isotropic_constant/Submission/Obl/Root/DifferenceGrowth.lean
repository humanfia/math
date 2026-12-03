import Submission.Obl.Root.SubgradientGrowth

open Set MeasureTheory ProbabilityTheory InnerProductSpace

namespace Submission.Obl.Root

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Linear subgradient growth bounds every centered difference linearly at infinity. -/
theorem second_difference_linear_growth {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x y : E, (∀ z, φ x+inner ℝ y (z-x) ≤ φ z) → ‖y‖ ≤ K*(1+‖x‖))
    (h : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, φ (x+h)+φ (x-h)-2*φ x ≤ C*(1+‖x‖) := by
  let C := 2*K*(1+‖h‖)*‖h‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hφc : Continuous φ := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have hdiff := Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hc (volume : Measure E)
  have hplus := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hdiff
  have hminus := (measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae hdiff
  have hae : ∀ᵐ x ∂(volume : Measure E), φ (x+h)+φ (x-h)-2*φ x ≤ C*(1+‖x‖) := by
    filter_upwards [hplus,hminus] with x hxp hxm
    simp only [← sub_eq_add_neg] at hxm
    have hp := convex_gradient_tangent hc hxp x
    have hm := convex_gradient_tangent hc hxm x
    rw [show x-(x+h) = -h by abel, inner_neg_right] at hp
    rw [show x-(x-h) = h by abel] at hm
    have hδ : φ (x+h)+φ (x-h)-2*φ x ≤
        inner ℝ (gradient φ (x+h)-gradient φ (x-h)) h := by
      rw [inner_sub_left]
      linarith
    have hn := norm_sub_le (gradient φ (x+h)) (gradient φ (x-h))
    have hnp := hb (x+h) _ (convex_gradient_tangent hc hxp)
    have hnm := hb (x-h) _ (convex_gradient_tangent hc hxm)
    have hsum : ‖gradient φ (x+h)-gradient φ (x-h)‖ ≤ 2*K*(1+‖x‖+‖h‖) := by
      have hh1 := mul_le_mul_of_nonneg_left (norm_add_le x h) hK.le
      have hh2 := mul_le_mul_of_nonneg_left (norm_sub_le x h) hK.le
      nlinarith
    have hδ' := hδ.trans ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hsum (norm_nonneg h)))
    dsimp [C]
    nlinarith [norm_nonneg x, mul_nonneg (mul_nonneg hK.le (sq_nonneg ‖h‖)) (norm_nonneg x),
      mul_nonneg (mul_nonneg hK.le (norm_nonneg h)) (norm_nonneg x)]
  have hdense := (volume : Measure E).dense_of_ae hae
  have hclosed : IsClosed {x : E | φ (x+h)+φ (x-h)-2*φ x ≤ C*(1+‖x‖)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have he : {x : E | φ (x+h)+φ (x-h)-2*φ x ≤ C*(1+‖x‖)} = univ := by
    rw [← hclosed.closure_eq]
    exact hdense.closure_eq
  intro x
  change x ∈ {x : E | φ (x+h)+φ (x-h)-2*φ x ≤ C*(1+‖x‖)}
  rw [he]
  trivial

end Submission.Obl.Root
