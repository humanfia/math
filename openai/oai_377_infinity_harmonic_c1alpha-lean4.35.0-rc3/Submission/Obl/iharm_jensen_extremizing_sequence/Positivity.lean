import Submission.Obl.iharm_jensen_extremizing_sequence.Midpoint
import Submission.Obl.iharm_constant_slope_comparison.Reflection

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma exists_positive_defect_of_nonaffine_slice {C0 : ℝ} {v : E × ℝ → ℝ}
    (hv : Fitted C0 v) (t : ℝ)
    (hna : ¬ ∃ (p : E) (c : ℝ), ∀ x, v (x, t) = inner ℝ p x + c) :
    ∃ w : E × ℝ → ℝ, Fitted C0 w ∧ ∃ (s : ℝ) (n : ℕ)
      (θ : Fin n → ℝ) (y : Fin n → E),
      (∀ i, 0 < θ i) ∧ (∑ i, θ i) = 1 ∧ 0 < defect w s θ y := by
  obtain ⟨n, θ, y, hθ, hsum, hD⟩ :=
    exists_nonzero_defect_of_nonaffine_slice v hv.1 t hna
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · let w : E × ℝ → ℝ := fun z => -v (z.1, -z.2)
    have hw : Fitted C0 w :=
      Submission.Obl.iharm_constant_slope_comparison.admissible_time_reverse_neg hv
    refine ⟨w, hw, -t, n, θ, y, hθ, hsum, ?_⟩
    have he : defect w (-t) θ y = -defect v t θ y := by
      simp [defect, w, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [he]
    exact neg_pos.mpr hneg
  · exact ⟨v, hv, t, n, θ, y, hθ, hsum, hpos⟩

lemma exists_positive_defect_of_slice_rigidity {C0 : ℝ} {v : E × ℝ → ℝ}
    (hv : Fitted C0 v)
    (hrigid : (∀ t, ∃ p : E, ∀ x, v (x, t) = inner ℝ p x + v (0, t)) →
      ∃ (p : E) (q c : ℝ), ∀ x t, v (x, t) = inner ℝ p x + q * t + c)
    (hna : ¬ ∃ (p : E) (q c : ℝ), ∀ x t, v (x, t) = inner ℝ p x + q * t + c) :
    ∃ w : E × ℝ → ℝ, Fitted C0 w ∧ ∃ (s : ℝ) (n : ℕ)
      (θ : Fin n → ℝ) (y : Fin n → E),
      (∀ i, 0 < θ i) ∧ (∑ i, θ i) = 1 ∧ 0 < defect w s θ y := by
  classical
  have hex : ∃ t, ¬ ∃ (p : E) (c : ℝ), ∀ x, v (x, t) = inner ℝ p x + c := by
    by_contra h
    push Not at h
    apply hna
    apply hrigid
    intro t
    obtain ⟨p, c, he⟩ := h t
    refine ⟨p, fun x => ?_⟩
    have h0 : v (0, t) = c := by simpa using he 0
    rw [he x, h0]
  obtain ⟨t, ht⟩ := hex
  exact exists_positive_defect_of_nonaffine_slice hv t ht

end Submission.Obl.iharm_jensen_extremizing_sequence
