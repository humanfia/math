import Submission.Obl.iharm_jensen_extremizing_sequence.Definitions

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma eq_zero_of_abs_inner_bounded (p : E) (B : ℝ)
    (h : ∀ x : E, |inner ℝ p x| ≤ B) : p = 0 := by
  by_contra hp
  have hn : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hh := h (((|B| + 1) / ‖p‖ ^ 2) • p)
  rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn,
    abs_of_pos (by positivity : 0 < |B| + 1)] at hh
  linarith [le_abs_self B]

lemma constant_of_bounded_midpoint (p : ℝ → E) {B : ℝ}
    (hm : ∀ s t, p (midpoint ℝ s t) = midpoint ℝ (p s) (p t))
    (hb : ∀ t, ‖p t - p 0‖ ≤ B) : ∀ t, p t = p 0 := by
  let g : ℝ → E := fun t => p t - p 0
  have hg0 : g 0 = 0 := sub_self _
  have hgm : ∀ s t, g (midpoint ℝ s t) = midpoint ℝ (g s) (g t) := by
    intro s t
    change p (midpoint ℝ s t) - p 0 = midpoint ℝ (p s - p 0) (p t - p 0)
    rw [hm]
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  let M := AddMonoidHom.ofMapMidpoint ℝ ℝ g hg0 hgm
  intro t
  have hz : M t = 0 := by
    by_contra hne
    have hpos : 0 < ‖M t‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (B / ‖M t‖)
    have hh := hb (n • t)
    change ‖M (n • t)‖ ≤ B at hh
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)] at hh
    have hn' := (div_lt_iff₀ hpos).mp hn
    nlinarith
  exact sub_eq_zero.mp hz

end Submission.Obl.iharm_jensen_extremizing_sequence
