import Mathlib

open Set

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

/-- A positive scalar lower bound is preserved by a positive quadratic reaction. -/
theorem positive_scalar_barrier {a b d c₀ : ℝ} {c c' : ℝ → ℝ}
    (hd : 0 < d) (hc₀ : 0 < c₀) (hc : ContinuousOn c (Icc a b))
    (hc' : ∀ t ∈ Ico a b, HasDerivWithinAt c (c' t) (Ici t) t)
    (hreact : ∀ t ∈ Ico a b, d * (c t) ^ 2 ≤ c' t)
    (hinit : c₀ ≤ c a) : ∀ t ∈ Icc a b, c₀ ≤ c t := by
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun t => -c t) (f' := fun t => -c' t)
    (B := fun _ => -c₀) (B' := fun _ => 0) hc.neg
    (fun t ht => (hc' t ht).neg) (neg_le_neg hinit)
    (fun _ => hasDerivAt_const _ _) (by
      intro t ht heq
      have he : c t = c₀ := neg_injective heq
      have hr := hreact t ht
      rw [he] at hr
      have hp : 0 < d * c₀ ^ 2 := mul_pos hd (sq_pos_of_pos hc₀)
      linarith)
  intro t ht
  exact neg_le_neg_iff.mp (h ht)

/-- The spectral gap between the scalar and defect reactions preserves a
subquadratic power bound for the squared curvature defect. -/
theorem power_barrier_invariant {a b A B d p ε : ℝ}
    {c c' N N' : ℝ → ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (hp : 0 < p) (hp₂ : p ≤ 2)
    (hgap : A + B * ε < p * d)
    (hc : ContinuousOn c (Icc a b)) (hN : ContinuousOn N (Icc a b))
    (hc' : ∀ t ∈ Ico a b, HasDerivWithinAt c (c' t) (Ici t) t)
    (hN' : ∀ t ∈ Ico a b, HasDerivWithinAt N (N' t) (Ici t) t)
    (hclow : ∀ t ∈ Icc a b, 1 ≤ c t)
    (hcReact : ∀ t ∈ Ico a b, d * (c t) ^ 2 ≤ c' t)
    (hNReact : ∀ t ∈ Ico a b,
      N' t ≤ A * c t * N t + B * N t * Real.sqrt (N t))
    (hinit : N a ≤ ε ^ 2 * (c a) ^ p) :
    ∀ t ∈ Icc a b, N t ≤ ε ^ 2 * (c t) ^ p := by
  have hcpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < c t := lt_of_lt_of_le zero_lt_one (hclow t ht)
  apply image_le_of_deriv_right_lt_deriv_boundary' hN hN' hinit
    ((hc.rpow_const (fun t ht => Or.inl (ne_of_gt (hcpos t ht)))).const_mul (ε ^ 2))
    (fun t ht => ((hc' t ht).rpow_const
      (Or.inl (ne_of_gt (hcpos t ⟨ht.1, ht.2.le⟩)))).const_mul (ε ^ 2))
  intro t ht hboundary
  have hct := hcpos t ⟨ht.1, ht.2.le⟩
  have hpowpos : 0 < (c t) ^ p := Real.rpow_pos_of_pos hct _
  have hNt : 0 < N t := by rw [hboundary]; exact mul_pos (sq_pos_of_pos hε) hpowpos
  have hpowle : (c t) ^ p ≤ (c t) ^ (2 : ℕ) := by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le (hclow t ⟨ht.1, ht.2.le⟩) hp₂
  have hNle : N t ≤ (ε * c t) ^ 2 := by
    rw [hboundary, mul_pow]
    exact mul_le_mul_of_nonneg_left hpowle (sq_nonneg ε)
  have hsqrt : Real.sqrt (N t) ≤ ε * c t := by
    have hs := Real.sq_sqrt hNt.le
    have hεct := mul_pos hε hct
    nlinarith [Real.sqrt_nonneg (N t)]
  have hupper : N' t ≤ (A + B * ε) * c t * N t := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hB hNt.le)
    have hreact := hNReact t ht
    nlinarith only [hmul, hreact]
  have hlower : p * d * c t * N t ≤ ε ^ 2 * (c' t * p * (c t) ^ (p - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left (hcReact t ht)
      (show 0 ≤ ε ^ 2 * p * (c t) ^ (p - 1) by positivity)
    calc
      _ = (ε ^ 2 * p * (c t) ^ (p - 1)) * (d * (c t) ^ 2) := by
        rw [hboundary, Real.rpow_sub_one (ne_of_gt hct)]
        field_simp
        <;> ring
      _ ≤ (ε ^ 2 * p * (c t) ^ (p - 1)) * c' t := hmul
      _ = _ := by ring
  exact (hupper.trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hgap hct) hNt)).trans_le hlower

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
