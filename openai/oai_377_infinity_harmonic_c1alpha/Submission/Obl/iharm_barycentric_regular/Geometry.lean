import Submission.Obl.iharm_barycentric_regular.Barycentric
open scoped BigOperators
namespace Submission.Obl.iharm_barycentric_regular

lemma weighted_reverse_triangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, 0 ≤ θ i) (u v : Fin n → E) :
    (Real.sqrt (∑ i, θ i * ‖u i‖ ^ 2) -
      Real.sqrt (∑ i, θ i * ‖v i‖ ^ 2)) ^ 2 ≤
      ∑ i, θ i * ‖u i - v i‖ ^ 2 := by
  let U : PiLp 2 (fun _ : Fin n => E) := WithLp.toLp 2 (fun i => Real.sqrt (θ i) • u i)
  let V : PiLp 2 (fun _ : Fin n => E) := WithLp.toLp 2 (fun i => Real.sqrt (θ i) • v i)
  have hnorm (w : Fin n → E) :
      ‖(WithLp.toLp 2 (fun i => Real.sqrt (θ i) • w i) : PiLp 2 (fun _ : Fin n => E))‖ ^ 2 =
        ∑ i, θ i * ‖w i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hθ i)]
  have hu : Real.sqrt (∑ i, θ i * ‖u i‖ ^ 2) = ‖U‖ := by
    rw [← hnorm u, Real.sqrt_sq (norm_nonneg _)]
  have hv : Real.sqrt (∑ i, θ i * ‖v i‖ ^ 2) = ‖V‖ := by
    rw [← hnorm v, Real.sqrt_sq (norm_nonneg _)]
  have huv : ‖U - V‖ ^ 2 = ∑ i, θ i * ‖u i - v i‖ ^ 2 := by
    convert hnorm (fun i => u i - v i) using 2
    congr 1
    apply (WithLp.ext_iff 2).2
    funext i
    simp [U, V, smul_sub]
  rw [hu, hv, ← huv]
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (abs_norm_sub_norm_le U V)


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal variance decomposition and the weighted reverse triangle inequality. -/
lemma weighted_displacement_lower {n : ℕ} (θ : Fin n → ℝ) (y z : Fin n → E)
    (x b : E) (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1)
    (hy : ∑ i, θ i • y i = x) (hz : ∑ i, θ i • z i = b) :
    ‖b - x‖ ^ 2 +
      (Real.sqrt (∑ i, θ i * ‖z i - b‖ ^ 2) -
        Real.sqrt (∑ i, θ i * ‖y i - x‖ ^ 2)) ^ 2 ≤
      ∑ i, θ i * ‖z i - y i‖ ^ 2 := by
  have hmean : ∑ i, θ i • (z i - y i) = b - x := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, hz, hy]
  have hdecomp := weighted_variance_identity θ (fun i => z i - y i) (b - x) 0 hsum hmean
  simp only [sub_zero] at hdecomp
  have hrev := weighted_reverse_triangle θ hθ (fun i => z i - b) (fun i => y i - x)
  have heq : (∑ i, θ i * ‖z i - b - (y i - x)‖ ^ 2) =
      ∑ i, θ i * ‖z i - y i - (b - x)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    abel
  rw [heq] at hrev
  linarith

/-- The finite forward-competitor estimate in the slope argument of Proposition 5.4. -/
lemma extremal_competitor_estimate {κ ℓ : ℝ} {f g : E → ℝ}
    (hℓ : 0 < ℓ) (hf : JensenBound κ f) {n : ℕ}
    (θ : Fin n → ℝ) (y z : Fin n → E) (x b : E)
    (hpos : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1)
    (hy : ∑ i, θ i • y i = x) (hz : ∑ i, θ i • z i = b)
    (hext : (∑ i, θ i * g (y i)) - g x =
      κ * Real.sqrt (∑ i, θ i * ‖y i - x‖ ^ 2)) :
    (∑ i, θ i * (f (z i) - g (y i) - ‖z i - y i‖ ^ 2 / (2 * ℓ))) ≤
      f b - g x - ‖b - x‖ ^ 2 / (2 * ℓ) + κ ^ 2 * ℓ / 2 := by
  have hj := hf n θ z hpos hsum
  rw [hz] at hj
  have hdisp := weighted_displacement_lower θ y z x b (fun i => (hpos i).le) hsum hy hz
  have hcost : (‖b - x‖ ^ 2 +
      (Real.sqrt (∑ i, θ i * ‖z i - b‖ ^ 2) -
        Real.sqrt (∑ i, θ i * ‖y i - x‖ ^ 2)) ^ 2) / (2 * ℓ) ≤
      (∑ i, θ i * ‖z i - y i‖ ^ 2) / (2 * ℓ) :=
    div_le_div_of_nonneg_right hdisp (by positivity)
  have hpen := jensen_penalty_le (κ := κ)
    (r := Real.sqrt (∑ i, θ i * ‖z i - b‖ ^ 2) -
      Real.sqrt (∑ i, θ i * ‖y i - x‖ ^ 2)) hℓ
  simp_rw [mul_sub, ← mul_div_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [add_div] at hcost
  nlinarith

end Submission.Obl.iharm_barycentric_regular
