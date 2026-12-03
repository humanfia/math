import Submission.Obl.iharm_quadratic_envelopes_limit.Growth

/-!
# Growth bounds for the fitted envelopes

The logarithmic box bound `|u (y, t)| ≤ G * K * (1 + log K) ^ 2` (on `‖y‖, |t| ≤ K`, `K ≥ 2`)
is subquadratic. Hence, at every fixed time and centre, a quadratic penalty `‖y - y₀‖² / (2ℓ)`
dominates `u`, which bounds the objectives of the quadratic envelopes `P`, `M` and of the
barycentric envelope `C`.
-/

namespace Submission.Obl.iharm_fitted_envelope_covariance

/-- The logarithmic growth profile is eventually below any multiple of `K ^ 2`. -/
theorem log_growth_le_eps_sq (G ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 2 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → G * K * (1 + Real.log K) ^ 2 ≤ ε * K ^ 2 := by
  obtain ⟨K₀, hK₀, _, hbound⟩ :=
    Submission.Obl.iharm_quadratic_envelopes_limit.growth_quadratic_tail G 2 ε hε
  exact ⟨K₀, hK₀, hbound⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- Under the logarithmic box bound, `u` is subquadratic in space at every fixed time. -/
theorem growth_eps_sq_bound (u : E × ℝ → ℝ) (G : ℝ)
    (hgrowth : ∀ (K : ℝ), 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |u (y, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    (t ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ y : E, |u (y, t)| ≤ ε * ‖y‖ ^ 2 + B := by
  obtain ⟨K₀, hK₀2, hK₀⟩ := log_growth_le_eps_sq G ε hε
  set K₁ := max K₀ |t| with hK₁
  have hK₁2 : 2 ≤ K₁ := le_trans hK₀2 (le_max_left _ _)
  refine ⟨G * K₁ * (1 + Real.log K₁) ^ 2, fun y => ?_⟩
  rcases le_or_gt ‖y‖ K₁ with hy | hy
  · have := hgrowth K₁ hK₁2 y t hy (le_max_right _ _)
    have : 0 ≤ ε * ‖y‖ ^ 2 := by positivity
    linarith
  · have hyt : |t| ≤ ‖y‖ := le_trans (le_max_right _ _) hy.le
    have hy0 : K₀ ≤ ‖y‖ := le_trans (le_max_left _ _) hy.le
    have h1 := hgrowth ‖y‖ (le_trans hK₁2 hy.le) y t le_rfl hyt
    have h2 := hK₀ ‖y‖ hy0
    have h3 : 0 ≤ G * K₁ * (1 + Real.log K₁) ^ 2 :=
      le_trans (abs_nonneg _) (hgrowth K₁ hK₁2 0 t (by simpa using by linarith) (le_max_right _ _))
    linarith

/-- Under the logarithmic box bound, a quadratic penalty `‖y - y₀‖ ^ 2 / (2 * ℓ)` dominates `u`
at every fixed time, up to a constant. -/
theorem growth_sq_bound (u : E × ℝ → ℝ) (G : ℝ)
    (hgrowth : ∀ (K : ℝ), 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |u (y, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    (t : ℝ) (y₀ : E) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ B : ℝ, ∀ y : E, |u (y, t)| ≤ ‖y - y₀‖ ^ 2 / (2 * ℓ) + B := by
  obtain ⟨B, hB⟩ := growth_eps_sq_bound u G hgrowth t (1 / (4 * ℓ)) (by positivity)
  refine ⟨B + ‖y₀‖ ^ 2 / (2 * ℓ), fun y => ?_⟩
  have htri : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by
    simpa using norm_add_le (y - y₀) y₀
  have hsq : ‖y‖ ^ 2 ≤ 2 * ‖y - y₀‖ ^ 2 + 2 * ‖y₀‖ ^ 2 := by
    nlinarith [norm_nonneg y, norm_nonneg (y - y₀), norm_nonneg y₀, sq_nonneg (‖y - y₀‖ - ‖y₀‖)]
  have hq : 1 / (4 * ℓ) * ‖y‖ ^ 2 ≤ ‖y - y₀‖ ^ 2 / (2 * ℓ) + ‖y₀‖ ^ 2 / (2 * ℓ) := by
    calc 1 / (4 * ℓ) * ‖y‖ ^ 2 ≤ 1 / (4 * ℓ) * (2 * ‖y - y₀‖ ^ 2 + 2 * ‖y₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ‖y - y₀‖ ^ 2 / (2 * ℓ) + ‖y₀‖ ^ 2 / (2 * ℓ) := by
          field_simp
          ring
  linarith [hB y]

/-- The objective of the forward quadratic envelope `P` is bounded above. -/
theorem bddAbove_P_obj (u : E × ℝ → ℝ) (G : ℝ)
    (hgrowth : ∀ (K : ℝ), 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |u (y, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    (t : ℝ) (y₀ : E) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    BddAbove (Set.range fun y : E => u (y, t) - ‖y - y₀‖ ^ 2 / (2 * ℓ)) := by
  obtain ⟨B, hB⟩ := growth_sq_bound u G hgrowth t y₀ ℓ hℓ
  refine ⟨B, ?_⟩
  rintro _ ⟨y, rfl⟩
  have := hB y
  have := le_abs_self (u (y, t))
  dsimp only
  linarith

/-- The objective of the backward quadratic envelope `M` is bounded below. -/
theorem bddBelow_M_obj (u : E × ℝ → ℝ) (G : ℝ)
    (hgrowth : ∀ (K : ℝ), 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |u (y, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    (t : ℝ) (y₀ : E) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    BddBelow (Set.range fun y : E => u (y, t) + ‖y - y₀‖ ^ 2 / (2 * ℓ)) := by
  obtain ⟨B, hB⟩ := growth_sq_bound u G hgrowth t y₀ ℓ hℓ
  refine ⟨-B, ?_⟩
  rintro _ ⟨y, rfl⟩
  have := hB y
  have := neg_abs_le (u (y, t))
  dsimp only
  linarith

/-- The objective of the barycentric envelope `C` is bounded above (the barycentre condition is
not even needed). -/
theorem bddAbove_C_obj [NormedSpace ℝ E] (u : E × ℝ → ℝ) (G : ℝ)
    (hgrowth : ∀ (K : ℝ), 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |u (y, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    (t : ℝ) (y₀ : E) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    BddAbove {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧
      Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = y₀ ∧
      s = Finset.univ.sum (fun i => θ i * u (y i, t)) -
        Finset.univ.sum (fun i => θ i * ‖y i - y₀‖ ^ 2) / (2 * ℓ)} := by
  obtain ⟨B, hB⟩ := growth_sq_bound u G hgrowth t y₀ ℓ hℓ
  refine ⟨B, ?_⟩
  rintro _ ⟨n, θ, y, hθ, hsum, -, rfl⟩
  have hsplit : Finset.univ.sum (fun i => θ i * u (y i, t)) -
      Finset.univ.sum (fun i => θ i * ‖y i - y₀‖ ^ 2) / (2 * ℓ) =
      Finset.univ.sum (fun i => θ i * (u (y i, t) - ‖y i - y₀‖ ^ 2 / (2 * ℓ))) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit]
  calc Finset.univ.sum (fun i => θ i * (u (y i, t) - ‖y i - y₀‖ ^ 2 / (2 * ℓ)))
      ≤ Finset.univ.sum (fun i => θ i * B) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hθ i).le
        linarith [hB (y i), le_abs_self (u (y i, t))]
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

end Submission.Obl.iharm_fitted_envelope_covariance
