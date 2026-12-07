import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace Submission.Obl.Quartic__amplify_subsampling

/-- The finite Grover average has a bounded oscillatory remainder. -/
theorem grover_sum_identity (θ : ℝ) (M : ℕ) :
    4 * Real.sin (2 * θ) * (∑ l ∈ Finset.range M,
      Real.sin ((2 * (l : ℝ) + 1) * θ) ^ 2) =
        2 * (M : ℝ) * Real.sin (2 * θ) - Real.sin (4 * (M : ℝ) * θ) := by
  have hc : ∀ l : ℕ, Real.cos (4 * θ * l + 2 * θ) =
      1 - 2 * Real.sin ((2 * (l : ℝ) + 1) * θ) ^ 2 := by
    intro l
    have he : 4 * θ * l + 2 * θ = 2 * ((2 * (l : ℝ) + 1) * θ) := by ring
    rw [he, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq ((2 * (l : ℝ) + 1) * θ)]
  have hs : (∑ l ∈ Finset.range M, Real.cos (4 * θ * l + 2 * θ)) =
      M - 2 * (∑ l ∈ Finset.range M,
        Real.sin ((2 * (l : ℝ) + 1) * θ) ^ 2) := by
    simp_rw [hc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  have h := Real.sin_mul_sum_cos M (4 * θ) (2 * θ)
  rw [hs] at h
  have h1 : 4 * θ / 2 = 2 * θ := by ring
  have h2 : (M : ℝ) * (4 * θ) / 2 = 2 * M * θ := by ring
  have h3 : ((M : ℝ) - 1) * (4 * θ) / 2 + 2 * θ = 2 * M * θ := by ring
  rw [h1, h2, h3] at h
  have h4 : Real.sin (4 * (M : ℝ) * θ) =
      2 * Real.sin (2 * M * θ) * Real.cos (2 * M * θ) := by
    convert Real.sin_two_mul (2 * M * θ) using 1
    congr 1
    ring
  nlinarith

/-- One unit of angular coverage already makes the averaged success at least one quarter. -/
theorem grover_average_lower (θ : ℝ) (M : ℕ)
    (hs : 0 < Real.sin (2 * θ)) (hM : 1 ≤ (M : ℝ) * Real.sin (2 * θ)) :
    (M : ℝ) / 4 ≤ ∑ l ∈ Finset.range M,
      Real.sin ((2 * (l : ℝ) + 1) * θ) ^ 2 := by
  have h := grover_sum_identity θ M
  have hsin := Real.sin_le_one (4 * (M : ℝ) * θ)
  nlinarith

/-- The physical probability parameter admits a real first-quadrant angle. -/
theorem exists_success_angle {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ θ : ℝ, Real.sin θ ^ 2 = p ∧ 0 ≤ Real.sin θ ∧ 0 ≤ Real.cos θ := by
  refine ⟨Real.arcsin (Real.sqrt p), ?_, ?_, ?_⟩
  · rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) ((Real.sqrt_le_one).2 hp')]
    exact Real.sq_sqrt hp
  · rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) ((Real.sqrt_le_one).2 hp')]
    positivity
  · exact Real.cos_arcsin_nonneg _

/-- The probability threshold forces the Grover angle to be covered by `ceil(sqrt m)`. -/
theorem grover_angle_coverage {m : ℕ} (hm : 2 ≤ m) {θ : ℝ}
    (hs : 0 ≤ Real.sin θ) (hc : 0 ≤ Real.cos θ)
    (hp : 1 / (2 * (m : ℝ)) ≤ Real.sin θ ^ 2)
    (hp' : Real.sin θ ^ 2 ≤ 1 / 2) :
    0 < Real.sin (2 * θ) ∧
      1 ≤ (Nat.ceil (Real.sqrt (m : ℝ)) : ℝ) * Real.sin (2 * θ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs2 : 0 ≤ Real.sin (2 * θ) := by rw [Real.sin_two_mul]; positivity
  have hsq : Real.sin (2 * θ) ^ 2 =
      4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) := by
    rw [Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hlow : 1 / (m : ℝ) ≤ Real.sin (2 * θ) ^ 2 := by
    have hp0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    have h1 : 2 * Real.sin θ ^ 2 ≤ Real.sin (2 * θ) ^ 2 := by
      nlinarith [mul_nonneg hp0 (show 0 ≤ 1 / 2 - Real.sin θ ^ 2 by linarith)]
    have h2 : 1 / (m : ℝ) ≤ 2 * Real.sin θ ^ 2 := by
      apply (div_le_iff₀ hm0).2
      have hp1 := (div_le_iff₀ (show 0 < 2 * (m : ℝ) by positivity)).1 hp
      nlinarith
    exact h2.trans h1
  have hspos : 0 < Real.sin (2 * θ) := by
    have hi : 0 < 1 / (m : ℝ) := by positivity
    nlinarith
  refine ⟨hspos, ?_⟩
  have hceil : Real.sqrt (m : ℝ) ≤ (Nat.ceil (Real.sqrt (m : ℝ)) : ℝ) := Nat.le_ceil _
  have hsm : 1 ≤ Real.sqrt (m : ℝ) * Real.sin (2 * θ) := by
    have hms : (m : ℝ) * Real.sin (2 * θ) ^ 2 ≥ 1 := by
      simpa [mul_comm] using (div_le_iff₀ hm0).1 hlow
    have hroot := Real.sq_sqrt (le_of_lt hm0)
    have hnon : 0 ≤ Real.sqrt (m : ℝ) * Real.sin (2 * θ) := by positivity
    nlinarith
  exact hsm.trans (mul_le_mul_of_nonneg_right hceil hs2)

end Submission.Obl.Quartic__amplify_subsampling
