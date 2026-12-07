import Submission.Obl.Forrelation__tree_fourier_decay.Potential
import Submission.Obl.Forrelation__tree_fourier_decay.Energy

namespace Submission.Obl.Forrelation__tree_fourier_decay

variable {n : ℕ}

noncomputable def momentWeight (q : ℕ) (D : ℝ) : ℝ :=
  ((2 * q : ℝ) ^ 2 * D) ^ q

theorem momentWeight_pos {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D) :
    0 < momentWeight q D := by unfold momentWeight; positivity

theorem depth_weight_factor {q : ℕ} (hq : 0 < q) {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (1 + 1 / D) ^ (q - 1) + ((D + 1) ^ (q - 1) * C ^ q) / (C * D) ^ q =
      (1 + 1 / D) ^ q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  rw [show 1 + 1 / D = (D + 1) / D by field_simp]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_pow, div_pow, pow_succ]
  field_simp

theorem moment_potential_step {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    (c : Finset (Fin n) → ℝ) (i : Fin n) :
    (potential q (momentWeight q D) (restrictCoeff i false c) +
      potential q (momentWeight q D) (restrictCoeff i true c)) / 2 ≤
      (1 + 1 / D) ^ q * potential q (momentWeight q D) c := by
  have hK := momentWeight_pos hq hD
  have h := potential_step q hK
    (show 0 ≤ (1 + 1 / D) ^ (q - 1) by positivity)
    (show 0 ≤ (D + 1) ^ (q - 1) * (2 * q : ℝ) ^ (2 * q) by positivity)
    (even_moment_weighted hq hD) hq c i
  have he : (1 + 1 / D) ^ (q - 1) +
      ((D + 1) ^ (q - 1) * (2 * q : ℝ) ^ (2 * q)) / momentWeight q D =
      (1 + 1 / D) ^ q := by
    simpa only [momentWeight, ← pow_mul] using
      depth_weight_factor hq (show 0 < (2 * q : ℝ) ^ 2 by positivity) hD
  rwa [he] at h

theorem moment_energy_step {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    (c : Finset (Fin n) → ℝ) (i : Fin n) :
    (energy q (momentWeight q D) (restrictCoeff i false c) +
      energy q (momentWeight q D) (restrictCoeff i true c)) / 2 ≤
      (1 + 1 / D) * energy q (momentWeight q D) c :=
  energy_step hq (momentWeight_pos hq hD).le (by positivity) c i
    (moment_potential_step hq hD c i)

theorem one_add_inv_pow_le_three {D : ℕ} (hD : 0 < D) :
    (1 + 1 / (D : ℝ)) ^ D ≤ 3 := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  calc
    (1 + 1 / (D : ℝ)) ^ D ≤ (Real.exp (1 / (D : ℝ))) ^ D :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (D : ℝ))]) _
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

/-- A dimension-free tree pairing bound in terms of the initial coefficient potential. -/
theorem pairing_sq_le_moment {q D : ℕ} (hq : 0 < q) (hD : 0 < D)
    (T : QueryComplexity.DecisionTree n) (hT : T.depth ≤ D) (c : Finset (Fin n) → ℝ) :
    pairing T c ^ 2 ≤ c ∅ ^ 2 + 3 * (D : ℝ) * energy q (momentWeight q D) c := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hK := momentWeight_pos hq hD0
  have h := pairing_sq_le_energy (energy q (momentWeight q D)) (1 + 1 / (D : ℝ))
    (by linarith [one_div_pos.mpr hD0]) (energy_nonneg q hK.le) (singleton_sq_le_energy hq hK.le)
    (moment_energy_step hq hD0) D T hT c
  have hmul := mul_le_mul_of_nonneg_right (one_add_inv_pow_le_three hD)
    (mul_nonneg (Nat.cast_nonneg D) (energy_nonneg q hK.le c))
  nlinarith

end Submission.Obl.Forrelation__tree_fourier_decay
