import Submission.Obl.k4_profile_adapted_degree_reduction.DeepCellLocalization

/-!
# Size of a narrowed chart in the frame of its original parent (x1100)

The localization `exists_frame_cell_chart_source_mass` needs the rows `M = Q₂⁻¹ Dm` and the drift
`w = q Q₂⁻¹ (u - u₂)` to vary by at most `ε` across one deep cell of side `1/D`. This file bounds
them by the chart sums `Σ|Q|`, the narrowed determinant and the two chart centers along one
common line. With the frozen sizes and the deep clock `D ≥ N^{βL+|nw|+4α}`, `ε` is a constant.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Matrix

noncomputable section

/-- Sum of the absolute entries of a `2 × 2` matrix. -/
def absSum (Q : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ e : Fin 2, ∑ e' : Fin 2, |Q e e'|

theorem absSum_nonneg (Q : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ absSum Q := by
  unfold absSum; positivity

theorem abs_entry_le_absSum (Q : Matrix (Fin 2) (Fin 2) ℝ) (k l : Fin 2) : |Q k l| ≤ absSum Q := by
  unfold absSum
  simp only [Fin.sum_univ_two]
  fin_cases k <;> fin_cases l <;> simp <;>
    linarith [abs_nonneg (Q 0 0), abs_nonneg (Q 0 1), abs_nonneg (Q 1 0), abs_nonneg (Q 1 1)]

/-- Entries of the inverse of a `2 × 2` matrix. -/
theorem abs_inv_entry_le (Q : Matrix (Fin 2) (Fin 2) ℝ) (k l : Fin 2) :
    |Q⁻¹ k l| ≤ absSum Q / |Q.det| := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  simp only [Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [abs_mul, abs_inv, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  unfold absSum
  simp only [Fin.sum_univ_two]
  fin_cases k <;> fin_cases l <;> simp [Matrix.of_apply] <;>
    linarith [abs_nonneg (Q 0 0), abs_nonneg (Q 0 1), abs_nonneg (Q 1 0), abs_nonneg (Q 1 1)]

/-- A chart bound `‖Q⁻¹ x‖ ≤ ρ` gives coordinate bounds `|x k| ≤ Σ|Q| ρ`. -/
theorem abs_coord_le_of_chart (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.det ≠ 0) (x : P2) {ρ : ℝ}
    (hx : ‖Matrix.toEuclideanLin Q⁻¹ x‖ ≤ ρ) (k : Fin 2) : |x k| ≤ absSum Q * ρ := by
  set v := Matrix.toEuclideanLin Q⁻¹ x with hv
  have hinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ)
  have hxv : x = Matrix.toEuclideanLin Q v := by
    rw [hv, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hinv]
    simp
  have hv0' : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v 0
  have hv1' : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v 1
  have hv0 : |v 0| ≤ ρ := hv0'.trans hx
  have hv1 : |v 1| ≤ ρ := hv1'.trans hx
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hv0
  have hxk : x k = Q k 0 * v 0 + Q k 1 * v 1 := by
    rw [hxv]
    fin_cases k <;> simp [Matrix.toLpLin_apply]
  rw [hxk]
  calc |Q k 0 * v 0 + Q k 1 * v 1| ≤ |Q k 0| * |v 0| + |Q k 1| * |v 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |Q k 0| * ρ + |Q k 1| * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hv0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
    _ = (|Q k 0| + |Q k 1|) * ρ := by ring
    _ ≤ absSum Q * ρ := by
        apply mul_le_mul_of_nonneg_right _ hρ
        unfold absSum
        simp only [Fin.sum_univ_two]
        fin_cases k <;> simp <;>
          linarith [abs_nonneg (Q 0 0), abs_nonneg (Q 0 1), abs_nonneg (Q 1 0), abs_nonneg (Q 1 1)]

/-- **Two charts containing the same two points `q` apart in time have close velocities.** -/
theorem abs_velocity_sub_le {Q₂ Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ₂ : Q₂.det ≠ 0)
    (hQ : Q.det ≠ 0) {c u c₂ u₂ : P2} {ρ₂ ρ : ℝ} {t₀ q : ℝ} (hq : 0 < q) (Y₀ Y₁ : P2)
    (h₂₀ : ‖Matrix.toEuclideanLin Q₂⁻¹ (Y₀ - c₂ - t₀ • u₂)‖ ≤ ρ₂)
    (h₂₁ : ‖Matrix.toEuclideanLin Q₂⁻¹ (Y₁ - c₂ - (t₀ + q) • u₂)‖ ≤ ρ₂)
    (h₀ : ‖Matrix.toEuclideanLin Q⁻¹ (Y₀ - c - t₀ • u)‖ ≤ ρ)
    (h₁ : ‖Matrix.toEuclideanLin Q⁻¹ (Y₁ - c - (t₀ + q) • u)‖ ≤ ρ) (k : Fin 2) :
    |u k - u₂ k| ≤ 2 * (absSum Q₂ * ρ₂ + absSum Q * ρ) / q := by
  have a0 := abs_coord_le_of_chart Q₂ hQ₂ _ h₂₀ k
  have a1 := abs_coord_le_of_chart Q₂ hQ₂ _ h₂₁ k
  have b0 := abs_coord_le_of_chart Q hQ _ h₀ k
  have b1 := abs_coord_le_of_chart Q hQ _ h₁ k
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at a0 a1 b0 b1
  rw [le_div_iff₀ hq]
  have habs : |u k - u₂ k| * q = |(u k - u₂ k) * q| := by rw [abs_mul, abs_of_pos hq]
  have key : (u k - u₂ k) * q =
      ((Y₁ k - c₂ k - (t₀ + q) * u₂ k) - (Y₀ k - c₂ k - t₀ * u₂ k)) -
      ((Y₁ k - c k - (t₀ + q) * u k) - (Y₀ k - c k - t₀ * u k)) := by ring
  rw [abs_le] at a0 a1 b0 b1
  rw [habs, key, abs_le]
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, b0.1, b0.2, b1.1, b1.2]

/-- **The rows of the narrowed chart in the parent frame, across one deep cell.** -/
theorem chartFrame_rows_le {Q₂ Q : Matrix (Fin 2) (Fin 2) ℝ} {κ q D U : ℝ} {u u₂ : P2}
    (hκ : 0 ≤ κ) (hq : 0 ≤ q) (hD : 0 < D) (hU : ∀ l : Fin 2, |u l - u₂ l| ≤ U) (k : Fin 2) :
    (|(chartFrameM Q₂ ((4 * κ) • Q)) k 0| + |(chartFrameM Q₂ ((4 * κ) • Q)) k 1| +
      |chartFrameW q Q₂ u u₂ k|) / D ≤
      (16 * κ * (absSum Q₂ / |Q₂.det|) * absSum Q +
        2 * q * (absSum Q₂ / |Q₂.det|) * U) / D := by
  have hI := fun k l => abs_inv_entry_le Q₂ k l
  have hS := fun k l => abs_entry_le_absSum Q k l
  have hs0 : 0 ≤ absSum Q₂ / |Q₂.det| := div_nonneg (absSum_nonneg _) (abs_nonneg _)
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  apply div_le_div_of_nonneg_right _ hD.le
  have hM : ∀ l : Fin 2, |(chartFrameM Q₂ ((4 * κ) • Q)) k l| ≤
      8 * κ * (absSum Q₂ / |Q₂.det|) * absSum Q := by
    intro l
    simp only [chartFrameM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    calc |Q₂⁻¹ k 0 * (4 * κ * Q 0 l) + Q₂⁻¹ k 1 * (4 * κ * Q 1 l)|
        ≤ |Q₂⁻¹ k 0| * (4 * κ * |Q 0 l|) + |Q₂⁻¹ k 1| * (4 * κ * |Q 1 l|) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          simp only [abs_mul, abs_of_nonneg hκ]
          norm_num
      _ ≤ (absSum Q₂ / |Q₂.det|) * (4 * κ * absSum Q) +
            (absSum Q₂ / |Q₂.det|) * (4 * κ * absSum Q) := by
          gcongr
          · exact hI k 0
          · exact hS 0 l
          · exact hI k 1
          · exact hS 1 l
      _ = 8 * κ * (absSum Q₂ / |Q₂.det|) * absSum Q := by ring
  have hW : |chartFrameW q Q₂ u u₂ k| ≤ 2 * q * (absSum Q₂ / |Q₂.det|) * U := by
    simp only [chartFrameW]
    calc |q * (Q₂⁻¹ k 0 * (u 0 - u₂ 0) + Q₂⁻¹ k 1 * (u 1 - u₂ 1))|
        ≤ q * (|Q₂⁻¹ k 0| * |u 0 - u₂ 0| + |Q₂⁻¹ k 1| * |u 1 - u₂ 1|) := by
          rw [abs_mul, abs_of_nonneg hq]
          apply mul_le_mul_of_nonneg_left _ hq
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ q * ((absSum Q₂ / |Q₂.det|) * U + (absSum Q₂ / |Q₂.det|) * U) := by
          gcongr
          · exact hI k 0
          · exact hU 0
          · exact hI k 1
          · exact hU 1
      _ = 2 * q * (absSum Q₂ / |Q₂.det|) * U := by ring
  linarith [hM 0, hM 1, hW]

/-- **The rows vary by at most `24` across a deep cell.** Scalar form: the chart slack `P`
bounds both chart sums (`Σ|Q₂| ≤ P/A`, `Σ|Q| ≤ κ/A` with `κ ≤ P`), the narrowed determinant is
at least `m₂/A²`, the centers differ by at most `U ≤ 2(P² + κ²)`, the block has length `1/A`,
and the clock ratio `D` beats `P³/m₂`. -/
theorem chartFrame_rows_le_24 {Q₂ Q : Matrix (Fin 2) (Fin 2) ℝ} {κ P m₂ A D U : ℝ} {u u₂ : P2}
    (hκ : 0 ≤ κ) (hκP : κ ≤ P) (hA : 0 < A) (hm₂ : 0 < m₂) (hD : 0 < D)
    (hsQ₂ : absSum Q₂ ≤ P / A) (hsQ : absSum Q ≤ κ / A) (hdet : m₂ / A^2 ≤ |Q₂.det|)
    (hU : ∀ l : Fin 2, |u l - u₂ l| ≤ U) (hUle : U ≤ 2 * (P^2 + κ^2))
    (hclock : P^3 ≤ m₂ * D) (k : Fin 2) :
    (|(chartFrameM Q₂ ((4 * κ) • Q)) k 0| + |(chartFrameM Q₂ ((4 * κ) • Q)) k 1| +
      |chartFrameW (1 / A) Q₂ u u₂ k|) / D ≤ 24 := by
  have hP : 0 ≤ P := hκ.trans hκP
  have hdetpos : 0 < |Q₂.det| := lt_of_lt_of_le (by positivity) hdet
  have hratio : absSum Q₂ / |Q₂.det| ≤ P * A / m₂ := by
    rw [div_le_div_iff₀ hdetpos hm₂]
    calc absSum Q₂ * m₂ ≤ (P / A) * m₂ := mul_le_mul_of_nonneg_right hsQ₂ hm₂.le
      _ = P * A * (m₂ / A^2) := by field_simp
      _ ≤ P * A * |Q₂.det| := mul_le_mul_of_nonneg_left hdet (by positivity)
  have hs0 : 0 ≤ absSum Q₂ / |Q₂.det| := div_nonneg (absSum_nonneg _) (abs_nonneg _)
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  refine (chartFrame_rows_le hκ (by positivity) hD hU k).trans ?_
  rw [div_le_iff₀ hD]
  have h1 : 16 * κ * (absSum Q₂ / |Q₂.det|) * absSum Q ≤ 16 * κ * (P * A / m₂) * (κ / A) := by
    have := absSum_nonneg Q
    gcongr
  have h2 : 2 * (1 / A) * (absSum Q₂ / |Q₂.det|) * U ≤ 2 * (1 / A) * (P * A / m₂) * (2 * (P^2 + κ^2)) := by
    gcongr
  have h3 : 16 * κ * (P * A / m₂) * (κ / A) + 2 * (1 / A) * (P * A / m₂) * (2 * (P^2 + κ^2)) =
      (20 * κ^2 * P + 4 * P^3) / m₂ := by
    field_simp; ring
  have h4 : (20 * κ^2 * P + 4 * P^3) / m₂ ≤ 24 * D := by
    rw [div_le_iff₀ hm₂]
    have hκ2 : κ^2 * P ≤ P^3 := by
      have : κ^2 ≤ P^2 := by nlinarith
      nlinarith
    nlinarith
  linarith

end

end Submission.Obl.k4_profile_adapted_degree_reduction
