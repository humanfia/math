import Submission.Obl.k4_horizontal_coefficient_count.Common

namespace Submission.Obl.k4_horizontal_coefficient_count

open Set

def horizontalTilt (τ p q v t Z Y : ℝ) : ℝ :=
  Y - (q - t * p) - τ * (Z - (p + t * v))

theorem horizontalTilt_reference (τ p q v t : ℝ) :
    horizontalTilt τ p q v t (p + t * v) (q - t * p) = 0 := by
  simp [horizontalTilt]

/-- Contact with one parameter group locates the entire prepared true
box inside one common tilted box of volume comparable to `H⁴`. -/
theorem whole_box_at_contact
    {K H τ p q v t₀ Z₀ Y₀ t Z Y : ℝ} (c : Fin 5 → ℝ)
    (hK : 1 ≤ K) (hH : 0 < H) (hH1 : H ≤ 1) (hτ : |τ| ≤ 1)
    (hv : |v| ≤ K) (hc₁ : |c 1| ≤ K)
    (ht₀ : |t₀ - τ| ≤ H / 2) (ht : |t - τ| ≤ H / 2)
    (hc₃ : |c 3 + c 0 + τ * c 1| ≤ K * H)
    (hc₄ : |c 4 - τ| ≤ K * H)
    (hZ₀ : |Z₀ - c 0 - t₀ * c 1| ≤ K * H)
    (hY₀ : |Y₀ - c 2 - t₀ * c 3 - c 4 * Z₀| ≤ K * H ^ 2)
    (hcontactZ : |Z₀ - (p + t₀ * v)| ≤ K * H ^ 2)
    (hcontactY : |Y₀ - (q - t₀ * p)| ≤ K * H ^ 2)
    (hZ : |Z - c 0 - t * c 1| ≤ K * H)
    (hY : |Y - c 2 - t * c 3 - c 4 * Z| ≤ K * H ^ 2) :
    |Z - (p + t * v)| ≤ 5 * K * H ∧
      |horizontalTilt τ p q v t Z Y| ≤ 12 * K ^ 2 * H ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have hHs : H ^ 2 ≤ H := by nlinarith [mul_nonneg hH.le (sub_nonneg.mpr hH1)]
  have hKHs : K * H ^ 2 ≤ K * H := mul_le_mul_of_nonneg_left hHs hK0
  have hdt : |t - t₀| ≤ H := by
    calc
      _ ≤ |t - τ| + |τ - t₀| := abs_sub_le _ _ _
      _ ≤ H / 2 + H / 2 := add_le_add ht (by simpa only [abs_sub_comm] using ht₀)
      _ = H := by ring
  have hcv : |c 1 - v| ≤ 2 * K := by
    exact (abs_sub _ _).trans (by linarith)
  have hcenter : |c 0 + τ * c 1 - (p + τ * v)| ≤ 4 * K * H := by
    calc
      _ = |-(Z₀ - c 0 - t₀ * c 1) + (Z₀ - (p + t₀ * v)) +
          (τ - t₀) * (c 1 - v)| := by congr 1; ring
      _ ≤ |Z₀ - c 0 - t₀ * c 1| + |Z₀ - (p + t₀ * v)| +
          |τ - t₀| * |c 1 - v| := by
        simpa only [abs_neg, abs_mul] using abs_add_three
          (-(Z₀ - c 0 - t₀ * c 1)) (Z₀ - (p + t₀ * v)) ((τ - t₀) * (c 1 - v))
      _ ≤ K * H + K * H ^ 2 + (H / 2) * (2 * K) := by
        gcongr
        simpa only [abs_sub_comm] using ht₀
      _ ≤ 4 * K * H := by nlinarith
  have hslope : |c 3 + (p + τ * v)| ≤ 5 * K * H := by
    calc
      _ = |(c 3 + c 0 + τ * c 1) - (c 0 + τ * c 1 - (p + τ * v))| := by
        congr 1; ring
      _ ≤ |c 3 + c 0 + τ * c 1| + |c 0 + τ * c 1 - (p + τ * v)| := abs_sub _ _
      _ ≤ 5 * K * H := by linarith
  have hZd : |Z - Z₀| ≤ 3 * K * H := by
    calc
      _ = |(Z - c 0 - t * c 1) - (Z₀ - c 0 - t₀ * c 1) + (t - t₀) * c 1| := by
        congr 1; ring
      _ ≤ |Z - c 0 - t * c 1| + |Z₀ - c 0 - t₀ * c 1| + |t - t₀| * |c 1| := by
        simpa only [abs_neg, abs_mul, sub_eq_add_neg] using abs_add_three
          (Z - c 0 - t * c 1) (-(Z₀ - c 0 - t₀ * c 1)) ((t - t₀) * c 1)
      _ ≤ K * H + K * H + H * K := by gcongr
      _ = 3 * K * H := by ring
  have hZref : |Z - (p + t * v)| ≤ 5 * K * H := by
    calc
      _ = |(Z - Z₀) + (Z₀ - (p + t₀ * v)) - (t - t₀) * v| := by congr 1; ring
      _ ≤ |Z - Z₀| + |Z₀ - (p + t₀ * v)| + |t - t₀| * |v| := by
        simpa only [abs_neg, abs_mul, sub_eq_add_neg] using abs_add_three
          (Z - Z₀) (Z₀ - (p + t₀ * v)) (-((t - t₀) * v))
      _ ≤ 3 * K * H + K * H ^ 2 + H * K := by gcongr
      _ ≤ 5 * K * H := by nlinarith
  have htilt₀ : |horizontalTilt τ p q v t₀ Z₀ Y₀| ≤ 2 * K * H ^ 2 := by
    calc
      _ ≤ |Y₀ - (q - t₀ * p)| + |τ| * |Z₀ - (p + t₀ * v)| := by
        simpa only [horizontalTilt, abs_mul] using
          abs_sub (Y₀ - (q - t₀ * p)) (τ * (Z₀ - (p + t₀ * v)))
      _ ≤ K * H ^ 2 + 1 * (K * H ^ 2) := by gcongr
      _ = 2 * K * H ^ 2 := by ring
  have hKsq : K ≤ K ^ 2 := by nlinarith
  have hKHsq : K * H ^ 2 ≤ K ^ 2 * H ^ 2 :=
    mul_le_mul_of_nonneg_right hKsq (sq_nonneg H)
  refine ⟨hZref, ?_⟩
  calc
    _ = |horizontalTilt τ p q v t₀ Z₀ Y₀ +
        ((Y - c 2 - t * c 3 - c 4 * Z) - (Y₀ - c 2 - t₀ * c 3 - c 4 * Z₀)) +
        (c 3 + (p + τ * v)) * (t - t₀) + (c 4 - τ) * (Z - Z₀)| := by
      congr 1
      dsimp [horizontalTilt]
      ring
    _ ≤ |horizontalTilt τ p q v t₀ Z₀ Y₀| +
        (|Y - c 2 - t * c 3 - c 4 * Z| + |Y₀ - c 2 - t₀ * c 3 - c 4 * Z₀|) +
        |c 3 + (p + τ * v)| * |t - t₀| + |c 4 - τ| * |Z - Z₀| := by
      calc
        _ ≤ |horizontalTilt τ p q v t₀ Z₀ Y₀| +
            |(Y - c 2 - t * c 3 - c 4 * Z) - (Y₀ - c 2 - t₀ * c 3 - c 4 * Z₀)| +
            |(c 3 + (p + τ * v)) * (t - t₀)| + |(c 4 - τ) * (Z - Z₀)| :=
          (abs_add_le _ _).trans (add_le_add
            (abs_add_three _ _ _) le_rfl)
        _ ≤ _ := by rw [abs_mul, abs_mul]; gcongr; exact abs_sub _ _
    _ ≤ 2 * K * H ^ 2 + (K * H ^ 2 + K * H ^ 2) +
        (5 * K * H) * H + (K * H) * (3 * K * H) := by gcongr
    _ ≤ 12 * K ^ 2 * H ^ 2 := by nlinarith

end Submission.Obl.k4_horizontal_coefficient_count
