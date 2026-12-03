/-
Adapted from this LOT tree, o162, branch x0587, commit b6738e8.
Source: Submission/Obl/br3_rw_small_slope_preprojection_extraction/SignedGeometry.lean.
Module paths and namespaces changed for the frozen o171 child.
-/
import Submission.Obl.br3_rw_folded_pencil_angle_preparation.Interface

namespace Submission.Obl.br3_rw_folded_pencil_angle_preparation.SignedChart

open Finset

noncomputable def point (σ : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![(σ * x 0 + 1) / 2, (x 1 + 1) / 2]

noncomputable def inverse (σ : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![σ * (2 * x 0 - 1), 2 * x 1 - 1]

theorem point_zero (σ : ℝ) (x : Plane) : point σ x 0 = (σ * x 0 + 1) / 2 := rfl

theorem point_one (σ : ℝ) (x : Plane) : point σ x 1 = (x 1 + 1) / 2 := rfl

theorem abs_sign {σ : ℝ} (hσ : σ ^ 2 = 1) : |σ| = 1 := by
  nlinarith [sq_abs σ, abs_nonneg σ]

theorem inverse_point {σ : ℝ} (hσ : σ ^ 2 = 1) (x : Plane) :
    inverse σ (point σ x) = x := by
  ext j
  fin_cases j
  · change σ * (2 * ((σ * x 0 + 1) / 2) - 1) = x 0
    calc
      _ = σ ^ 2 * x 0 := by ring
      _ = _ := by rw [hσ, one_mul]
  · change 2 * ((x 1 + 1) / 2) - 1 = x 1
    ring

theorem point_inverse {σ : ℝ} (hσ : σ ^ 2 = 1) (x : Plane) :
    point σ (inverse σ x) = x := by
  ext j
  fin_cases j
  · change (σ * (σ * (2 * x 0 - 1)) + 1) / 2 = x 0
    calc
      _ = (σ ^ 2 * (2 * x 0 - 1) + 1) / 2 := by ring
      _ = _ := by rw [hσ]; ring
  · change ((2 * x 1 - 1) + 1) / 2 = x 1
    ring

theorem point_injective {σ : ℝ} (hσ : σ ^ 2 = 1) : Function.Injective (point σ) :=
  Function.LeftInverse.injective (inverse_point hσ)

theorem point_dist {σ : ℝ} (hσ : σ ^ 2 = 1) (x y : Plane) :
    dist (point σ x) (point σ y) = dist x y / 2 := by
  have hsquare : dist (point σ x) (point σ y) ^ 2 = (dist x y / 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, div_pow, EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, point_zero, point_one, Real.dist_eq, sq_abs]
    calc
      _ = (σ ^ 2 * (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 4 := by ring
      _ = _ := by rw [hσ]; ring
  have hdist₀ : 0 ≤ dist (point σ x) (point σ y) := dist_nonneg
  have hdist₁ : 0 ≤ dist x y := dist_nonneg
  nlinarith

theorem point_box {σ : ℝ} (hσ : σ ^ 2 = 1) {x : Plane}
    (hx : |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    point σ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ point σ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : |σ * x 0| ≤ 1 := by simpa only [abs_mul, abs_sign hσ, one_mul] using hx.1
  rw [abs_le] at h0
  have h1 := abs_le.mp hx.2
  simp only [point_zero, point_one, Set.mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem point_ball_iff {σ : ℝ} (hσ : σ ^ 2 = 1) (x z : Plane) (R : ℝ) :
    dist (point σ x) z ≤ R ↔ dist x (inverse σ z) ≤ 2 * R := by
  have hd := point_dist hσ x (inverse σ z)
  rw [point_inverse hσ] at hd
  rw [hd]
  constructor <;> intro h <;> linarith

theorem horizontal_window_iff {σ : ℝ} (hσ : σ ^ 2 = 1) (x : Plane) (z R : ℝ) :
    |point σ x 0 - z| ≤ R ↔ |x 0 - σ * (2 * z - 1)| ≤ 2 * R := by
  have heq : point σ x 0 - z = σ * (x 0 - σ * (2 * z - 1)) / 2 := by
    rw [point_zero]
    calc
      _ = (σ * x 0 - 2 * z + 1) / 2 := by ring
      _ = (σ * x 0 - σ ^ 2 * (2 * z - 1)) / 2 := by rw [hσ]; ring
      _ = _ := by ring
  rw [heq, abs_div, abs_mul, abs_sign hσ]
  norm_num only [show |(2 : ℝ)| = 2 by norm_num, one_mul]
  constructor <;> intro h <;> linarith

noncomputable def tag (δ : ℝ) (l : Plane) : ℕ := ⌊|l 0| / δ⌋.toNat

noncomputable def slope (δ : ℝ) (k : ℕ) : ℝ := δ * k

theorem tag_cast {δ : ℝ} (hδ : 0 < δ) (l : Plane) :
    ((tag δ l : ℕ) : ℝ) = (⌊|l 0| / δ⌋ : ℝ) := by
  have hfloor : 0 ≤ ⌊|l 0| / δ⌋ := Int.floor_nonneg.mpr (by positivity)
  exact_mod_cast Int.toNat_of_nonneg hfloor

theorem tag_slope_bounds {δ : ℝ} (hδ : 0 < δ) (l : Plane) :
    0 ≤ slope δ (tag δ l) ∧ slope δ (tag δ l) ≤ |l 0| ∧
      |l 0| - slope δ (tag δ l) < δ := by
  have hlow := Int.floor_le (|l 0| / δ)
  have hhigh := Int.lt_floor_add_one (|l 0| / δ)
  have hl := mul_le_mul_of_nonneg_left hlow hδ.le
  have hh := mul_lt_mul_of_pos_left hhigh hδ
  rw [mul_div_cancel₀ _ hδ.ne'] at hl hh
  simp only [slope, tag_cast hδ]
  exact ⟨by positivity, hl, by linarith⟩

theorem tag_slope_close {δ : ℝ} (hδ : 0 < δ) (l : Plane) :
    abs (|l 0| - slope δ (tag δ l)) ≤ δ := by
  obtain ⟨h0, hle, hlt⟩ := tag_slope_bounds hδ l
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact hlt.le

/-- The signed point chart and the rounded folded slope still represent
every retained original incidence to error at most the original precision. -/
theorem projection_error {σ δ w : ℝ} (hσ : σ ^ 2 = 1) {x l : Plane}
    (hx : |x 0| ≤ 1) (hw : |σ * l 0 - w| ≤ δ)
    (hinc : |Submission.Lib.BR3Incidence.residual x l| ≤ δ) :
    |point σ x 1 - w * point σ x 0 - (l 1 + 1 - w) / 2| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hw
  have heq : point σ x 1 - w * point σ x 0 - (l 1 + 1 - w) / 2 =
      (Submission.Lib.BR3Incidence.residual x l + σ * (σ * l 0 - w) * x 0) / 2 := by
    simp only [point_zero, point_one, Submission.Lib.BR3Incidence.residual]
    calc
      _ = (x 1 - l 0 * x 0 - l 1 + (σ ^ 2 * l 0 - σ * w) * x 0) / 2 := by
        rw [hσ]
        ring
      _ = _ := by ring
  rw [heq, abs_div]
  norm_num only [show |(2 : ℝ)| = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ |Submission.Lib.BR3Incidence.residual x l| +
        |σ| * |σ * l 0 - w| * |x 0| := by
      simpa only [abs_mul] using abs_add_le
        (Submission.Lib.BR3Incidence.residual x l) (σ * (σ * l 0 - w) * x 0)
    _ ≤ δ + 1 * δ * 1 := by rw [abs_sign hσ]; gcongr
    _ = _ := by ring

end Submission.Obl.br3_rw_folded_pencil_angle_preparation.SignedChart
