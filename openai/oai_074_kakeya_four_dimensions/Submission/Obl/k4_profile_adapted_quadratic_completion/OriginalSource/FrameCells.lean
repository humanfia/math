import Submission.Lib.K4ChartLifting.NormDensityFormula
import Submission.Lib.K4ChartLifting.Bounds

/-! Exact volumes and coordinate variation of literal affine native cells.
All changes of variables use the accepted original chart-lifting library. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting

noncomputable section

def nativeCellBox (D : ℕ) (code : Fin 3 → ℤ) (A : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i, |x i - (code i : ℝ) / D| ≤ A / D}

theorem nativeCellBox_measurable (D : ℕ) (code : Fin 3 → ℤ) (A : ℝ) :
    MeasurableSet (nativeCellBox D code A) := by
  have heq : nativeCellBox D code A =
      ⋂ i : Fin 3, {x : EuclideanSpace ℝ (Fin 3) | |x i - (code i : ℝ) / D| ≤ A / D} := by
    ext x
    simp [nativeCellBox]
  rw [heq]
  exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) measurable_const)

theorem nativeCellBox_volume (D : ℕ) (hD : 1 ≤ D) (code : Fin 3 → ℤ)
    {A : ℝ} (hA : 0 ≤ A) :
    volume (nativeCellBox D code A) = ENNReal.ofReal ((2 * A / D) ^ 3) := by
  have hr : 0 ≤ A / (D : ℝ) := by positivity
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    (nativeCellBox_measurable D code A).nullMeasurableSet]
  have heq : (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      nativeCellBox D code A = univ.pi (fun i : Fin 3 =>
        Icc ((code i : ℝ) / D - A / D) ((code i : ℝ) / D + A / D)) := by
    ext x
    simp only [mem_preimage, nativeCellBox, mem_setOf_eq, PiLp.toLp_apply,
      mem_pi, mem_univ, forall_true_left, mem_Icc]
    apply forall_congr'
    intro i
    rw [abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [heq, volume_pi_pi]
  simp only [Real.volume_Icc]
  simp_rw [show ∀ i : Fin 3,
      ((code i : ℝ) / D + A / D) - ((code i : ℝ) / D - A / D) = 2 * A / D from fun _ => by ring]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  congr 1
  simp [Fin.prod_univ_succ, pow_succ, mul_assoc]
  field_simp <;> ring

theorem frame_nativeCellBox_volume (F : Frame) (hq : 0 < F.q) (hmat : IsUnit F.D.det)
    (D : ℕ) (hD : 1 ≤ D) (code : Fin 3 → ℤ) {A : ℝ} (hA : 0 ≤ A) :
    volume (F.obsBase ⁻¹' nativeCellBox D code A) =
      ENNReal.ofReal (F.q * |F.D.det| * (2 * A / D) ^ 3) := by
  have hdet : |F.obsMatrix.det|⁻¹ = F.q * |F.D.det| := by
    rw [F.det_obsMatrix, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    simp only [abs_mul, abs_inv, mul_inv, inv_inv, abs_of_pos hq]
  have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 3)) =>
    μ (nativeCellBox D code A)) (F.map_obsBase_volume hq.ne' hmat)
  rw [Measure.map_apply F.measurable_obsBase (nativeCellBox_measurable D code A),
    Measure.smul_apply, smul_eq_mul, hdet, nativeCellBox_volume D hD code hA,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact h

theorem floor_cell_corner_distance (D : ℕ) (hD : 1 ≤ D) {x : ℝ} {code : ℤ}
    (hcode : ⌊(D : ℝ) * x⌋ = code) : |x - (code : ℝ) / D| ≤ 1 / D := by
  have hDp : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlo : (code : ℝ) ≤ (D : ℝ) * x := by rw [← hcode]; exact Int.floor_le _
  have hhi : (D : ℝ) * x < (code : ℝ) + 1 := by rw [← hcode]; exact Int.lt_floor_add_one _
  have hnonneg : 0 ≤ x - (code : ℝ) / D := by
    rw [sub_nonneg, div_le_iff₀ hDp]
    nlinarith
  rw [abs_of_nonneg hnonneg, sub_le_iff_le_add, ← add_div, le_div_iff₀ hDp]
  nlinarith

/-- Literal affine-coordinate variation, independent of every source law. -/
theorem frame_base_coordinate_sub_le (F : Frame) (hq : 0 < F.q)
    {x y : EuclideanSpace ℝ (Fin 3)} {d : ℝ} (hd : 0 ≤ d)
    (hxy : ∀ i, |x i - y i| ≤ d) :
    ∀ i, |F.obsBase x i - F.obsBase y i| ≤
      (F.q⁻¹ + (∑ j : Fin 2, ∑ k : Fin 2, |F.D⁻¹ j k|) * (2 + ‖F.u‖)) * d := by
  let dy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 1 - y 1, x 2 - y 2]
  have hdy : ‖dy‖ ≤ 2 * d := by
    apply (plane_norm_le dy).trans
    change |x 1 - y 1| + |x 2 - y 2| ≤ 2 * d
    linarith [hxy 1, hxy 2]
  have hvec : ‖dy - (x 0 - y 0) • F.u‖ ≤ d * (2 + ‖F.u‖) := by
    calc
      _ ≤ ‖dy‖ + ‖(x 0 - y 0) • F.u‖ := norm_sub_le _ _
      _ = ‖dy‖ + |x 0 - y 0| * ‖F.u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 2 * d + d * ‖F.u‖ := add_le_add hdy (mul_le_mul_of_nonneg_right (hxy 0) (norm_nonneg _))
      _ = _ := by ring
  have hspatial (i : Fin 2) : F.obsBase x i.succ - F.obsBase y i.succ =
      (Matrix.toEuclideanLin F.D⁻¹ (dy - (x 0 - y 0) • F.u)) i := by
    fin_cases i <;> simp [Frame.obsBase, dy, toEuclideanLin_apply_two] <;> ring
  have hS : 0 ≤ ∑ j : Fin 2, ∑ k : Fin 2, |F.D⁻¹ j k| := by positivity
  have hlast (i : Fin 2) : |F.obsBase x i.succ - F.obsBase y i.succ| ≤
      (F.q⁻¹ + (∑ j : Fin 2, ∑ k : Fin 2, |F.D⁻¹ j k|) * (2 + ‖F.u‖)) * d := by
    rw [hspatial]
    calc
      _ ≤ ‖Matrix.toEuclideanLin F.D⁻¹ (dy - (x 0 - y 0) • F.u)‖ := plane_abs_le_norm _ i
      _ ≤ (∑ j : Fin 2, ∑ k : Fin 2, |F.D⁻¹ j k|) * ‖dy - (x 0 - y 0) • F.u‖ := norm_toEuclideanLin_le _ _
      _ ≤ (∑ j : Fin 2, ∑ k : Fin 2, |F.D⁻¹ j k|) * (d * (2 + ‖F.u‖)) :=
        mul_le_mul_of_nonneg_left hvec hS
      _ ≤ _ := by nlinarith [inv_pos.mpr hq]
  have hfirst : |F.obsBase x 0 - F.obsBase y 0| ≤
      (F.q⁻¹ + (∑ j : Fin 2, ∑ k : Fin 2, |F.D⁻¹ j k|) * (2 + ‖F.u‖)) * d := by
    have heq : F.obsBase x 0 - F.obsBase y 0 = F.q⁻¹ * (x 0 - y 0) := by
      simp [Frame.obsBase]
      ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hq)]
    calc
      _ ≤ F.q⁻¹ * d := mul_le_mul_of_nonneg_left (hxy 0) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hS (by positivity))) hd
  exact Fin.cases hfirst hlast

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
