import Submission.Obl.br3_forced_root_gap_rate_improvement.BufferedMenu

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Lib.BR3PacketCut

noncomputable def shiftedGridMidpoint (h : ℝ) (j : Fin 16) (bins : Fin 4 → ℤ) : Fin 4 → ℝ :=
  fun i => ((bins i : ℝ) + (j : ℕ) / (16 : ℝ) + 1 / 2) * h

noncomputable def gridVelocityMidpoint (e u : ℝ) (j : Fin 16) (bins : Fin 4 → ℤ) : ℂ :=
  ⟨shiftedGridMidpoint (e ^ u) j bins 0, shiftedGridMidpoint (e ^ u) j bins 1⟩

noncomputable def gridPositionMidpoint (e u : ℝ) (j : Fin 16) (bins : Fin 4 → ℤ) : ℂ :=
  ⟨shiftedGridMidpoint (e ^ u) j bins 2, shiftedGridMidpoint (e ^ u) j bins 3⟩

theorem shifted_floor_midpoint {h : ℝ} (hh : h ≠ 0) (shift : ℝ) (b : ℤ) :
    ⌊(((b : ℝ) + shift + 1 / 2) * h) / h - shift⌋ = b := by
  rw [mul_div_cancel_right₀ _ hh]
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

/-- Physical grid midpoints are members of their literal translated key.
After the two known physical dilations, all four use the same mesh. -/
theorem gridMidpoint_key {e C r u : ℝ} (he : 0 < e) (hC : 0 < C)
    (j : Fin 16) (bins : Fin 4 → ℤ) :
    complexColumnGrid (transportBufferWidth e C r u) j
      ((64 * C : ℝ) • gridVelocityMidpoint e u j bins)
      ((128 * C * e ^ r : ℝ) • gridPositionMidpoint e u j bins) = bins := by
  have hwidth (i : Fin 4) : 0 < transportBufferWidth e C r u i := by
    fin_cases i <;> simp [transportBufferWidth] <;> positivity
  have hcoord (i : Fin 4) : complexColumns
      ((64 * C : ℝ) • gridVelocityMidpoint e u j bins)
      ((128 * C * e ^ r : ℝ) • gridPositionMidpoint e u j bins) i =
      ((bins i : ℝ) + (j : ℕ) / (16 : ℝ) + 1 / 2) * transportBufferWidth e C r u i := by
    fin_cases i <;>
      simp [complexColumns, gridVelocityMidpoint, gridPositionMidpoint, shiftedGridMidpoint,
        transportBufferWidth, Real.rpow_add he] <;> ring
  funext i
  unfold complexColumnGrid
  rw [hcoord]
  exact shifted_floor_midpoint (hwidth i).ne' _ _

/-- The normalized midpoint is within two common meshes of every original
physical point in its translated cell. -/
theorem gridMidpoint_near_columns {e C r u : ℝ} (he : 0 < e) (hC : 0 < C)
    (j : Fin 16) (bins : Fin 4 → ℤ) (V X : ℂ)
    (hkey : complexColumnGrid (transportBufferWidth e C r u) j V X = bins) :
    ‖gridVelocityMidpoint e u j bins - (64 * C : ℝ)⁻¹ • V‖ ≤ 2 * e ^ u ∧
      ‖gridPositionMidpoint e u j bins - (128 * C * e ^ r : ℝ)⁻¹ • X‖ ≤ 2 * e ^ u := by
  have hd := columnGrid_distances he hC j ((gridMidpoint_key he hC j bins).trans hkey.symm)
  have hV : 0 < 64 * C := by positivity
  have hX : 0 < 128 * C * e ^ r := by positivity
  have hvnorm : ‖gridVelocityMidpoint e u j bins - (64 * C : ℝ)⁻¹ • V‖ =
      (64 * C : ℝ)⁻¹ * ‖(64 * C : ℝ) • gridVelocityMidpoint e u j bins - V‖ := by
    calc
      _ = ‖(64 * C : ℝ)⁻¹ • ((64 * C : ℝ) • gridVelocityMidpoint e u j bins - V)‖ := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hV.ne', one_smul]
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hV]
  have hxnorm : ‖gridPositionMidpoint e u j bins - (128 * C * e ^ r : ℝ)⁻¹ • X‖ =
      (128 * C * e ^ r : ℝ)⁻¹ *
        ‖(128 * C * e ^ r : ℝ) • gridPositionMidpoint e u j bins - X‖ := by
    calc
      _ = ‖(128 * C * e ^ r : ℝ)⁻¹ •
          ((128 * C * e ^ r : ℝ) • gridPositionMidpoint e u j bins - X)‖ := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hX.ne', one_smul]
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hX]
  constructor
  · rw [hvnorm]
    have h := mul_le_mul_of_nonneg_left hd.1 (inv_nonneg.mpr hV.le)
    refine h.trans_eq ?_
    field_simp
    ring
  · rw [hxnorm]
    have h := mul_le_mul_of_nonneg_left hd.2 (inv_nonneg.mpr hX.le)
    refine h.trans_eq ?_
    rw [Real.rpow_add he]
    field_simp
    ring

end Submission.Obl.br3_forced_root_gap_rate_improvement
