import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.Geometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalBuffer

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open Submission.Lib.BR3PacketCut

/-- The actual absolute coarse grid pulls back exactly under a nominal
localizer's positive velocity/position dilations. Position columns use
twice the velocity mesh, as in the transport buffer. -/
theorem gridLabel_nominal_pullback {e C r b u : ℝ}
    (he : 0 < e) (hC : 0 < C) (j : Fin 16) (v₀ x₀ v x : E2) :
    gridLabel (64 * C * e ^ (u - b)) j
      (coords4 (e ^ (-b) • v₀) (e ^ (-(r + b)) • x₀)) (coords4 v x) =
    complexColumnGrid (transportBufferWidth e C r u) j
      (planeComplex (v₀ + e ^ b • v)) (planeComplex (x₀ + e ^ (r + b) • x)) := by
  have hCne : C ≠ 0 := hC.ne'
  have heb : e ^ b ≠ 0 := (Real.rpow_pos_of_pos he b).ne'
  have heu : e ^ u ≠ 0 := (Real.rpow_pos_of_pos he u).ne'
  have her : e ^ r ≠ 0 := (Real.rpow_pos_of_pos he r).ne'
  funext i
  unfold gridLabel complexColumnGrid
  congr 1
  fin_cases i <;>
    simp [coords4, complexColumns, transportBufferWidth, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, planeComplex_re, planeComplex_im,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Real.rpow_neg he.le, Real.rpow_sub he, Real.rpow_add he]
  all_goals field_simp [hCne, heb, heu, her]
  all_goals ring

/-- An absolute fine velocity bin is exactly the local fine bin with the
translated velocity origin. This also holds for reflected real frames. -/
theorem normalBin_nominal_pullback (U : E2 →ₗᵢ[ℝ] E2) (v₀ v : E2)
    {scale ρ : ℝ} (hs : scale ≠ 0) :
    ⌊((U v) 1 + (U (scale⁻¹ • v₀)) 1) / ρ⌋ =
      ⌊(U (v₀ + scale • v)) 1 / (scale * ρ)⌋ := by
  congr 1
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hρ : ρ = 0
  · simp [hρ]
  · field_simp
    ring

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
