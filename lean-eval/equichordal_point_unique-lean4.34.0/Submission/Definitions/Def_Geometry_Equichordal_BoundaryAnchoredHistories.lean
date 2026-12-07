import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData

namespace Geometry.Equichordal

open Metric Set

/-- Multiplication by a nonnegative real contraction on a complex parameter disk. -/
def complexDiskScale (r μ : ℝ) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    ball (0 : ℂ) r → ball (0 : ℂ) r := fun z =>
  ⟨(μ : ℂ) * z.val, by
    have hz : ‖z.val‖ < r := by simpa only [mem_ball, dist_zero_right] using z.property
    simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hμ.1]
    exact (mul_le_of_le_one_left (norm_nonneg z.val) hμ.2).trans_lt hz⟩

/-- The actual projective stable Koenigs anchor on the common fan disk. -/
noncomputable def boundaryHistoryAnchor {cfg : GeneralizedConfig} (D : BoundaryFanData cfg) :
    ball (0 : ℂ) D.r → CP2 := fun z => affineToCP2 (D.B.Φs z.val)

/-- The contraction of the common fan parameter disk by the actual stable multiplier. -/
def boundaryHistoryScale {cfg : GeneralizedConfig} (D : BoundaryFanData cfg) :
    ball (0 : ℂ) D.r → ball (0 : ℂ) D.r :=
  complexDiskScale D.r D.B.μ ⟨D.B.μ_mem.1.le, D.B.μ_mem.2.le⟩

/-- All finite projective histories ending at the actual stable anchor. -/
def BoundaryAnchoredHistory {cfg : GeneralizedConfig} (D : BoundaryFanData cfg) (n : ℕ) :=
  AnchoredProjectiveHistory (cfg.b : ℂ) (boundaryHistoryAnchor D) n

end Geometry.Equichordal
