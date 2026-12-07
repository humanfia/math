-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedBlockParameters.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallProfile
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedFamily

/-! Choice of the harmonic weight and scalar wall before the raw graph radius. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open HarmonicWall

/-- The weight has a positive lower bound on the entire parameter interval. -/
theorem markWeight_range {L η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) (t : unitInterval) :
    η * Real.exp (-L) ≤ markWeight L η t ∧ markWeight L η t ≤ η := by
  unfold markWeight
  constructor
  · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hη
    nlinarith only [mul_nonneg hL t.property.1]
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr t.property.2))) hη).trans_eq (mul_one η)

/-- The same wall supports the low stationary tests and the prescribed
time-dependent magnetic force on complete ramps. -/
structure MarkedWallParameters (L H₀ bound δ D ξ : ℝ) where
  η : ℝ
  A : ℝ
  R : ℝ
  κ : ℝ
  profile : Transition A R κ
  weight_pos : 0 < η
  high : 5 ≤ A
  radius : 1 < R
  slope_pos : 0 < κ
  scalar_bound : bound < 4*A/3
  inner_bound : bound < (η * Real.exp (-L))*R
  reference : η ≤ H₀
  hessian : 2*η ≤ δ/2
  stationary_force : η+4*κ ≤ Real.sqrt δ/4
  magnetic_force : η+4*κ ≤ ξ
  magnetic_rate : 5*A*κ+4*κ*D ≤ ξ

theorem marked_wall_parameters {L H₀ bound δ D ξ : ℝ} (hL : 0 ≤ L) (hH : 0 < H₀)
    (hδ : 0 < δ) (hD : 0 ≤ D) (hξ : 0 < ξ) :
    Nonempty (MarkedWallParameters L H₀ bound δ D ξ) := by
  let η := min H₀ (min (δ/4) (min (Real.sqrt δ/12) (ξ/3)))
  have sδ := Real.sqrt_pos.mpr hδ
  have hη : 0 < η := lt_min hH (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have rη : η ≤ H₀ := min_le_left _ _
  have small := min_le_right H₀ (min (δ/4) (min (Real.sqrt δ/12) (ξ/3)))
  have sη : η ≤ δ/4 := small.trans (min_le_left _ _)
  have tη : η ≤ min (Real.sqrt δ/12) (ξ/3) := small.trans (min_le_right _ _)
  let ε := min (Real.sqrt δ/4) ξ
  have hε : 0 < ε := lt_min (by positivity) hξ
  obtain ⟨A,R,κ,hA,hR,hκ,high,inner,_,slope,rate,⟨p⟩⟩ :=
    parameters_for_reserve (max bound (η+1)) 0 hη hL hD hε
  rw [add_zero] at high inner
  have η₀ : 0 < η * Real.exp (-L) := mul_pos hη (Real.exp_pos _)
  have η₁ : η * Real.exp (-L) ≤ η := (markWeight_range hL hη.le 0).1.trans (markWeight_range hL hη.le 0).2
  have above : η + 1 < η * Real.exp (-L)*R := (le_max_right ..).trans_lt inner
  have radius : 1 < R := by
    by_contra! hR'
    have h := mul_le_mul_of_nonneg_left hR' η₀.le
    rw [mul_one] at h
    linarith only [h,η₁,above]
  refine ⟨⟨η,A,R,κ,p,hη,hA,radius,hκ,(le_max_left ..).trans_lt high,(le_max_left ..).trans_lt inner,
    rη,by linarith only [sη],?_,?_,rate.trans (min_le_right _ _)⟩⟩
  · linarith only [slope.trans (min_le_left _ _),tη.trans (min_le_left _ _),sδ]
  · linarith only [slope.trans (min_le_right _ _),tη.trans (min_le_right _ _),hξ]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
